# Copyright Strata Contributors
#
#  SPDX-License-Identifier: Apache-2.0 OR MIT
#!/usr/bin/env python3

"""
Command line script for exporting Python dialect and program to files.
"""
import amazon.ion.simpleion as ion
import argparse
from pathlib import Path
from strata.base import Dialect, Program
import strata_python.pythonast as pythonast
import sys
import threading
import traceback

# Default recursion limit used when none is provided on the command line. It is high enough that
# CPython's own C recursion limit, not this one, bounds how deeply nested a program the conversion
# takes; `main` converts a program too deep for the main thread in a thread whose stack, of
# `thread_stack_size` bytes, makes that depth safe.
default_recursion_limit = 1_000_000
thread_stack_size = 1 << 29
# The recursion limit in the main thread, whose stack holds this depth.
main_thread_recursion_limit = 5000
# CPython 3.12 and later bound the C recursion of their compiler, of the `ast` module and of calls
# from C into Python by a limit of their own, whatever the recursion limit is. CPython 3.11 bounds
# it only by the recursion limit, so there the parse step converts a program only under the main
# thread's limit.
deep_thread_supported = sys.version_info >= (3, 12)

class NeedsDeepStack(Exception):
    """The program is nested too deeply to convert under the main thread's recursion limit."""

def write_dialect(dialect : Dialect, dir : Path):
    if dir.exists():
        if not dir.is_dir():
            print(f"{dir} is not a directory.", file=sys.stderr)
            sys.exit(1)
    else:
        dir.mkdir(parents=True)
    output = dir / f"{dialect.name}.dialect.st.ion"
    with output.open('wb') as w:
        ion.dump(dialect.to_ion(), w, binary=True)
    print(f"Wrote {dialect.name} dialect to {output}")

def can_gen_dialect() -> bool:
    return sys.version_info >= (3, 13)

def python_dialect(path : str|None) -> Dialect:
    if path is None:
        if not can_gen_dialect():
            sys.exit('Python 3.12 and earlier requires dialect to be provided via --dialect.')
        return pythonast.gen_dialect()
    with open(path, 'rb') as f:
        return Dialect.from_ion(f)

# Error code for py_to_strata on parse failure.
exit_parse_failure = 100

# Error code for py_to_strata on a program nested too deeply to compile or convert.
exit_too_deep = 101

def too_deep():
    print("the program is nested too deeply to parse", file=sys.stderr)
    sys.exit(exit_too_deep)

def py_to_strata_imp(args):
    PythonAST = python_dialect(args.dialect)
    parser = pythonast.Parser(PythonAST)

    path = Path(args.python)
    try:
        (_, p) = parser.parse_module(path.read_bytes(), path,
                                     compile_check=not args.no_compile_check)
        data = pythonast.program_bytes(p)
    except SyntaxError as e:
        print(f"Parse failure:\n  {e}", file=sys.stderr)
        sys.exit(exit_parse_failure)
    except RecursionError:
        if not getattr(args, 'deep', True):
            raise NeedsDeepStack()
        too_deep()
    except MemoryError as e:
        # CPython's parser raises a `MemoryError` with this message when a program is nested more
        # deeply than its fixed-size stack allows; any other `MemoryError` means that the process
        # ran out of memory.
        if str(e) == "Parser stack overflowed - Python source too complex to parse":
            too_deep()
        raise
    with open(args.output, 'wb') as w:
        w.write(data)

def check_ast_imp(args):
    PythonAST = python_dialect(args.dialect)
    parser = pythonast.Parser(PythonAST)

    path = Path(args.dir)

    if path.is_dir():
        files = path.glob('**/*.py')
    else:
        files = [path]

    success = 0
    total = 0
    for p in files:
        total += 1
        try:
            # This checks the AST parser only: a module that CPython's compiler refuses counts.
            _ = parser.parse_module(p.read_bytes(), p, compile_check=False)
        except SyntaxError as e:
            print(f'{p} {type(e).__name__}: {e}')
            total -= 1
            continue
        except Exception as e:
            print(f'{p} {type(e).__name__}: {e}')
            continue
        success += 1
    print(f'Analyzed {success} of {total} files.')

def main():
    parser = argparse.ArgumentParser(
                    prog='strata_python',
                    description='Strata interface to Python parser')
    parser.add_argument('-q', '--quiet', action='store_true',
                        help='Suppress warnings.')
    parser.add_argument('--recursion-limit', type=int, default=default_recursion_limit,
                        help=f'Maximum recursion depth for the Python interpreter '
                             f'(default: {default_recursion_limit}).')
    subparsers = parser.add_subparsers(help="subcommand help")

    def write_python_dialect(args):
        if not can_gen_dialect():
            sys.exit('Dialect generation requires Python 3.13 or later.')
        write_dialect(pythonast.gen_dialect(), Path(args.output_dir))

    write_python_dialect_command = subparsers.add_parser('dialect', help='Write Python Strata dialect to directory.')
    write_python_dialect_command.add_argument('output_dir', help='Directory to write Strata dialect to.')
    write_python_dialect_command.set_defaults(func=write_python_dialect)

    py_to_strata_command = subparsers.add_parser('py_to_strata', help='Parse a Python file')
    py_to_strata_command.add_argument('--dialect', help='File to read Python dialect from.')
    py_to_strata_command.add_argument('--no-compile-check', action='store_true',
        help="Don't refuse a module that CPython's compiler refuses although it parses, e.g. "
             "'x = *a'. Only tests that need the AST of such a module pass it: "
             "DynTranslateTest and PyScopeTest (the translator's errors on such modules), "
             "AdmissionCorpusTest (the syntax-error rule against CPython), AdmissionWalkTest "
             "(the walk on every AST), AdmissionTest's refuse tests (what the pass says on the "
             "module's AST), and CpythonDiffTest and run_test.sh (the parser's round trip of "
             "CPython's test files). check_ast parses without the check too.")
    py_to_strata_command.add_argument('python', help='Path of file to read.')
    py_to_strata_command.add_argument('output', help='Path to write Strata')
    py_to_strata_command.set_defaults(func=py_to_strata_imp)

    checkast_command = subparsers.add_parser('check_ast', help='Check AST parser doesn\'t crash on Python files.')
    checkast_command.add_argument('--dialect', help='File to read Python dialect from.')
    checkast_command.add_argument('dir', help='Directory with Python files to analyze.')
    checkast_command.add_argument('-f', '--features', action='store_true', help='Print out features used in SSA.')
    checkast_command.set_defaults(func=check_ast_imp)

    args = parser.parse_args()
    if not args.quiet and not ion.__IS_C_EXTENSION_SUPPORTED:
        print("warning: amazon.ion C extension is not available. "
              "Ion serialization will be significantly slower. "
              "Use -q to suppress this warning.",
              file=sys.stderr)
    if hasattr(args, 'func'):
        # The command runs in the main thread, under a recursion limit that the main thread's
        # stack holds, as `python FILE` runs a program. A program too deeply nested to convert
        # there runs again in a thread whose stack holds the recursion limit given on the command
        # line. The process exits with the command's exit code, which is 1 unless the command
        # finished.
        code = [1]
        def run():
            try:
                args.func(args)
                code[0] = 0
            except SystemExit as e:
                code[0] = e.code
            except NeedsDeepStack:
                raise
            except BaseException:
                code[0] = 1
                traceback.print_exc()
        args.deep = False
        sys.setrecursionlimit(min(args.recursion_limit, main_thread_recursion_limit))
        try:
            run()
        except NeedsDeepStack:
            if args.recursion_limit <= main_thread_recursion_limit or not deep_thread_supported:
                too_deep()
            args.deep = True
            sys.setrecursionlimit(args.recursion_limit)
            try:
                threading.stack_size(thread_stack_size)
                t = threading.Thread(target=run)
                t.start()
            except (RuntimeError, ValueError):
                # The thread can't start, e.g. under a low limit on the address space.
                too_deep()
            t.join()
        sys.exit(code[0])
    else:
        parser.print_help()

if __name__ == '__main__':
    main()
