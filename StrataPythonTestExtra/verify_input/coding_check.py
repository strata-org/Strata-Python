# Copyright Strata Contributors
#
#  SPDX-License-Identifier: Apache-2.0 OR MIT

"""How CPython reads the encoding of scripts, for the coding check's differential test
(VerifyInputTest.lean):

    python coding_check.py CASES

CASES holds one case per line: "1" or "0" (whether PyHard accepts the script's bytes), a space, and
the bytes in hex. Each script assigns x = 'é' last. Each script runs twice: compiled from its bytes
(CPython's string tokenizer), and from a file by PyRun_FileExFlags (the file tokenizer, as
`python file.py` reads it). A reading is safe when it gives x == 'é', so that CPython read the
bytes as UTF-8, or when it raises a SyntaxError, so that CPython runs nothing. The script prints
one line "ACCEPTED-UNSAFE <bytes>" for each accepted script that a reading doesn't read safely,
one line "REFUSED-UTF8 <bytes>" for each refused script that both readings read as UTF-8, then
"accepted A unsafe N refused-unsafe R refused-utf8 U": the accepted scripts, the scripts that some
reading doesn't read safely, those of them that PyHard refuses, and the refused scripts that both
readings read as UTF-8.
"""

import ctypes
import os
import sys
import tempfile

libc = ctypes.CDLL(None)
libc.fopen.restype = ctypes.c_void_p
libc.fopen.argtypes = [ctypes.c_char_p, ctypes.c_char_p]
run_file = ctypes.pythonapi.PyRun_FileExFlags
run_file.restype = ctypes.py_object
run_file.argtypes = [ctypes.c_void_p, ctypes.c_char_p, ctypes.c_int, ctypes.py_object,
                     ctypes.py_object, ctypes.c_int, ctypes.c_void_p]
FILE_INPUT = 257


def by_string(b):
    g = {"__builtins__": __builtins__}
    exec(compile(b, "case.py", "exec"), g)
    return g.get("x")


def by_file(path):
    g = {"__builtins__": __builtins__}
    fp = libc.fopen(path.encode(), b"rb")
    # closeit=1: the interpreter closes the file.
    run_file(fp, b"case.py", FILE_INPUT, g, g, 1, None)
    return g.get("x")


def utf8(read):
    try:
        return read() == "é"
    except Exception:
        return False


def safe(read):
    try:
        return read() == "é"
    except SyntaxError:
        return True
    except Exception:
        return False


def main():
    accepted = unsafe = refused_unsafe = refused_utf8 = 0
    with tempfile.TemporaryDirectory() as d:
        path = os.path.join(d, "case.py")
        for line in open(sys.argv[1]):
            line = line.strip()
            if not line:
                continue
            flag, hexed = line.split(" ")
            b = bytes.fromhex(hexed)
            with open(path, "wb") as f:
                f.write(b)
            ok = safe(lambda: by_string(b)) and safe(lambda: by_file(path))
            if flag == "1":
                accepted += 1
                if not ok:
                    print("ACCEPTED-UNSAFE", repr(b))
            if not ok:
                unsafe += 1
                if flag == "0":
                    refused_unsafe += 1
            elif flag == "0" and utf8(lambda: by_string(b)) and utf8(lambda: by_file(path)):
                refused_utf8 += 1
                print("REFUSED-UTF8", repr(b))
    print("accepted", accepted, "unsafe", unsafe, "refused-unsafe", refused_unsafe,
          "refused-utf8", refused_utf8)


if __name__ == "__main__":
    main()
