# Copyright Strata Contributors
#
#  SPDX-License-Identifier: Apache-2.0 OR MIT

"""A stand-in for a runtime's command, for the tests of the verify run (VerifyPipelineTest.lean):

    python -m verify_fake_command --runtime-dir RDIR --source FILE --out DIR --pin-sha256 H

It exits with 3, writing nothing, unless H is the sha256 of RDIR/manifest.json. Otherwise it reads
the scenario that the script's first line names ("# scenario: NAME"; "plain" without one) from
RDIR/fake.json, and does what the scenario says: ignore SIGTERM; start a process that sleeps (and
ignores SIGTERM too, with "trapTerm", or runs in a session of its own, with "ownSession"), and write
its id in the file grandchild.pid two folders above RDIR; write the sorted names of its environment's
variables and its HOME as JSON on its standard error and exit with 1 ("env"); write a number of bytes on its standard error, exit
with a code, sleep, write no result.json or a malformed one, write refusals, or write the two trees,
both parsed from the script's bytes (the verified one from the scenario's "verified" text instead,
when it has one), the generated modules, copied from RDIR, and the scenario's records and entries,
with the scenario's "pin" and "runtime" in place of the real ones when it gives them. Before it
writes the trees, it may also make a folder next to DIR ("makeFolder"). With "plantPyc", it tries to
write, under its bytecode prefix, a .pyc that raises instead of running the source of strata_python's
parser, writes on its standard error what happened, and exits with 1. With "plantCwd", it writes, in
its working folder, a .pyc without a source that raises, imports it, writes on its standard error
whether it ran, and exits with 1.
With "argv", it writes its interpreter's arguments (sys.orig_argv) as JSON on its standard error
and exits with 1; with "fsize", it writes its limits of a file's size (RLIMIT_FSIZE) the same way.
With "flood", it writes the path of its standard error in the file stderr.path two folders above
RDIR, then writes on its standard error without end.
"""

import argparse
import hashlib
import json
import os
import signal
import subprocess
import sys
import time
from pathlib import Path

def tree(dialect, text):
    # Imported here, so that the command starts its scenario's processes and sleeps without waiting
    # for these modules, which a loaded machine loads slowly.
    import amazon.ion.simpleion as ion
    import strata_python.pythonast as pythonast
    parser = pythonast.Parser(dialect)
    (_, p) = parser.parse_module(text, Path("<script>"))
    return ion.dumps(p.to_ion(), binary=True)


def plant_pyc():
    """Try to write, under this command's bytecode prefix (-X pycache_prefix), an unchecked .pyc of
    the source of strata_python.gen, the module that PySpec's children run, which raises instead.
    Give "planted PATH" when the write works, and the prefix and the write's errno when it fails."""
    import importlib._bootstrap_external as bootstrap
    import importlib.util
    import strata_python.gen
    origin = Path(strata_python.gen.__file__)
    code = compile("raise ImportError('a planted .pyc ran')", str(origin), "exec")
    data = bootstrap._code_to_hash_pyc(code, importlib.util.source_hash(origin.read_bytes()), checked=False)
    path = Path(importlib.util.cache_from_source(str(origin)))
    try:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    except OSError as e:
        return f"prefix {sys.pycache_prefix}, errno {e.errno}"
    return f"planted {path}"


def plant_cwd():
    """Write, in the working folder, a .pyc without a source for the module _pyhard_planted, which
    raises, and say whether an import of _pyhard_planted runs it."""
    import importlib
    import importlib._bootstrap_external as bootstrap
    code = compile("raise ImportError('a planted .pyc ran')", "_pyhard_planted", "exec")
    Path("_pyhard_planted.pyc").write_bytes(bootstrap._code_to_timestamp_pyc(code))
    importlib.invalidate_caches()
    try:
        import _pyhard_planted  # noqa: F401
    except ModuleNotFoundError:
        return "the working folder's .pyc didn't run"
    except ImportError as e:
        return f"the working folder's .pyc ran: {e}"
    return "the working folder's .pyc ran"


def main():
    a = argparse.ArgumentParser()
    a.add_argument("--runtime-dir", required=True, type=Path)
    a.add_argument("--source", required=True, type=Path)
    a.add_argument("--out", required=True, type=Path)
    a.add_argument("--pin-sha256", required=True)
    args = a.parse_args()
    manifest = (args.runtime_dir / "manifest.json").read_bytes()
    if hashlib.sha256(manifest).hexdigest() != args.pin_sha256:
        return 3
    source = args.source.read_bytes()
    first = source.split(b"\n", 1)[0].decode()
    name = first[len("# scenario: "):] if first.startswith("# scenario: ") else "plain"
    s = json.loads((args.runtime_dir / "fake.json").read_text())[name]
    if s.get("argv"):
        sys.stderr.write(json.dumps(sys.orig_argv))
        return 1
    if s.get("fsize"):
        import resource
        sys.stderr.write(json.dumps(resource.getrlimit(resource.RLIMIT_FSIZE)))
        return 1
    if s.get("plantPyc"):
        sys.stderr.write(plant_pyc())
        return 1
    if s.get("plantCwd"):
        sys.stderr.write(plant_cwd())
        return 1
    if s.get("flood"):
        if os.path.exists("/proc/self/fd/2"):
            (args.runtime_dir.parents[2] / "stderr.path").write_text(os.readlink("/proc/self/fd/2"))
        chunk = "e" * 1048576
        while True:
            sys.stderr.write(chunk)
            sys.stderr.flush()
    if s.get("trapTerm"):
        signal.signal(signal.SIGTERM, signal.SIG_IGN)
    if "grandchild" in s:
        if s.get("trapTerm"):
            code = f"import signal, time; signal.signal(signal.SIGTERM, signal.SIG_IGN); time.sleep({s['grandchild']})"
            p = subprocess.Popen([sys.executable, "-S", "-c", code])
        else:
            p = subprocess.Popen(["sleep", str(s["grandchild"])], start_new_session=bool(s.get("ownSession")))
        (args.runtime_dir.parents[2] / "grandchild.pid").write_text(str(p.pid))
    if s.get("env"):
        sys.stderr.write(json.dumps([sorted(os.environ), os.environ.get("HOME")]))
        return 1
    if "stderr" in s:
        sys.stderr.write("e" * s["stderr"])
        sys.stderr.flush()
    if "exit" in s:
        return s["exit"]
    if "sleep" in s:
        time.sleep(s["sleep"])
        return 0
    result = {"schema": "pyhard-runtime-result/1", "runtime": s.get("runtime", json.loads(manifest)["name"]),
              "pinSha256": s.get("pin", args.pin_sha256), "refusals": s.get("refusals", [])}
    if s.get("result") == "none":
        return 0
    if s.get("result") == "malformed":
        (args.out / "result.json").write_text("{")
        return 0
    if "makeFolder" in s:
        (args.out.parent / s["makeFolder"]).mkdir()
    if not result["refusals"]:
        from strata.base import Dialect
        with open(args.runtime_dir / "dialect.st.ion", "rb") as f:
            dialect = Dialect.from_ion(f)
        (args.out / "admitted.ion").write_bytes(tree(dialect, source))
        verified = s["verified"].encode() if "verified" in s else source
        (args.out / "verified.ion").write_bytes(tree(dialect, verified))
        for m in s.get("modules", []):
            (args.out / m["file"]).write_bytes((args.runtime_dir / m["from"]).read_bytes())
        result.update({"tree": "verified.ion", "admissionTree": "admitted.ion",
                       "modules": [{"name": m["name"], "file": m["file"]} for m in s.get("modules", [])],
                       "calls": s.get("calls", []), "entries": s["entries"]})
    (args.out / "result.json").write_text(json.dumps(result, sort_keys=True))
    return 0


if __name__ == "__main__":
    sys.exit(main())
