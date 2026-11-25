# A dict bound once to a dict comprehension passes a model call by name only under the conditions
# of a display (r299_model_dict_comprehension_names.specs), and only at a parameter whose every part
# with type arguments is a mapping: not written after the call, bound once, not written in a loop
# around the call, not passed to another call, not read in a comprehension that nothing consumes at
# once, not written by another argument's comprehension, a function's local; not at a TypedDict, a
# Dict[str, List[str]], a List[str] or a Union of a list and a dict parameter; and a list
# comprehension bound to a name takes only constants.
import lib


def written_after() -> None:
    d = {r: True for r in ["a"]}
    lib.take(d, 1)
    d["x"] = True


def bound_twice() -> None:
    d = {r: True for r in ["a"]}
    d = {r: True for r in ["b"]}
    lib.take(d, 1)


def written_in_loop() -> None:
    d = {r: True for r in ["a"]}
    for i in range(2):
        d["x"] = True
        lib.take(d, i)


def passed_before() -> None:
    d = {r: True for r in ["a"]}
    print(d)
    lib.take(d, 1)


def typed_dict() -> None:
    d = {k: "t" for k in ["TableName"]}
    lib.call(d)


def nested_list() -> None:
    d = {r: [r] for r in ["a"]}
    lib.nested(d)


def at_list() -> None:
    d = {r: True for r in ["a"]}
    lib.names(d)


def at_union() -> None:
    d = {r: True for r in ["a"]}
    lib.either(d)


def list_comprehension() -> None:
    xs = [r for r in ["a"]]
    lib.names(xs)


def helper_gets_earlier(t: dict[str, bool]) -> bool:
    return True


def handed_to_helper() -> None:
    read_tables = {r + "/" + n: True for r, ns in [("a", ["t"])] for n in ns}
    failed = {}
    streaming = {k: True for k in ["a/t"] if helper_gets_earlier(read_tables)}
    lib.report(read_tables, failed, streaming)


def written_by_comprehension() -> None:
    read_tables = {r + "/" + n: True for r, ns in [("a", ["t"])] for n in ns}
    failed = {}
    streaming = {k: failed.update({"y": True}) is None for k in ["a/t"]}
    lib.report(read_tables, failed, streaming)


def iterated_by_comprehension() -> None:
    read_tables = {r + "/" + n: True for r, ns in [("a", ["t"])] for n in ns}
    failed = {}
    streaming = {k: True for k in read_tables}
    lib.report(read_tables, failed, streaming)


d = {r: True for r in ["a"]}
lib.take(d, 1)
