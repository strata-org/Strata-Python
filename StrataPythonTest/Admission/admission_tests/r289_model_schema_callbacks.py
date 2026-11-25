# What a schema-closed parameter doesn't take (r289_model_schema_callbacks.specs): a key that the
# TypedDict doesn't declare, whose value the requires clause doesn't test; a TypedDict by name; a
# list that the program writes after the call, also one stored in a model field, and one that a
# write in the call's statement may change after the call, since CPython runs a conditional
# expression's test before its branches and an assignment's value before its target; a list of
# lists by name, whose inner list the program may write later; and a mutating call on a value that
# the models give.
import lib


def done(n: int) -> None:
    print(n)


def after_call() -> None:
    failed = []
    lib.report(0, failed, [])
    failed.append(done)


def after_call_in_branch() -> None:
    failed = []
    failed.append(done) if lib.count(failed) > 0 else None


def after_call_in_target() -> None:
    failed = []
    d = {}
    d[failed.append(done)] = lib.count(failed)


def undeclared_key() -> None:
    lib.put([{"Name": "a", "cb": done}])


def typed_dict_by_name() -> None:
    p = {"TableName": "t"}
    lib.call("us-east-1", p)


def nested_inner() -> None:
    inner = []
    outer = [inner]
    lib.nest(outer)
    inner.append(done)


def nested_subscript() -> None:
    inner = []
    outer = [inner]
    lib.nest(outer)
    outer[0].append(done)


def model_buffer() -> None:
    buf = lib.get_buffer()
    buf.append(done)


def stored_then_written() -> None:
    c = lib.mk()
    l = [1]
    c.xs = l
    l.append("s")
