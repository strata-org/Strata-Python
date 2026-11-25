# A dict passed by name at a schema-closed parameter (r291_model_dict_escapes.specs) must not
# escape through a read: a copy bound to a name, a view passed to another call, or a generator
# expression that nothing consumes at once, which also reaches a model call, where a lazy type is
# an open parameter. A NotRequired member of type Any takes only constants.
import lib


def done(n: int) -> None:
    print(n)


def copied() -> None:
    failed = {}
    ys = failed.copy()
    lib.report(failed)


def lazy() -> None:
    failed = {}
    g = (x for x in failed)
    lib.report(failed)
    lib.take(g)


def passed() -> None:
    failed = {}
    print(failed.items())
    lib.report(failed)


def any_member() -> None:
    lib.call({"Cb": done})
