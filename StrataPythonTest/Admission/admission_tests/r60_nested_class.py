# A class statement only as a statement of the module body itself (CGEN-2): not in a function,
# a loop or an if. An exception class is no exception.
def make() -> None:
    class K:
        pass


if len("a") == 1:
    class C:
        pass


def handler() -> None:
    class Failure(Exception):
        pass
