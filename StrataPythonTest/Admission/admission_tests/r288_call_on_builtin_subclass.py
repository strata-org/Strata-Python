# A program class whose MRO holds a builtin class other than object may not define __call__
# (r288_call_on_builtin_subclass.specs): an instance of S passes the str parameter of upload,
# and the library may call it, which runs program code.
import lib


class S(str):
    def __call__(self, n: int) -> None:
        print("program code ran", n)


class E(Exception):
    def __call__(self, n: int) -> None:
        print(n)


def main() -> int:
    return lib.upload(S("f"), 1)
