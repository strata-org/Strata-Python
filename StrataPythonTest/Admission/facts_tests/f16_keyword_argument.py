# s.split(maxsplit=1) binds by keyword, so the call's value is a list.
class K:
    def split(self, maxsplit):
        return 0


def g(flag: bool) -> None:
    x = K() if flag else "a b"
    v = x.split(maxsplit=1)
    print(v)


g(True)
g(False)
