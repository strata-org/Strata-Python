# A base that a name stands for, which each branch of an if statement binds to another class:
# C().m() may return an int or a str.
class A:
    def m(self) -> int:
        return 1


class B:
    def m(self) -> str:
        return "s"


if len("ab") == 3:
    X = A
else:
    X = B


class C(X):
    pass


y = C().m()
z = y * 2
print(z)
