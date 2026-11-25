# The except clause unbinds x when it ends. The class's def x comes later, so the default reads the
# module's x (LOAD_NAME), outside the handler: rejected (rigid-shapes).
try:
    pass
except ValueError as x:
    pass


class K:
    def m(self, d=x) -> None:
        pass

    def x(self) -> int:
        return 1
