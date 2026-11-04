# Finalization runs at a time the program doesn't decide, however __del__ gets into the class.
from helper import __del__ as fin


class C:
    def __del__(self):
        print("bye")


class D:
    from helper import __del__
