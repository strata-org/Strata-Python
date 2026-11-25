# A method's first parameter may be any value: a call through the class passes it, e.g. C.m([1, 2])
# or C.h(1.5). So a dunder read on it is rejected (unmodelled-dunder), and so is a read of a name
# that a builtin type has at an owner that the list doesn't hold, e.g. self.hex(), which may read
# float.hex (unmodelled-member).
class C:
    def m(self):
        return self.__len__()

    def h(self):
        return self.hex()


print(C.m([1, 2]), C.h(1.5))
