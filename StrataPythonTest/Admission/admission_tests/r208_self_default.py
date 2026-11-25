# A default of a method's first parameter is a value that a call through the class gets, e.g. the
# list [1, 2] in C.m(), so a dunder read on the parameter is rejected (unmodelled-dunder).
class C:
    def m(self=[1, 2]):
        return self.__len__()


print(C.m())
