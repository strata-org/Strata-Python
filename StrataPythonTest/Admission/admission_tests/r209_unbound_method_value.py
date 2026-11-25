# A method read through its class is a plain function, e.g. f = C.m or map(C.m, xs), which may
# get any value as its first parameter, so a dunder read on the parameter is rejected
# (unmodelled-dunder).
class C:
    def m(self):
        return self.__len__()


f = C.m
print(f([1, 2, 3]), list(map(C.m, [[1], [1, 2]])))
