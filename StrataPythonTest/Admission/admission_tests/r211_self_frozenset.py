# A call through the class may pass a frozenset as a method's first parameter, so self.copy(),
# which may read frozenset.copy, is rejected (unmodelled-member).
class C:
    def h(self):
        return self.copy()


print(C.h(frozenset([1])))
