# J.m(self) in a method of K passes J.m an instance of K, here a list, which isn't an instance of J.
# The rules read a method's first parameter as a value of any type, and the list holds count at
# every owner that has it, so self.count(1) is admitted, with no fact about self.
class J:
    def m(self) -> int:
        return self.count(1)


class K(list):
    def m2(self) -> int:
        return J.m(self)


print(K([1]).m2())
