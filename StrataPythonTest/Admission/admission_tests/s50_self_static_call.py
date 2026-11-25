# A call K.m(x) in a staticmethod passes K.m any value as its first parameter, here a list, so self
# in K.m isn't an instance of K: the rules read it as a value of any type. The list holds count at
# every owner that has it, so self.count(1) is admitted, with no fact about self.
class K:
    def m(self) -> int:
        return self.count(1)
    @staticmethod
    def s(x: object) -> int:
        return K.m(x)

print(K.s([1, 1]))
