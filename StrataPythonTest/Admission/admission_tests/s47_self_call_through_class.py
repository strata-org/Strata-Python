# The rules read a method's first parameter as a value of any type, also when K.m(self) in a method
# of K passes it an instance of K. The list holds count at every owner that has it, so
# self.count(1) is admitted, with no fact about self.
class K:
    def m(self) -> int:
        return self.count(1)
    def m2(self) -> int:
        return K.m(self)

print(K().m2())
