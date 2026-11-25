# O.I.m reads a method of a nested class through the class, which passes it any value as its
# first parameter; the rules reject the nested class (nested-class).
class O:
    class I:
        def m(self) -> int:
            return self.count(1)

print(O.I.m([1, 1]))
