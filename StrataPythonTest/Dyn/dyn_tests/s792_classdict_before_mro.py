# Test: at the call of the metaclass's own mro(), the __classdict__ cell already holds the class's own
# dict, not the namespace that the class body filled, and that dict has neither the __classdictcell__
# key nor a __dict__ entry yet
seen = []
class Meta(type):
    def __new__(mcls, name, bases, ns):
        seen.append(ns)
        return super().__new__(mcls, name, bases, ns)
    def mro(cls):
        d = cls.__dict__["cd"](None)
        seen.append((d is seen[0], "cd" in d, "x" in d, "__classdictcell__" in d, "__dict__" in d))
        return super().mro()
class C(metaclass=Meta):
    x = 1
    def cd(self):
        return __classdict__
print(seen[1])
