# Test: type.__new__ puts the class in the __class__ cell and removes the __classcell__ key before it
# calls the metaclass's own mro(), so a method that mro() calls reads the class through __class__
seen = []
class Base:
    def who(self):
        return "Base"
class Meta(type):
    def mro(cls):
        f = cls.__dict__["who"]
        seen.append(f(None).__name__)
        try:
            cls.__dict__["__classcell__"]
            seen.append("key")
        except KeyError:
            seen.append("no key")
        return super().mro()
class C(Base, metaclass=Meta):
    def who(self):
        return __class__
    def up(self):
        return super().who()
print(seen)
print(hasattr(C, "__classcell__"), C().up())
