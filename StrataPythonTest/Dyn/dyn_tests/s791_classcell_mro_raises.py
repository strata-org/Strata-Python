# Test: when the metaclass's own mro() raises, the __class__ cell keeps the class, which a method
# that the class body saved still reads
saved = []
class Meta(type):
    def mro(cls):
        raise ValueError("no mro")
try:
    class C(metaclass=Meta):
        def who(self):
            return __class__
        saved.append(who)
except ValueError as e:
    print("raised", e)
c = saved[0](None)
print(c.__name__, type(c).__name__)
