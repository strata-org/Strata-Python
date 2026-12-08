# Test: type() given a method's own __class__ cell as __classdictcell__ puts the new class's dict in
# it, so the method's zero-argument super() finds a dict there
class B:
    def f(self):
        return "B"
class A(B):
    def f(self):
        return super().f()
X = type("X", (), {"__module__": "m", "__classdictcell__": A.f.__closure__[0]})
print(type(A.f.__closure__[0].cell_contents).__name__)
try:
    print(A().f())
except RuntimeError as e:
    print("RuntimeError", e)
