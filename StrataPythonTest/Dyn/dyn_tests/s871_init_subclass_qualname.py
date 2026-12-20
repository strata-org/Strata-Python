# The errors of object.__init_subclass__ name the method with its class's whole __qualname__, which
# CPython reads with the attribute protocol, so a metaclass's __getattribute__ runs. A __qualname__
# that raises AttributeError stops with a gap, since CPython then names the method by its repr.
class AVeryLongClassNameThatGoesOnAndOnAndOnPastFiftyBytesOfText:
    pass
class Outer:
    class Inner:
        pass
def t(f):
    try:
        f()
    except TypeError as e:
        print(e)
t(lambda: AVeryLongClassNameThatGoesOnAndOnAndOnPastFiftyBytesOfText.__init_subclass__(1))
t(lambda: Outer.Inner.__init_subclass__(k=1))
t(lambda: object.__init_subclass__(1))
t(lambda: Outer().__init_subclass__(1))
try:
    class D(AVeryLongClassNameThatGoesOnAndOnAndOnPastFiftyBytesOfText, k=1):
        pass
except TypeError as e:
    print(e)
class S(str):
    def __str__(self):
        print("S.__str__")
        return "FROMSTR"
class M(type):
    mode = "str"
    def __getattribute__(cls, name):
        print("M.__getattribute__", name, M.mode)
        if M.mode == "sub":
            return S("SUBQ")
        if M.mode == "int":
            return 5
        if M.mode == "attr":
            raise AttributeError("no")
        if M.mode == "val":
            raise ValueError("val")
        return "Q"
class C(metaclass=M):
    pass
for mode in ["str", "sub", "int", "val", "attr"]:
    M.mode = mode
    try:
        class D(C, k=1):
            pass
    except Exception as e:
        print(type(e).__name__, e)
    try:
        super(C, C).__init_subclass__(1)
    except Exception as e:
        print(type(e).__name__, e)
