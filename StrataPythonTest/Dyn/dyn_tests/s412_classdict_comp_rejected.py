# Test: comprehensions and generator expressions in class bodies that read __classdict__ without
# binding it, which the translator rejects: in CPython 3.12 the comprehensions read another
# __classdict__ or raise UnboundLocalError, and C14's generator reads its own class's cell
def f10():
    __classdict__ = "f"
    def g():
        return __classdict__
    class A:
        ys = [__classdict__ for _ in (1,)]
        class C:
            xs = [__classdict__ for _ in (1,)]
    return A.ys, type(A.C.xs[0]).__name__
print("comprehension in a nested class", f10())
def f11():
    __classdict__ = "f"
    def g():
        return __classdict__
    class A:
        ys = [__classdict__ for _ in (1,)]
    return A.ys
print("comprehension with a function's cell", f11())
def f12():
    __classdict__ = "f"
    def g():
        return __classdict__
    class A:
        ys = [(lambda: __classdict__)() for _ in (1,)]
    return A.ys
try:
    print("lambda in a comprehension", f12())
except UnboundLocalError as e:
    print("lambda in a comprehension: UnboundLocalError", e)
class C14:
    xs = list(__classdict__ for _ in (1,))
print("C14", type(C14.xs[0]).__name__)
__classdict__ = "g"
try:
    class G:
        global __classdict__
        fs = [(lambda: __classdict__) for _ in (1,)]
except UnboundLocalError as e:
    print("global in the class: UnboundLocalError", e)
