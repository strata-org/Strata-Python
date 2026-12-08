# Class-body comprehensions that read __class__ while the class body has its own __class__: a cell
# that an earlier comprehension made, or a free variable of the class body. CPython reads the class
# body's variable and the translation a global, so the scope pass rejects them.
__class__ = "g"

class C:
    a = [[(lambda: __class__)] for __class__ in (1,)]
    try:
        b = [__class__ for _ in (1,)]
    except UnboundLocalError as e:
        b = "UnboundLocalError"

def f(__class__):
    class D:
        z = __class__
        xs = [__class__ for _ in (1,)]
        ys = [[__class__ for _ in (1,)] for _ in (1,)]
    return D.z, D.xs, D.ys

print(C.b, f(3))
