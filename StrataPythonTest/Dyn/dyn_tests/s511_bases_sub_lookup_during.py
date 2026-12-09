# Inside a subclass's own mro() during C.__bases__ = (B,), C has its new MRO, but CPython's type
# slots of C still follow the old one: len(), repr() and getattr() on an instance of C. Dyn stops
# with a gap at the first of them.
class A: pass
class B:
    def __len__(self): return 2
    def __repr__(self): return "B-repr"
    def __getattr__(self, n): return "B-getattr " + n
    def __init__(self, v=0): self.v = v
class C(A): pass
c = C()
seen = []
class M(type):
    def mro(cls):
        if cls.__name__ == "K" and getattr(M, "on", False):
            seen.append(("mro", [k.__name__ for k in C.__mro__]))
            for label, f in (("len", lambda: len(c)), ("repr", lambda: repr(c)[:12]),
                             ("getattr", lambda: c.zz), ("init", lambda: C(5).v)):
                try: seen.append((label, f()))
                except Exception as e: seen.append((label, type(e).__name__, str(e)))
        return type.mro(cls)
class K(C, metaclass=M): pass
M.on = True
C.__bases__ = (B,)
for s in seen: print(s)
print("after", len(c), repr(c), c.zz, C(5).v)
