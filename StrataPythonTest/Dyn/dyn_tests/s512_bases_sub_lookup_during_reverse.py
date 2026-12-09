# As s511, where the old MRO has the special methods and the new one doesn't: CPython's slot
# functions still run and look the names up along the new MRO. Dyn stops with a gap at the first of
# them.
class A:
    def __len__(self): return 1
    def __add__(self, o): return "A-add"
    def __call__(self): return "A-call"
class B: pass
class C(A): pass
c = C()
seen = []
class M(type):
    def mro(cls):
        if cls.__name__ == "K" and getattr(M, "on", False):
            for label, f in (("len", lambda: len(c)), ("add", lambda: c + 1), ("call", lambda: c())):
                try: seen.append((label, f()))
                except Exception as e: seen.append((label, type(e).__name__, str(e)))
        return type.mro(cls)
class K(C, metaclass=M): pass
M.on = True
C.__bases__ = (B,)
for s in seen: print(s)
for label, f in (("len", lambda: len(c)), ("add", lambda: c + 1), ("call", lambda: c())):
    try: print("after", label, f())
    except Exception as e: print("after", label, type(e).__name__, e)
