# Every TypeError of a write to a class's __bases__, each in its own try.
def t(label, f):
    try:
        f()
        print(label, "ok")
    except TypeError as e:
        print(label, "TypeError", e)

class A: pass
class B: pass
class C(A): pass
class D(C): pass

def write(v):
    def f():
        C.__bases__ = v
    return f

t("list", write([B]))
t("empty", write(()))
t("nonclass", write((B, 5)))
t("cycle", write((D,)))
t("self", write((C,)))
class X(A): pass
class C2(A): pass
t("dup", lambda: setattr(C2, "__bases__", (B, B)))
t("c3", lambda: setattr(C2, "__bases__", (A, X)))

def delete():
    del C.__bases__
t("del", delete)

def write_int():
    int.__bases__ = (object,)
t("int", write_int)

def delete_int():
    del int.__bases__
t("delint", delete_int)

class P: pass
t("objbase", lambda: setattr(P, "__bases__", (A,)))
t("toobject", lambda: setattr(C, "__bases__", (object,)))
print([k.__name__ for k in C.__mro__], [k.__name__ for k in C.__bases__])

class S1:
    __slots__ = ("x",)
class S3:
    __slots__ = ("y",)
class CS(S1): pass
t("slots_diff", lambda: setattr(CS, "__bases__", (S3,)))
t("slots_toplain", lambda: setattr(CS, "__bases__", (A,)))
class E0:
    __slots__ = ()
class CE(E0): pass
t("emptyslots_to_plain", lambda: setattr(CE, "__bases__", (A,)))
class DS:
    __slots__ = ("__dict__",)
class CD(DS): pass
t("dictslot_to_plain", lambda: setattr(CD, "__bases__", (A,)))
class CA(A): pass
t("plain_to_dictslot", lambda: setattr(CA, "__bases__", (DS,)))
class M1(DS): pass
class CM(M1): pass
t("chain_dictslot", lambda: setattr(CM, "__bases__", (A,)))
t("layout", lambda: setattr(C, "__bases__", (S1, S3)))
