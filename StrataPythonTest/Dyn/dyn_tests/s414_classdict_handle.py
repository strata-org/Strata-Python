# Test: the class's own dict, read through __classdict__, as a dict: __init_subclass__ sees the new
# class's entries, a key's __hash__ runs once per read, and the handle is an instance of dict
class Base:
    def __init_subclass__(cls):
        print("w" in cls.peek(), "peek" in cls.peek())
class C(Base):
    w = 1
    def peek(self=None):
        return __classdict__
h = C.peek()
class S(str):
    def __hash__(self):
        print("hash", str(self))
        return str.__hash__(self)
print(h[S("w")])
print(S("w") in h, S("peek") in h)
for k in ([], {}):
    try:
        h[k]
    except TypeError as e:
        print("TypeError", e)
    try:
        k in h
    except TypeError as e:
        print("TypeError", e)
try:
    hash(h)
except TypeError as e:
    print("TypeError", e)
print(callable(h))
try:
    h()
except TypeError as e:
    print("TypeError", e)
print(object.__getattribute__(h, "__class__"))
try:
    h.x
except AttributeError as e:
    print("AttributeError", e)
try:
    h.x = 1
except AttributeError as e:
    print("AttributeError", e)
print(type(object.__getattribute__(h, "keys")).__name__)
class A:
    y = h
print(A().y is h, A.y is h)
print(dict.__contains__(h, "w"), "%(w)s" % h, "{w}".format_map(h))
del h, A
