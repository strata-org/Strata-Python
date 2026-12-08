# Deleting a __weakref__ that the class's namespace holds deletes it, as in CPython. Deleting the
# implicit __weakref__ descriptor of type.__new__, which CPython deletes, stops with a gap: the
# model's namespace doesn't hold the descriptor.
class B:
    __weakref__ = 1
del B.__weakref__
print("deleted")
class A:
    pass
try:
    del A.__weakref__
    print("deleted")
except AttributeError as e:
    print("AttributeError", e)
