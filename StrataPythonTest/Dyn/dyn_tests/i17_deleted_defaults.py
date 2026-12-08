# CPython 3.12 sets a function's __defaults__ to None when it is deleted, so h() then raises
# TypeError. The semantics stops with a gap at the deletion, a py.delAttr of h.__defaults__.
def h(a=[]):
    return a

del h.__defaults__
try:
    h()
except TypeError as e:
    print(e)
