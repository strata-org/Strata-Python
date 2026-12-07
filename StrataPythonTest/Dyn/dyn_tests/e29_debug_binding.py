# CPython's compiler rejects every binding of __debug__, since it reads the name as True.
__debug__ = False
__debug__ += 1
__debug__: bool = False
del __debug__
for __debug__ in []:
    pass
with open("f") as __debug__:
    pass
try:
    pass
except Exception as __debug__:
    pass
(__debug__ := 1)
[0 for __debug__ in []]
a, *__debug__ = 1, 2
x.__debug__ = 1
x.__debug__: int
def f1(__debug__): pass
def f2(*, __debug__): pass
def f3(*__debug__): pass
def f4(**__debug__): pass
g = lambda __debug__: 0
def __debug__(): pass
class __debug__: pass
print(__debug__=1)
class C(__debug__=1): pass
import __debug__
import __debug__.x
import os as __debug__
from os import path as __debug__
break
