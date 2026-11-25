# A name that the model doesn't define, read from a model class or a class that another model
# module imports; a model class used as a value, subscripted, or read through an instance; and a
# model type alias or a ghost used as a value. A class variable's value is looked up in the class body
# first, so S.K is S.In, and W.K is the class variable W.B or the module's B.
import lib
from lib import C
from lib2 import R


def show(k):
    return k


a = C.extra
b = lib.D.missing
d = lib.Outer.Inner.nope
k = C
e = lib.Outer.Inner
show(C)
x = [C][0]
y = C[int]
r = R.nope
i = lib.C().N
t = lib.T
g = lib.g
k1 = lib.S.K.nope
k2 = lib.S.J.nope
k3 = lib.W.K.ping
