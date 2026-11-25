# A model class whose instances may read a class variable that the PySpec models bind to a member
# that the by-design rules deny (r250_model_class_variable_denials.specs) is rejected wherever the
# program names it other than as the base of an attribute read: a caught instance reads the member,
# e.g. e.K(10) calls sys.setrecursionlimit, and f.K("1 + 1") calls the builtin eval. D derives
# from E, so its instances read E.K, and the nested class O.I binds K, which o.I.K reads. A read of
# the class variable through the class, lib.F.K, gets the member's rule too.
import lib

try:
    lib.h()
except lib.E as e:
    e.K(10)
try:
    lib.h()
except lib.F as f:
    v = f.K("1 + 1")
try:
    lib.h()
except lib.D as d:
    d.K(10)
try:
    lib.h()
except lib.O as o:
    o.I.K(10)
v = lib.F.K("2")
