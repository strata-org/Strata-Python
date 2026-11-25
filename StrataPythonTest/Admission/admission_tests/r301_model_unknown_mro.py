# A model class with a standard-library base that the pass doesn't know (enum.Enum here) has no
# MRO that the pass can compute, so the pass doesn't know what its instances may read: E's
# instances read K, which the models bind to the builtin eval, and F's read the field code. The
# pass rejects every use of such a class, and a module that an instance may reach, at its import.
# O has an MRO, but its nested class N has none, so O's instances may read N.K, which is eval too.
import lib

try:
    lib.h()
except lib.E as e:
    e.K("1 + 1")
try:
    lib.h()
except lib.F as f:
    c = f.code
try:
    lib.h()
except lib.O as o:
    o.N.K("1 + 1")
