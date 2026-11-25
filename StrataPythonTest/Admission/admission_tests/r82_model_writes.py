# A write or a delete of an attribute of a model class, a nested one too.
import lib

lib.C.x = 1
del lib.C.fetch
lib.Outer.Inner = 1
lib.Outer.Inner += 1
