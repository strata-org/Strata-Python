# A dunder that a model class declares may be read through the class, as the callee of a call.
import lib

c = lib.C()
print(lib.C.__len__(c))
