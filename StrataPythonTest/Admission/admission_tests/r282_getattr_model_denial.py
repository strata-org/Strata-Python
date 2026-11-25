# getattr whose object is a PySpec model module is rejected (r282_getattr_model_denial.specs), so
# getattr(lib, "sub").sr, which the model binds to sys.setrecursionlimit, can't be reached either.
import lib.sub

getattr(lib, "sub").sr(10)
