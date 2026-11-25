# The function f of the model module lib.C returns an int, though the class C of lib has a method
# f that returns Any: the two are different callables, which read alike as lib.C.f.
from lib.C import f

x = f(1)
