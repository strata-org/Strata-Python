# A method f of the class C of module lib, and a function f of the model module lib.C: both read
# as lib.C.f, but they are different callables. lib.D.K is the class C, so lib.D.K.f is the method,
# whose return type is Any; lib2.R is the class C too.
from lib import D
from lib2 import R

x = D.K.f(1)
y = R.f(1)
