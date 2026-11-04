# A program can't set CPython's limit on the digits of conversions between int and str, even with a
# model of sys. The limit decides which conversions raise ValueError. On a program object,
# set_int_max_str_digits is an ordinary attribute.
import sys
import sys as s
from sys import set_int_max_str_digits
from sys import set_int_max_str_digits as simsd

sys.set_int_max_str_digits(640)
s.set_int_max_str_digits(640)
getattr(sys, "set_int_max_str_digits")(640)


class C:
    pass


C().set_int_max_str_digits()
