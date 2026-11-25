# A model value gets the rules of its declared builtin type: bool is admitted only as a type, so
# bool(lib.f_int()) is rejected (unmodelled-builtin), and the list holds neither float.hex nor
# int.bit_length, so their reads on a model value of that type are rejected (unmodelled-member).
import lib

b = bool(lib.f_int())
h = lib.f_float().hex()
n = lib.f_int().bit_length()
