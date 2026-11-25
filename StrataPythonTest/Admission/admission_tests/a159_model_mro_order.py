# The model's MRO of E (a159_model_mro_order.specs) is E, B, Exception, BaseException, object, so
# E.add_note is B.add_note, which returns an int, and the pass admits the program. A library whose
# class E(Exception, B) has the MRO E, Exception, BaseException, B, object breaks the trusted
# assumption about MROs: there CPython's E.add_note is BaseException.add_note, which returns None,
# and None + 1 raises TypeError.
import lib

try:
    lib.h()
except lib.E as e:
    r = lib.E.add_note(e, "x") + 1
