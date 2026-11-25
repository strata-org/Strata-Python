# The model of lib (a160_model_int_subclass.specs) declares that flags() returns an int, so ~x is
# -x - 1, and the pass admits the program. A library whose flags() returns a member of an
# enum.IntFlag class breaks the trusted assumption about the models' element types: CPython 3.12's
# IntFlag overrides ~, so ~F.A is F.B, 2, for a class F with the members A = 1 and B = 2, not -2.
import lib

x = ~lib.flags()
y = x + 0
