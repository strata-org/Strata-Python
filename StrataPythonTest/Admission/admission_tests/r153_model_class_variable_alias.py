# A class variable of a PySpec model class that is bound to a name that the model imports from a
# denied member gets that member's by-design rule: through a chain of class variables, at any
# depth of nested classes, and through model bases.
import lib

lib.C.K(10)
lib.C.J(10)
lib.C.G(0)
lib.C.Inner.H(10)
lib.D.K(10)
