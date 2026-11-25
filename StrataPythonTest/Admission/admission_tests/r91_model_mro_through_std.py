# The MRO of a model class runs through the real MROs of its standard-library bases. Z's MRO is
# Z, Y, X, W, OSError, V, ...: Z.errno is OSError's errno, not V's, and the model doesn't define
# it.
import lib

r = lib.Z.errno(1)
