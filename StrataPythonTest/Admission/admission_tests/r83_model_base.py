# A program class whose base is a model class is not admitted yet, so no program class shares an
# MRO with a model class.
import lib


class Mine(lib.C):
    pass
