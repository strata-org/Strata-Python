# Writing a dunder installs behaviour outside the class statement: __del__ and the hierarchy
# hooks are rejected by design, the others are not modelled yet.
class C:
    pass


def fin(self):
    pass


C.__del__ = fin
C.__instancecheck__ = fin
fin.__name__ = "f"
