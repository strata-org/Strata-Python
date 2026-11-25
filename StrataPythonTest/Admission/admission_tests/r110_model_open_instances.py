# Values of open types that the program gets from a model without calling the model class: through
# a parameter of a module's function, to which outside code may pass an instance of an open model
# class, and through a call of __init__ through an instance, which gives None. A discarded call
# whose return type is Any is rejected too: only a discarded None is exempt. The IR states nothing
# about None.
import lib


def main(c: lib.C) -> int:
    r = c.m()
    return 0


d = lib.D()
i = d.__init__()
lib.make()
