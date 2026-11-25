# The trust excludes E(lib.C()) from outside code, which would store a model value; E counts anyway.
class E(Exception):
    pass
