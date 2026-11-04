# Binding __import__ or __build_class__ in a module's globals has no effect on CPython's
# builtins, so it is admitted.
__import__ = None
__build_class__ = None
