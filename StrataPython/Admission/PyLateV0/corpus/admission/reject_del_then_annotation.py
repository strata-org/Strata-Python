"""`unbound-annotation`: an annotation that names a deleted name.

CPython raises NameError.
"""
T = 1
del T
x: T = 1
