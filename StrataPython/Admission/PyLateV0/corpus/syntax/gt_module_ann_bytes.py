"""A module-level annotation that names a builtin the analysis doesn't model: CPython binds
it, and the analysis reads the annotation as any value.
"""
data: bytes = None
