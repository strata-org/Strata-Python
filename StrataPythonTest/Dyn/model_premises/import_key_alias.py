# The counter-example of the import-key premise: `os.path` is listed as a model module, but
# CPython's module of that key is `posixpath`, which the set lists too. The model makes two
# modules, with the keys as their names, so it answers `False os.path` where CPython answers
# `True posixpath`.
import os.path
import posixpath

print(os.path is posixpath, os.path.__name__)
