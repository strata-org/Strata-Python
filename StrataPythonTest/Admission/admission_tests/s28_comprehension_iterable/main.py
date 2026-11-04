# CPython 3.12 evaluates a comprehension's first iterable in the enclosing scope, where the names
# are the modules: dataclasses.field is used as a value there, and a.format_map is a call of
# module a's function, not a format string's method.
import dataclasses
import a

fields = [dataclasses for dataclasses in [dataclasses.field]]
maps = [a for a in [a.format_map({"k": 1})]]
