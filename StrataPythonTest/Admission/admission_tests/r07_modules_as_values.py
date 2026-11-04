# A module is only the base of an attribute access, never a value, and nothing outside it
# writes its attributes.
import typing

t = typing
print(typing)
typing.Any = int
