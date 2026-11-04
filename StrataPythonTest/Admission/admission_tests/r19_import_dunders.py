# The import system's dunders are by design as attributes too, and binding them is not modelled.
import typing

l = typing.__loader__
s = typing.__spec__
__spec__ = None
__loader__ = None
