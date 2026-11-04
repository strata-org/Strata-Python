# A module is never a value, so getattr, setattr, hasattr and delattr can't reach its members by a
# computed name, even with a model of the module.
import sys
import sys as s


def name(parts: list) -> str:
    return parts[0] + parts[1]


getattr(sys, name(["setrecursion", "limit"]))(100)
setattr(sys, name(["exc", "epthook"]), name)
hasattr(s, name(["set", "profile"]))
delattr(sys, name(["unraisable", "hook"]))
