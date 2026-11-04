# By-design members win over the allowlists and the specs: reaching frames through sys, a
# module's __dict__, and a literal getattr of a denied attribute (r12_member_denials.specs).
import sys
import typing
import mylib
import threading

sys.settrace(None)
mods = sys.modules
d = typing.__dict__
e = mylib.__dict__
f = getattr(mylib, "__dict__")
g = mylib.other
