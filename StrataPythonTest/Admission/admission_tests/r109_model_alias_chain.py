# A return type that reaches int through 17 type aliases: the IR follows only 16 aliases and
# states nothing about the value, so the call whose value the program keeps is rejected.
import lib

r = lib.f()
