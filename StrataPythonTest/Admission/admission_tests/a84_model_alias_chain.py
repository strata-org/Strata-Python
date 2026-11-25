# A return type that reaches int through 16 type aliases, as many as the IR follows: the IR states
# that the value is an int, so the call is admitted.
import lib

r = lib.f()
