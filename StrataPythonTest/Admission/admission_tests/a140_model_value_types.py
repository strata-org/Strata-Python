# The value of a call of a model function has the builtin type that the model declares for it:
# s.upper() and lib.f().split(",") read str's methods, which the list holds.
import lib

s = lib.f()
print(s.upper(), lib.f().split(","))
