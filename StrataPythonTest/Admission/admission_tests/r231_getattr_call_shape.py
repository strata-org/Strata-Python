# A call of `getattr` with a literal name gets the checks of the call that it makes:
# getattr(s, "split")(1, 2, 3, 4) calls s.split with four arguments, which str.split doesn't take.
# CPython raises TypeError.
s = "a b"
print(getattr(s, "split")(1, 2, 3, 4))
