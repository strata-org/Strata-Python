# A call of a builtin data attribute is rejected, e.g. (1).real() or r.start() on a range, and so is
# a call of a builtin method that doesn't bind its signature, e.g. add_note(1, 2), since add_note
# takes one note (unmodelled-member).
e = ValueError("x")
e.add_note(1, 2)
print((1).real())
r = range(3)
print(r.start())
