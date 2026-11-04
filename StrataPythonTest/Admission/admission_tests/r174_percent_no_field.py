# With a literal format that has no positional field, CPython's % reads the right operand as a
# mapping unless the operand is a tuple: "abc" % xs and "abc" % d are rejected (unmodelled-syntax),
# while "abc" % () and "%s" % xs are admitted.
xs = [1]
d = {"a": 1}
print("abc" % xs, "abc" % d, "abc" % (), "%s" % xs)
