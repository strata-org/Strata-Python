# A dunder may not be read on a builtin value or class that the syntax shows (unmodelled-dunder):
# [].__len__(), str.__len__("a"), "a".__add__("b") and xs.__len__() after xs = [1].
xs = [1]
print([].__len__(), str.__len__("a"), "a".__add__("b"), xs.__len__())
