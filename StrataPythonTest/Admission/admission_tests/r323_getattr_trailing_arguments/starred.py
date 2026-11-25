# As plain.py, with *[] after each name.
print(getattr(1, "bit_count", *[]))
print(getattr([1], "copy", *[]))
