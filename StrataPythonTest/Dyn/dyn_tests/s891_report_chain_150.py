# An uncaught exception whose context chain has 150 links, all plain.
prev = ValueError(0)
for i in range(1, 150):
    x = ValueError(i)
    x.__context__ = prev
    prev = x
raise prev
