# A failure inside PyLate v0 (an outcome that no site reports) keeps the module's facts back:
# no site reports the IndexError of the store `xs[i] = 1`.
xs = [1, 2]
i = len(xs) - 1
xs[i] = 1
