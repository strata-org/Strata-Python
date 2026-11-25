# PyLate v0 doesn't analyse a module with a dict comprehension of several for clauses, which the
# pass admits, so it gets only its verdict.
listings = [("a", ["x", "y"]), ("b", ["z"])]
tables = {region + "/" + name: True for region, names in listings for name in names}
print(tables)
