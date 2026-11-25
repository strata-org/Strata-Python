# A dict comprehension may have several for clauses, each over a name or a flat tuple of two or
# more names, all of them distinct (CMPR-1): the shapes of a script that lists tables by region,
# with filters in each clause, and a tuple target in a later clause. PyLate v0 doesn't analyse a
# module with one, so every analysis-based rule other than model-special-methods and
# model-callbacks is unchecked, and the module gets no hints.
def tables(listings: list[tuple[str, list[str]]]) -> dict[str, bool]:
    return {region + "/" + name: True
            for region, names in listings if region != "b"
            for name in names if name != "y"}


def missing(listings: list[tuple[str, list[str]]]) -> dict[str, bool]:
    return {region: True for region, names in listings if len(names) == 0}


def pairs(rows: list[list[tuple[str, int]]]) -> dict[str, int]:
    return {k: v for row in rows for k, v in row}


print(tables([("a", ["x", "y"]), ("b", ["z"])]))
print(missing([("a", []), ("b", ["z"])]))
print(pairs([[("a", 1)], [("b", 2), ("a", 3)]]))
