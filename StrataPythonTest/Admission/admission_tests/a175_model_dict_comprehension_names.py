# A dict that a function binds once to a dict comprehension counts as a container that the program
# built, at a parameter whose every part with type arguments is a mapping
# (a175_model_dict_comprehension_names.specs): the shape of a script that reports tables by region,
# a model call in a comprehension's filter, an Optional mapping, the same dict at several
# parameters of one call and as the whole argument of len there, and a dict bound in a loop before
# the call.
import lib


def report_tables(listings: list[tuple[str, list[str]]]) -> None:
    read_tables = {region + "/" + name: True
                   for region, names in listings for name in names}
    failed = {}
    streaming = {region + "/" + name: True
                 for region, names in listings for name in names
                 if lib.streams(region, name)}
    lib.report(read_tables, failed, streaming)


def counted(listings: list[tuple[str, list[str]]]) -> None:
    sizes = {region: len(names) for region, names in listings if lib.streams(region, "")}
    lib.count(sizes)


def optional() -> None:
    sizes = {r: n for r, n in [("a", 0)]}
    lib.maybe(sizes)


def repeated() -> None:
    d = {r: True for r, _ in [("a", 0)]}
    lib.report(d, d, d)


def length() -> None:
    d = {r: True for r, _ in [("a", 0)]}
    lib.take(d, len(d))


def last_of_loop() -> None:
    for i in range(2):
        d = {r + str(i): True for r, _ in [("a", 0)]}
    lib.take(d, 1)
