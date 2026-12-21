# An uncaught exception whose instance dict holds a key of a subclass of str, while __main__ defines
# __dir__: CPython runs no code of the program, but the semantics doesn't tell whether the dict
# holds print_file_and_line or __notes__, so it stops with a gap.
def __dir__():
    print("module __dir__")
    return ["total"]
class S(str):
    pass
e = ValueError("v")
e.x = 1
e.__dict__[S("k")] = 1
raise e
