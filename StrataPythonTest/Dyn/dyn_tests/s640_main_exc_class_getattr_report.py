# An uncaught exception whose class defines __getattr__ while __main__ defines __getattr__:
# CPython's traceback printer reads the exception's __notes__ and print_file_and_line, which call
# the class's __getattr__.
def __getattr__(name):
    print("module __getattr__", name)
    raise AttributeError(name)
class E(Exception):
    def __getattr__(self, name):
        print("E.__getattr__", name)
        raise AttributeError(name)
raise E("x")
