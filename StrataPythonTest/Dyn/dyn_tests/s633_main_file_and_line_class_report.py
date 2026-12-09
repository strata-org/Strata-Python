# An uncaught exception whose class defines print_file_and_line and a msg that is an
# AttributeError on __main__: CPython's traceback printer prints the msg in place of the
# exception, and the msg's suggestion runs the module's __dir__.
import __main__
def __dir__():
    print("module __dir__")
    return ["x"]
class E(Exception):
    print_file_and_line = True
    filename = None
    lineno = 1
    offset = None
    text = None
    msg = AttributeError("m", name="y", obj=__main__)
raise E("plain")
