# An uncaught exception that has print_file_and_line and whose msg is an AttributeError on
# __main__: CPython's traceback printer prints the msg in place of the exception, and the msg's
# suggestion runs the module's __dir__.
def __dir__():
    print("module __dir__")
    return ["total"]
import __main__
e = ValueError("v")
e.print_file_and_line = None
e.msg = AttributeError("x", name="totl", obj=__main__)
e.filename = None
e.lineno = 1
e.offset = None
e.text = None
raise e
