# An uncaught exception whose instance dict is a subclass of dict with a printing __iter__, while
# __main__ defines __dir__: CPython's lookups of __notes__ and print_file_and_line don't iterate the
# dict, so the tracer must not iterate it through that __iter__ either.
def __dir__():
    return []

class D(dict):
    def __iter__(self):
        print("D.__iter__")
        return dict.__iter__(self)

e = ValueError("v")
e.__dict__ = D()
print("before")
raise e
