# S's __getitem__ is str's slot wrapper, and str isn't on S's MRO. S inherits tuple's sq_item, so
# CPython keeps an sq_item and reversed() takes S as a sequence. The model doesn't follow the slots
# that a class inherits, and stops with a gap.
class S(tuple):
    __getitem__ = str.__getitem__


try:
    print(type(reversed(S((1, 2)))).__name__)
except TypeError as e:
    print("TypeError", e)
