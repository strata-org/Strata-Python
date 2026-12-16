# T inherits tuple's __getitem__, a slot wrapper of a type on T's MRO, so reversed() takes T as a
# sequence. A's __getitem__ is tuple's slot wrapper, and tuple isn't on A's MRO, so CPython leaves
# A's sq_item empty and reversed() doesn't take A as a sequence. The model stops with a gap there.
class T(tuple):
    pass


print(list(reversed(T((1, 2)))))


class A:
    __getitem__ = tuple.__getitem__

    def __len__(self):
        return 2


try:
    print(type(reversed(A())).__name__)
except TypeError as e:
    print("TypeError", e)
