# Uses that look neither at a model attribute nor at its class: CPython gives the same answer for
# any value, and so does the model, without a gap.
import boto3


class M(type):
    def __subclasscheck__(cls, sub):
        return True


class C(metaclass=M):
    pass


class K:
    def __contains__(self, x):
        return True

    def __getitem__(self, k):
        return "got"

    def __setitem__(self, k, v):
        pass

    def __imatmul__(self, o):
        return "imat"


def main():
    a = boto3.client
    print(a in [], a in (), a in iter([]), [].count(a), ().count(a))
    try:
        [].remove(a)
    except ValueError:
        print("remove: ValueError")
    try:
        ().index(a)
    except ValueError:
        print("index: ValueError")
    print(issubclass(a, ()), {}.pop(a, 42))
    try:
        {}.pop(a)
    except KeyError:
        print("pop: KeyError")
    print(object().__lt__(a), object().__ge__(a))
    k = K()
    k[a] = 1
    print(issubclass(a, C), a in k, k[a])
    k @= a
    print(k)


main()
