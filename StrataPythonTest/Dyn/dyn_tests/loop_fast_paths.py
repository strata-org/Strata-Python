# The loops over a container's members skip a member only when the record knows its answer without
# a request: identity in a comparison of containers, an immediate's hash. These cases must still
# give CPython's answers.
class A:
    def __eq__(self, o):
        print("A.__eq__")
        return False
    def __hash__(self):
        print("A.__hash__")
        return 7
a = A()
print(a == a)
print([a] == [a])
print((a,) == (a,))
print((a, 1) < (a, 2))
nan = float("nan")
print(nan == nan)
big = 9007199254740993
print(big == 9007199254740992.0)
print((big,) == (9007199254740992.0,))
print(big > 9007199254740992.0)
print(hash(big) == hash(9007199254740992.0))
d = {big: "int"}
print(9007199254740992.0 in d)
s = {a}
print(a in s)
print({(a, "x"): 1}[(a, "x")])
print({"k": 1}["k"], ("k", 1) in {("k", 1)})
print(1 == True, (1,) == (True,), (1,) == (1.0,), (-0.0,) == (0,))
print(hash((1, True)) == hash((True, 1.0)))
