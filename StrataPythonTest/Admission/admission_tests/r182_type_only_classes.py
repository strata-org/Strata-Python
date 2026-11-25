# int, float, bool, complex and object are admitted only as types (unmodelled-builtin): a call of
# one, or one as a value, e.g. as an argument or bound to a name that a call reads, is rejected.
def show(t) -> None:
    print(t)


print(int("3"), float(1))
show(bool)
Num = int
print(Num("4"))
