# A read of a name that no scope binds, or that CPython deletes before the read, raises NameError,
# as PyLate v0 models it: admitted. Here `except … as e` deletes a function's local e. (A
# module-level one that the module reads after the clause is rejected: r280_module_except_as_reads.)
def deleted() -> None:
    try:
        x = 1 // 0
    except ZeroDivisionError as e:
        pass
    try:
        print(e)
    except NameError:
        print("NameError")


deleted()
try:
    print(nosuch)
except NameError:
    print("NameError")
