# A program that reads, assigns or deletes a function's __defaults__ is not admitted
# (docs/PythonToDyn.md, §5.4). CPython 3.12 reads __defaults__ at each call, so h() below
# returns [10]. The semantics stops with a gap at the assignment, a py.setAttr of h.__defaults__.
def h(a=[]):
    return a

h.__defaults__ = ([10],)
print(h())
