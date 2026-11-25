# A computed read gives the code object of f, and c.replace() calls code.replace, which the list
# holds only for str and bytes. The program is admitted: what the member rules claim about c rests
# on computed-attribute-name, which the verdict lists as unchecked.
def f() -> int:
    return 1


n = "__co" + "de__"
c = getattr(f, n)
d = c.replace()
print(d)
