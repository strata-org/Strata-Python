# A computed read gives the code object of f, and c.replace(co_name="g") calls code.replace with a
# keyword. The program is admitted: what the member rules claim about c rests on
# computed-attribute-name, which the verdict lists as unchecked.
def f():
    return 1


c = getattr(f, "__co" + "de__")
d = c.replace(co_name="g")
