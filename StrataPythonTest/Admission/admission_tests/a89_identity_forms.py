# id as an argument of print, and compared with == or != to another id, also in a chain.
a = [1]
b = a
print(id(a))
print(id(a) == id(b), id(a) != id(b), id(a) == id(b) == id(a))
