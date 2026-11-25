# Facts at every Call, Compare, BoolOp and IfExp go only on the instructions that define those
# values: a chained comparison, `and` and `x if c else y` end in a block parameter.
b = 2
c = len([b])
d = b < 3
e = 1 < b < 3
f = b and c
g = b if c else 1
