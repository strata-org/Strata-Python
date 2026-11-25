# A write of an attribute of a builtin value is rejected when the syntax shows the receiver: a
# display, a literal, a call of a builtin class, or a name bound once to one. A write through a
# receiver that the syntax doesn't decide is the analysis-based first-write-after-init.
xs = [1]
xs.append = 5
e = ValueError("x")
e.args = (1, 2)
(1).real = 2
[2].x = 3
dict().y = 4
