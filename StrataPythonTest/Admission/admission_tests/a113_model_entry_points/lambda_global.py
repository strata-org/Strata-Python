# The trust excludes calls of h's lambda from outside; model-special-methods is unchecked anyway.
G = {"x": 1}
h = lambda a: [a.update({"n": 1}) for k in G]
