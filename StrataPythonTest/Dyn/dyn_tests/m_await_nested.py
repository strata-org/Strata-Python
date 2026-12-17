# An await or an async comprehension in a lambda or a generator expression of a function-body
# annotation makes that scope async, not the function: plain stays a plain function.  Known gap,
# pinned: CPython never compiles the annotation, so it has no code objects for these scopes, but
# the scope pass gives them qualified names.
def plain(b, z):
    x1: (a async for a in b) = 0
    x2: (await a for a in b) = 0
    x3: (lambda: await z()) = 0
    x4: (lambda: [a async for a in b]) = 0
    x5: ([c async for c in a] for a in b) = 0
    return 1
