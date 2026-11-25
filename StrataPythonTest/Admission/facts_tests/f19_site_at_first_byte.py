iter({"k": 1})

# The obligation of iter(...) starts at the module's first byte, where an empty range would read as
# no range: py.hints.assumes gives it the range of its node. The comment stands last for this
# reason.
