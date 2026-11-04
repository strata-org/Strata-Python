"""`chained-assignment`: a chained assignment whose targets rebind its value name.

CPython assigns the one tuple to both targets, so `m + 1` raises TypeError. Lowered once per
target, `m` would get the new `n`.
"""
n = (1, 2)
n, k = m = n
y = m + 1
