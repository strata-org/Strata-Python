# A read of a name that a builtin class, a builtin function or a builtin value doesn't have, but
# another type has, is rejected (unmodelled-member): str.append, len.upper and "a".append.
print(str.append, len.upper, "a".append)
