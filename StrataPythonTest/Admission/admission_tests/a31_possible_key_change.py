# Writing an existing key while iterating changes no key, but PyLate v0 can't tell whether the key
# exists, so mutation-during-iteration is left unchecked, not rejected.
def f(d: dict) -> None:
    for k in d:
        d[k] = 0


f({"a": 1})
