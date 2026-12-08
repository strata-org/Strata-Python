# Test: a stored key's __eq__ changes the dict during a lookup: it replaces the found value, which
# CPython reads after the lookup; then it deletes the key, which makes CPython restart the lookup
class K:
    def __init__(self, name, action):
        self.name = name
        self.action = action
    def __hash__(self):
        return 1
    def __eq__(self, other):
        a = self.action
        self.action = None
        if a is not None:
            a()
        return True
    def __repr__(self):
        return self.name
d = {}
def replace():
    d[stored] = "new"
stored = K("stored", replace)
d[stored] = "old"
print(d[K("probe", None)])
stored.action = replace
d[stored] = "old"
print(K("probe", None) in d, d[stored])
def delete():
    del d[stored]
stored.action = delete
try:
    print(d[K("probe", None)])
except KeyError as e:
    print("KeyError", e)
