# Forms that the reject-by-default rules still admit: a read of a dict's keys, a subclass of list
# that adds a name that list doesn't have, and __mro__ on a program class.
d = {"a": 1}
print(list(d.keys()))


class E(list):
    def total(self):
        return 0


print(E.__mro__)
