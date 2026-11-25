# A method's first parameter may be any value, since a call through the class may pass it one, so a
# dunder read on it, e.g. self.__len__(), is rejected (unmodelled-dunder), also when every call in
# the program passes an instance.
class K:
    def __len__(self) -> int:
        return 1

    def size(self) -> int:
        return self.__len__()


print(K().size())
