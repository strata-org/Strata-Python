# NameError in a function whose local self is a property object: the suggestion reads
# self.__isabstractmethod__, whose getter calls bool() of the getter's __isabstractmethod__.
class B:
    def __bool__(self):
        print("B.__bool__ runs")
        return False
def g(x):
    return 1
g.__isabstractmethod__ = B()
def h(self):
    return __isabstractmethod__
h(property(g))
