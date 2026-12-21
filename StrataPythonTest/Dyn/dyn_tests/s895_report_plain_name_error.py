# hasattr(self, "totl") on an instance of a class without hooks runs no code of the program.
class A:
    def __init__(self):
        self.total = 1
    def m(self):
        return totl
print("before")
A().m()
