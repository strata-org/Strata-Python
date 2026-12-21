# dir() of an instance of a class without hooks runs no code of the program.
class A:
    def __init__(self):
        self.color = 1
print("before")
A().colour
