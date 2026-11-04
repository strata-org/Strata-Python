# On a program object, a name that the pass denies as a member of sys is an ordinary attribute:
# only a reference to a module's member gets that rule.
class Job:
    def __init__(self) -> None:
        self.monitoring = True
        self.modules = [1]
        self.settrace = 0


j = Job()
print(j.monitoring)
print(j.modules)
