# AttributeError from super(): obj is the super object; CPython's dir() of it reads
# __dict__ through super_getattro, which runs B's property.
class B:
    @property
    def __dict__(self):
        print("B.__dict__ runs")
        return {}
class A(B):
    def m(self):
        return super().colour
A().m()
