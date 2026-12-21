class A:
    @property
    def total(self):
        print('property read')
        return 1
    def m(self):
        return total
A().m()
