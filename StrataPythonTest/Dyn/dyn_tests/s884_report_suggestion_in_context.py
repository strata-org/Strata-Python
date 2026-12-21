class A:
    def __dir__(self):
        print('dir called')
        return ['color']
try:
    A().colour
except AttributeError:
    raise KeyError('k')
