class A:
    def __dir__(self):
        print('dir called')
        return ['color']
A().colour
