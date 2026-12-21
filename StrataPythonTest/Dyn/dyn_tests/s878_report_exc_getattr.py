class E(Exception):
    def __getattr__(self, n):
        print('getattr', n)
        raise AttributeError(n)
raise E('x')
