class M(type):
    @property
    def __module__(cls):
        print('M.__module__')
        return 'pmod'
class E(Exception, metaclass=M):
    pass
raise E('x')
