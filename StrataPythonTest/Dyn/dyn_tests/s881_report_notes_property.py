class E(Exception):
    @property
    def __notes__(self):
        print('notes read')
        return []
raise E('x')
