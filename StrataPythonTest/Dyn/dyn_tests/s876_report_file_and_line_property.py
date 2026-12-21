class E(Exception):
    @property
    def print_file_and_line(self):
        print('pfl read')
        raise AttributeError('print_file_and_line')
raise E('x')
