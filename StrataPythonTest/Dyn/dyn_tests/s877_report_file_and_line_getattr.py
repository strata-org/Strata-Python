class E(Exception):
    def __getattr__(self, n):
        print('getattr', n)
        if n == 'print_file_and_line':
            return 1
        raise AttributeError(n)
raise E('x')
