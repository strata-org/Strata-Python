class Notes:
    def __len__(self):
        print('notes len')
        return 1
    def __getitem__(self, i):
        print('notes getitem', i)
        if i == 0:
            return 'n0'
        raise IndexError
e = ValueError('v')
e.__notes__ = Notes()
raise e
