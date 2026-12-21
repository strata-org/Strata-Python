class N:
    def __str__(self):
        print('note str')
        return 'the note'
e = ValueError('v')
e.__notes__ = [N()]
raise e
