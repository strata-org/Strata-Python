class C:
    def __del__(self):
        raise ValueError('total 42')

def main():
    c = C()

main()
