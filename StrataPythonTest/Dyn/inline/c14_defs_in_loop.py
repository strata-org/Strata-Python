# The helpers and main defined inside a loop, so each is bound twice: refused.
for i in range(2):
    def h():
        return 1

    def main():
        print(h())

    main()
