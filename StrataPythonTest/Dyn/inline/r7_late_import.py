# A name imported from a model module after main runs: main's call of next calls the built-in next, which
# advances the iterator. Refused: the import's store must come before main's definition.
def main():
    it = iter([1, 2, 3])
    firsts = [next(it) for k in [0, 1]]
    print(firsts, list(it))

main()
from demo_task import report as next
