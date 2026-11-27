# A helper named like a built-in: refused, since the dataclass's generated __hash__ reads hash from the module's globals first, so inlining the helper would change what it reads.
import dataclasses
C = dataclasses.dataclass(unsafe_hash=True)(type('C', (), {'__module__': __name__, '__annotations__': {'a': int}}))

def hash(x):
    return 7

def main():
    print(hash(0))
    print(C(1).__hash__() == 7)

main()
