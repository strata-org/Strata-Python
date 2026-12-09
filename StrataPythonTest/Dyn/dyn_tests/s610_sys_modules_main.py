# sys.modules["__main__"] stops with a gap.
import sys
helper = 1
print(sys.modules["__main__"].helper)
