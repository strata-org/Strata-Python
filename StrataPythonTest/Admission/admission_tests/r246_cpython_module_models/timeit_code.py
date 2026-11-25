# timeit.timeit runs the code in a string.
import timeit

print(timeit.timeit("print('dynamic code ran')", number=1) >= 0.0)
