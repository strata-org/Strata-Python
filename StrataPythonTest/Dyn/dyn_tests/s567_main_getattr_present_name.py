# A module __getattr__ and a bound x: import __main__ and __main__.x call no __getattr__, but
# from __main__ import x calls __getattr__("__path__"), so it stops with a gap.
calls = []
def __getattr__(name):
    calls.append(name)
    raise AttributeError(name)
x = 1
import __main__
print(calls)
y = __main__.x
print(calls, y)
from __main__ import x as z
print(calls, z)
