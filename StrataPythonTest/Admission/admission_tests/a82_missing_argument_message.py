# A call that misses both of its arguments, inside a try that reads the TypeError's message.
# CPython's message says that two arguments are missing, so the assert fails. This test pins
# the verdict on the program as of now.
def f(a, b):
    return a


msg = ""
try:
    f()
except TypeError as e:
    msg = e.args[0]
print(msg)
assert "missing 1 " in msg
print("assert passed")
