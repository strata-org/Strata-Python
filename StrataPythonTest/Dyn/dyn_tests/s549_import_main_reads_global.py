# The script's module, imported as __main__, reads its globals: CPython prints "1 1".
x = 1
import __main__
print(x, __main__.x)
