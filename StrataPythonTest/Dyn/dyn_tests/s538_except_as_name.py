# except ... as __name__ deletes __name__; then a def's __module__ is None
try:
    raise ValueError
except ValueError as __name__:
    pass
def f(): pass
print(f.__module__)
