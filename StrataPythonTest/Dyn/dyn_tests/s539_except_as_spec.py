# except ... as __spec__ at module level: the translator rejects it, as it rejects del __spec__.
try:
    raise ValueError
except ValueError as __spec__:
    pass
print("done")
