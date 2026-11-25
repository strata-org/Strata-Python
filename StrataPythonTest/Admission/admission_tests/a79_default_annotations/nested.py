# A nested function's default that is a value of its annotation. PyLate v0's reader refuses
# nested functions, so it doesn't analyse this module.
def outer() -> int:
    def inner(v: int = 5) -> int:
        return v

    return inner()
