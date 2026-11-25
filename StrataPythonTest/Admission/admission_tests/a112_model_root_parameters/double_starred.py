# A **kwargs parameter may hold a model value, whatever its annotation.
def options(**kwargs: bool) -> int:
    return len(kwargs)
