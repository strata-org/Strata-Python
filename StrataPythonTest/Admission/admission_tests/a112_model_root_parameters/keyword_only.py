# A keyword-only parameter that can't hold a model value keeps model-special-methods checked.
def keyword(*, k: bool) -> bool:
    return k
