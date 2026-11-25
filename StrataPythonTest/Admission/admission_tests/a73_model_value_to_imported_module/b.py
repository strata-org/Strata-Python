# A module that reaches no model, but that main imports and hands a model value: its
# model-special-methods is unchecked, as every rule of an imported module is.
def use(x: int) -> int:
    return x + 1
