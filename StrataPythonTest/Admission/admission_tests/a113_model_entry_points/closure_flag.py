# A function inside another counts whenever it has a parameter, also one annotated bool: outside
# code may call h, which make returns, with any value, and only a top-level function reads its
# annotations as the module does.
def make():
    def g(flag: bool) -> int:
        return len([flag])
    return g


h = make()
