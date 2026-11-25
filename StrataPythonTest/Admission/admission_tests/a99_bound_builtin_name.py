# A method that has a builtin's name, and the builtin called elsewhere: the analysis can't tell
# them apart, so it checks no rule.
class C:
    def sorted(self) -> int:
        return 1


print(sorted([3, 1]), C().sorted())
