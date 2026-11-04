# Names that only look like rejected ones: methods, attributes and strings.
class Expr:
    def eval(self) -> int:
        return 0

    def compile(self) -> int:
        return 1


e = Expr()
r = e.eval() + e.compile()
s = "eval(x)"
