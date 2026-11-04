# Match captures bind names in every pattern form: a star, a mapping rest, an or-pattern with
# as, and a class pattern's keyword.
v = [1]
match v:
    case [*__getattr__]:
        pass
    case {**__dir__}:
        pass
    case (1 | 2) as __getattr__:
        pass
    case Point(x=__dir__):
        pass
