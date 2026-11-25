# A stub that returns a PySpec model class is rejected when an instance of the class may hold a
# value of a type that the stub rule doesn't follow, or when the stub names it through a model
# submodule that the module doesn't import.
import lib
import nomodel.sub
from lib import A, make


def any_field() -> A: ...


def object_field() -> lib.O: ...


def bare_generic_field() -> lib.G: ...


def through_a_field() -> list[lib.N]: ...


def exception_base() -> lib.B: ...


def library_class_field() -> lib.U: ...


def function_field() -> lib.F: ...


def not_a_class() -> make: ...


def typed_dict_field() -> lib.TD: ...


def alias_field() -> lib.AL: ...


def class_variable() -> lib.CV: ...


def nested_class() -> lib.Outer: ...


def subclass() -> lib.Base: ...


class Holder:
    a: lib.A

    def __init__(self, a: lib.A) -> None:
        self.a = a


def program_class_field() -> Holder: ...


def closed() -> lib.Ok: ...


def unimported_submodule() -> lib.other.C: ...


# The read of nomodel.sub is rejected once, by unmodelled-member: not by this rule as well.
def no_model_package() -> nomodel.sub.C: ...
