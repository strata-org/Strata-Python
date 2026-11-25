# A field whose type nests type arguments deeper than 16 levels is open, since the IR records the
# deeper levels as an opaque type, so the stub that returns its class is rejected. A TypedDict field
# whose values' types are closed is closed, as a TypedDict that a model function returns is: the
# trusted assumption about element types covers the values of its declared keys, which the IR
# doesn't record.
import lib


def typed_dict_field() -> lib.TDOK: ...


def deep_field() -> lib.Deep: ...
