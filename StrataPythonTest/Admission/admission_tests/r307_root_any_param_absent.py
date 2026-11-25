# As in r306_root_object_param_absent, with x annotated Any.
from typing import Any


def h(x: Any) -> int:
    return x.indices(3)[0]
