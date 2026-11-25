# None of these parameters can hold a model value, so model-special-methods stays checked.
from typing import Literal


def pick(b: bool, n: None, k: Literal[True, None], o: bool | None) -> bool:
    return b
