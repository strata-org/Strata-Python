# Union[dict] is dict, and Annotated[type, …] is type, as class bases.
from typing import Annotated, Union


class K(Union[dict]):
    def __getitem__(self, k):
        return 0


class M(Annotated[type, "meta"]):
    pass
