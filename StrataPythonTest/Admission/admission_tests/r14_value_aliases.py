# dataclass and field reach the hash rules only as callees or decorators, never as values.
from dataclasses import dataclass, field
import dataclasses

dc = dataclass
dd = dataclasses.dataclass
f = field


@dataclass(frozen=True)
class P:
    x: int = field(**{"hash": True})
