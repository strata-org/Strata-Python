"""`unimported-name`: TypedDict used before its import.
"""
class A(TypedDict):
    x: int


from typing import TypedDict

a: A = {"x": 1}
