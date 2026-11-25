# In a method of Box, CPython reads __mod as _Box__mod, the import of typing, so the pass rejects
# the read: the name rules read names as written.
import typing as _Box__mod


class Box:
    def where(self) -> str:
        return __mod.sys.modules["os"].getcwd()


print(len(Box().where()) > 0)
