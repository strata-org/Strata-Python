# As import_read.py, with one name for the import and the read: typing.sys is rejected.
import typing as mod


class Box:
    def where(self) -> str:
        return mod.sys.modules["os"].getcwd()


print(len(Box().where()) > 0)
