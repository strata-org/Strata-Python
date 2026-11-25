# The class body reads sub before it binds it by a def, so the read gets pkg's global sub, the
# submodule that the import binds (rebinding), as a read that no scope binds would.
import pkg.sub


class C:
    def m(self, d=sub) -> None:
        pass

    def sub(self) -> int:
        return 7
