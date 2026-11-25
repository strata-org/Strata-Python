# L is len: the class's def L comes later, so the default reads the module's L (LOAD_NAME), and
# len(lib.C()) is rejected, since the model of C defines no __len__ (model-special-methods).
import lib

L = len


class K:
    def m(self, d=L(lib.C())) -> None:
        pass

    def L(self) -> int:
        return 7
