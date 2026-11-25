# A dunder may be read on a model class only if its model declares it (model-names): C declares
# __len__ but not __iter__.
import lib

print(lib.C.__len__, lib.C.__iter__)
