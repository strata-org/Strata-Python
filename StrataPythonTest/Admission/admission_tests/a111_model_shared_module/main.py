# A model value may reach a module through a program module that both import: main stores a
# lib.C in e's list, and d reads it back from e and calls fetch on it, when outside code imports
# main and then d. d imports no model module, and no module imports d, but the imports connect d
# to main through e, so d lists model-special-methods as unchecked and trusts the PySpec models,
# as main and e do.
import lib
import e

e.put(lib.C())
