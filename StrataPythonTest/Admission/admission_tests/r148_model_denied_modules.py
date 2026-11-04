# A denied module is rejected even when a model declares it and its members, and so is sys.modules
# with a model of sys.
import atexit
import gc
import sys
from ctypes import c_int
from importlib import import_module
from signal import signal
from threading import get_ident
from weakref import finalize, ref

m = sys.modules
