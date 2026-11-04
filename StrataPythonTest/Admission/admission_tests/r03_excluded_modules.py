# Threads and signals, finalization, raw memory and the builtins module, also through the C
# modules behind them and through re-exports.
import threading
import _thread
from concurrent.futures import ThreadPoolExecutor
from signal import alarm
import weakref as w
import _weakrefset
import gc
import ctypes.util
import _pickle
import marshal
import builtins
from logging import threading as t
from dataclasses import FunctionType
import logging

logging.weakref.ref(print)
__builtins__.eval("1")
v = memoryview(b"ab")
