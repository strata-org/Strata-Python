# Imports by computed names, and names that are not in the program text.
m = __import__("os")
from os.path import *
import importlib
from importlib import import_module
import runpy


def __getattr__(name):
    return name
