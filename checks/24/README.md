# Finite checks for revision 24

From the root of the extracted collection run

```sh
sh checks/24/rerun.sh
```

Use Python 3.10 or later with NumPy and a shell with `mktemp` and `diff`.
The replay here used CPython 3.12.16 and NumPy 2.3.5.
Set `PYTHON` to the path of another interpreter if needed.
Keep the sibling directories `16`, `18` and `23` under `checks`.
Four scripts reuse their field, rank or enumeration routines.

The runner enables assertions and compares each script's standard output
with its matching `.txt` file. It stops at the first failed assertion,
execution error or difference and leaves every saved log intact.
A complete run reports 21 matches.

Each script specifies its own finite range. For example, `questions.py`
finds optimal query counts on the small profile sets in `questions.txt`.
In `extension.txt`, zero individual pairs means the script tested whole
subspaces without looping over their points separately.
The Mo test in `choices.py` uses floating-point ranks. The branch calculation
in `branches.py` uses finite-field tables.

Agreement reproduces these examples. It supplies neither a proof in
general nor a Lean check. See `review/24` for the mathematical review.
