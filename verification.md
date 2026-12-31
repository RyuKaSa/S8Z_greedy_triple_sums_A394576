# Verification

## Level 1: Lean kernel

- **Status:** passed, 2026-12-21. `lean proof/Proof.lean`, Lean 4.29.0, core library only, about 7 s.
- **Output:**
```
[1, 2, 3, 4, 5, 7, 8, 10, 11, 13, 14, 15, 17, 18, 19, 21, 22, 23, 24, 26, 27, 28, 30, 31, 32, 33, 35, 36, 37, 39]
'GreedySum.conjecture1' depends on axioms: [propext, Classical.choice, Quot.sound]
'GreedySum.conjecture2' depends on axioms: [propext, Classical.choice, Quot.sound]
'GreedySum.conjecture3' depends on axioms: [propext, Classical.choice, Quot.sound]
'GreedySum.exists_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
```
The first line is a test (`#eval`): the first 30 terms, which agree with the data of the OEIS entry.
- **Search of the file:** no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` or `unsafe`.
- The original material had no `lean-toolchain` file. This repo adds one (`leanprover/lean4:v4.29.0`); the proof file is unchanged.

## Level 2: statement fidelity (Claude, AI review, light check)

- **Status:** passed, 2026-12-21.
- `Greedy` (line 17) states the rule of OEIS A394576: a(1) = 1; each next term is the smallest larger integer that is not a(k) + a(k+1) + a(k+2) for earlier k. `exists_unique` proves that exactly one sequence satisfies it.
- `conjecture1`: a(n) ≤ ⌊(4n−1)/3⌋ ≤ a(n) + 1, i.e. d(n) ∈ {0, 1}. The entry states a(n) ≤ ⌊(4n−1)/3⌋ (Conjecture 1) and that d is 0 or 1 (comment).
- `conjecture2`: d = 0 exactly on stable blocks from S j = (7·9^j+1)/8 to E j = (15·9^j+9)/8, of length 9^j + 2, with gaps of length 6·9^j − 2.
- `conjecture3`: in each gap, d follows (100)^((B−1)/4) (110)^B (100)^(3(B−1)/4) 1, with B = 9^j.
- The entry states Conjectures 2 and 3 only in words ("stable blocks", "exact binary structure of the gaps"). The Lean statements are precise versions of them, taken from the original attempt; their exact match with Thanh's wording was not checked beyond the entry.

## Second AI review (Claude Opus 5.6, 2026-12-31): passed

RyuKaSa left this review to Claude. It is an AI review in a new session. It is not a human review.

- **Lean:** the file compiles again, with the same output.
- **Statement:** `Greedy` and the three theorems were compared with the text of the OEIS entry. This closes the open point of the light check: the entry now gives exact formulas for S(k), E(k), G(k) and the word X^A Y^B X^C 1, and the Lean statements are the same with j = k − 1 for the blocks and j = k − 2 for the gaps.
- **Note:** `conjecture2` gives d = 0 inside each block. That the blocks are maximal follows from `conjecture3`, because each gap starts and ends with d = 1.
- **Independent test** (Python; the script is not in the repo): the greedy sequence to n = 112,000 has d in {0, 1}, and all blocks and gaps in this range are as stated.

## Level 3: human review (RyuKaSa)

- **Status:** not done. RyuKaSa left this review to Claude (see "Second AI review" above).
