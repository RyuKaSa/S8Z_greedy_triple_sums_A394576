# Novelty

**Status:** prior proof found after.

- **Conjecture 1:** D. Goyal, *A greedy sequence that avoids sums of three consecutive terms*, preprint and Lean in [dvgyl/oeis-proofs](https://github.com/dvgyl/oeis-proofs) (`lean/Entries/A394576.lean`, first commit 2026-10-24). It proves the bounds of Conjecture 1.
- **Conjectures 2 and 3:** K. Sardesai, *Equality intervals for greedy sequences avoiding consecutive sums*, preprint and Lean in [ksardesai/greedy-equality-intervals](https://github.com/ksardesai/greedy-equality-intervals) (2026-12-14). It proves Thanh's Conjecture 2.18 for every m ≥ 3: the maximal intervals where the window sum equals (m+1)n (Theorem 1), and the pattern at every threshold (Theorem 2). For m = 3, the window sum decides d on the next three positions (`block_step` in this file), so Conjectures 2 and 3 appear to follow. This translation was not checked formally.
- Both earlier proofs are in Lean, so this repo is not the first Lean proof of these results, as far as the translation above holds.
- The first search, before the attempt, missed both. Before solving, the model saw no proof of the results.
