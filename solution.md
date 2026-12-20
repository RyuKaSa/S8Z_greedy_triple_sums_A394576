# Greedy triple sums (A394576): the solution

_The text below was written by Claude Opus 5.5 and is copied without change from the original attempt._

## The idea of the proof

The sum of d on the window k, k+1, k+2 decides the three values d(3k+1), d(3k+2), d(3k+3).
If you apply this rule two times, each block gives the next block, nine times longer.

## How to read the Lean file

| Name | Content |
|---|---|
| `Sum3`, `Greedy` | The rule of the sequence |
| `rule` | The "window of three" rule |
| `scale_next` | One block gives the next block |
| `conjecture1`, `conjecture2`, `conjecture3` | The three results |
| `exists_unique` | The sequence exists and is unique |
