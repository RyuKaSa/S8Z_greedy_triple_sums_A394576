# Greedy triple sums (A394576): the problem

_The text below was written by Claude Opus 5.5 and is copied without change from the original attempt._

## The problem

Let a(1) = 1. Then a(n+1) is the smallest integer larger than a(n) that is not a sum of three consecutive earlier terms: 1, 2, 3, 4, 5, 7, 8, 10, 11, 13, ...

Let d(n) = floor((4n-1)/3) - a(n). Conjectures (Hoang Xuan Thanh, OEIS [A394576](https://oeis.org/A394576), 2026):
1. d(n) is never negative.
2. There are blocks where d = 0, with lengths 9^k + 2.
3. Between two blocks, d follows an exact word made of 100 and 110.

> _Editor's note: the OEIS text is not copied here; see [OEIS A394576](https://oeis.org/A394576) for the entry (licensed CC BY-SA 4.0)._
