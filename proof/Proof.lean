/-
  The greedy sequence of OEIS A394576, and a proof of Conjectures 1, 2 and 3 of its entry
  (Hoang Xuan Thanh, May and September 2026).

  a(1) = 1, and a(n+1) is the smallest integer greater than a(n) that is not a sum
  a(k) + a(k+1) + a(k+2) of three consecutive earlier terms.

  Only the Lean 4 core library is used (no Mathlib).
-/
namespace GreedySum

/-- `v` is a sum of three consecutive terms among `a 1, ..., a n`. -/
def Sum3 (a : Nat → Nat) (n v : Nat) : Prop :=
  ∃ k, 1 ≤ k ∧ k + 2 ≤ n ∧ v = a k + a (k + 1) + a (k + 2)

/-- The greedy rule of the OEIS entry. -/
structure Greedy (a : Nat → Nat) : Prop where
  one : a 1 = 1
  up : ∀ n, 1 ≤ n → a n < a (n + 1)
  free : ∀ n, 1 ≤ n → ¬ Sum3 a n (a (n + 1))
  least : ∀ n v, 1 ≤ n → a n < v → v < a (n + 1) → Sum3 a n v

/-- Near form: `a n` is `⌊(4n-1)/3⌋` or one less, with equality if 3 divides `n`. -/
def Near (a : Nat → Nat) (n : Nat) : Prop :=
  a n ≤ (4 * n - 1) / 3 ∧ (4 * n - 1) / 3 ≤ a n + 1 ∧ (n % 3 = 0 → a n = (4 * n - 1) / 3)

theorem near_sum {a : Nat → Nat} {k : Nat} (hk : 1 ≤ k)
    (h0 : Near a k) (h1 : Near a (k + 1)) (h2 : Near a (k + 2)) :
    4 * k ≤ a k + a (k + 1) + a (k + 2) ∧ a k + a (k + 1) + a (k + 2) ≤ 4 * k + 2 := by
  obtain ⟨a1, a2, a3⟩ := h0
  obtain ⟨b1, b2, b3⟩ := h1
  obtain ⟨c1, c2, c3⟩ := h2
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with h | h | h
  · have := a3 h; omega
  · have := c3 (by omega); omega
  · have := b3 (by omega); omega

/-- The three terms of block `k`: the block `{4k, ..., 4k+3}` without the sum number `k`. -/
def Block (a : Nat → Nat) (k : Nat) : Prop :=
  a (3 * k + 1) = 4 * k + 1 - (if 0 < a k + a (k + 1) + a (k + 2) - 4 * k then 1 else 0) ∧
  a (3 * k + 2) = 4 * k + 2 - (if 1 < a k + a (k + 1) + a (k + 2) - 4 * k then 1 else 0) ∧
  a (3 * k + 3) = 4 * k + 3

theorem sum_index {a : Nat → Nat} {n v k : Nat} (hN : ∀ i, 1 ≤ i → i ≤ n → Near a i)
    (hs : Sum3 a n v) (h1 : 4 * k ≤ v) (h2 : v ≤ 4 * k + 3) :
    v = a k + a (k + 1) + a (k + 2) ∧ v ≤ 4 * k + 2 := by
  obtain ⟨i, hi, hin, hv⟩ := hs
  have := near_sum hi (hN i hi (by omega)) (hN (i + 1) (by omega) (by omega))
    (hN (i + 2) (by omega) (by omega))
  have : i = k := by omega
  subst this
  omega

/-- Main step: if the first `3k` terms are near, then block `k` has the stated form. -/
theorem block_step {a : Nat → Nat} (h : Greedy a) {k : Nat} (hk : 1 ≤ k)
    (hN : ∀ i, 1 ≤ i → i ≤ 3 * k → Near a i) :
    Block a k ∧ ∀ i, 1 ≤ i → i ≤ 3 * k + 3 → Near a i := by
  have hs := near_sum hk (hN k hk (by omega)) (hN (k + 1) (by omega) (by omega))
    (hN (k + 2) (by omega) (by omega))
  have h0 : a (3 * k) = 4 * k - 1 := by
    have := (hN (3 * k) (by omega) (by omega)).2.2 (by omega)
    omega
  -- generic facts on the sum number k
  have hsum : ∀ n, 3 * k ≤ n → Sum3 a n (a k + a (k + 1) + a (k + 2)) :=
    fun n hn => ⟨k, hk, by omega, rfl⟩
  -- first term of the block
  have u1 := h.up (3 * k) (by omega)
  have f1 := h.free (3 * k) (by omega)
  have l1 := h.least (3 * k)
  have e1 : a (3 * k + 1) =
      4 * k + 1 - (if 0 < a k + a (k + 1) + a (k + 2) - 4 * k then 1 else 0) := by
    split
    · rename_i hpos
      by_cases hlt : 4 * k < a (3 * k + 1)
      · have := sum_index (k := k) hN (l1 (4 * k) (by omega) (by omega) hlt) (Nat.le_refl _) (by omega)
        omega
      · omega
    · rename_i hpos
      have hz : a k + a (k + 1) + a (k + 2) = 4 * k := by omega
      have hne : a (3 * k + 1) ≠ 4 * k := by
        intro he
        apply f1
        rw [he, ← hz]
        exact hsum _ (Nat.le_refl _)
      by_cases hlt : 4 * k + 1 < a (3 * k + 1)
      · have := sum_index (k := k) hN (l1 (4 * k + 1) (by omega) (by omega) hlt) (by omega) (by omega)
        omega
      · omega
  have hN1 : ∀ i, 1 ≤ i → i ≤ 3 * k + 1 → Near a i := by
    intro i hi1 hi2
    by_cases hi : i ≤ 3 * k
    · exact hN i hi1 hi
    · have : i = 3 * k + 1 := by omega
      subst this
      refine ⟨?_, ?_, by omega⟩ <;> · rw [e1]; split <;> omega
  -- second term
  have u2 := h.up (3 * k + 1) (by omega)
  have f2 := h.free (3 * k + 1) (by omega)
  have l2 := h.least (3 * k + 1)
  have e2 : a (3 * k + 2) =
      4 * k + 2 - (if 1 < a k + a (k + 1) + a (k + 2) - 4 * k then 1 else 0) := by
    have u2' : a (3 * k + 1) < a (3 * k + 2) := u2
    have f2' : ¬ Sum3 a (3 * k + 1) (a (3 * k + 2)) := f2
    split
    · rename_i hpos
      rw [if_pos (by omega)] at e1
      by_cases hlt : 4 * k + 1 < a (3 * k + 2)
      · have := sum_index (k := k) hN1 (l2 (4 * k + 1) (by omega) (by omega) hlt) (by omega) (by omega)
        omega
      · omega
    · rename_i hpos
      have hne : a (3 * k + 2) ≠ 4 * k + 1 := by
        intro he
        by_cases hz : 0 < a k + a (k + 1) + a (k + 2) - 4 * k
        · apply f2'
          have : a k + a (k + 1) + a (k + 2) = 4 * k + 1 := by omega
          rw [he, ← this]
          exact hsum _ (by omega)
        · rw [if_neg hz] at e1
          omega
      have hge : 4 * k ≤ a (3 * k + 1) := by rw [e1]; split <;> omega
      have hle : a (3 * k + 1) < 4 * k + 2 := by rw [e1]; split <;> omega
      by_cases hlt : 4 * k + 2 < a (3 * k + 2)
      · have := sum_index (k := k) hN1 (l2 (4 * k + 2) (by omega) hle hlt) (by omega) (by omega)
        omega
      · omega
  have hN2 : ∀ i, 1 ≤ i → i ≤ 3 * k + 2 → Near a i := by
    intro i hi1 hi2
    by_cases hi : i ≤ 3 * k + 1
    · exact hN1 i hi1 hi
    · have : i = 3 * k + 2 := by omega
      subst this
      refine ⟨?_, ?_, by omega⟩ <;> · rw [e2]; split <;> omega
  -- third term
  have u3 : a (3 * k + 2) < a (3 * k + 3) := h.up (3 * k + 2) (by omega)
  have f3 : ¬ Sum3 a (3 * k + 2) (a (3 * k + 3)) := h.free (3 * k + 2) (by omega)
  have l3 := h.least (3 * k + 2)
  have e3 : a (3 * k + 3) = 4 * k + 3 := by
    have hle : a (3 * k + 2) < 4 * k + 3 := by rw [e2]; split <;> omega
    have hge : 4 * k + 1 ≤ a (3 * k + 2) := by rw [e2]; split <;> omega
    have hne : a (3 * k + 3) ≠ 4 * k + 2 := by
      intro he
      by_cases hz : 1 < a k + a (k + 1) + a (k + 2) - 4 * k
      · apply f3
        have : a k + a (k + 1) + a (k + 2) = 4 * k + 2 := by omega
        rw [he, ← this]
        exact hsum _ (by omega)
      · rw [if_neg hz] at e2
        omega
    by_cases hlt : 4 * k + 3 < a (3 * k + 3)
    · have := sum_index (k := k) hN2 (l3 (4 * k + 3) (by omega) hle hlt) (by omega) (by omega)
      omega
    · omega
  refine ⟨⟨e1, e2, e3⟩, ?_⟩
  intro i hi1 hi2
  by_cases hi : i ≤ 3 * k + 2
  · exact hN2 i hi1 hi
  · have : i = 3 * k + 3 := by omega
    subst this
    refine ⟨?_, ?_, ?_⟩ <;> omega

theorem first_three {a : Nat → Nat} (h : Greedy a) : a 1 = 1 ∧ a 2 = 2 ∧ a 3 = 3 := by
  have h1 := h.one
  have u1 : a 1 < a 2 := h.up 1 (by omega)
  have u2 : a 2 < a 3 := h.up 2 (by omega)
  have h2 : a 2 = 2 := by
    by_cases hlt : 2 < a 2
    · obtain ⟨k, _, h3, _⟩ := h.least 1 2 (by omega) (by omega) hlt
      omega
    · omega
  have h3 : a 3 = 3 := by
    by_cases hlt : 3 < a 3
    · obtain ⟨k, _, h3, _⟩ := h.least 2 3 (by omega) (by omega) hlt
      omega
    · omega
  exact ⟨h1, h2, h3⟩

theorem near_all {a : Nat → Nat} (h : Greedy a) :
    ∀ k, ∀ i, 1 ≤ i → i ≤ 3 * k + 3 → Near a i
  | 0 => by
    obtain ⟨h1, h2, h3⟩ := first_three h
    intro i hi1 hi2
    have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with hi | hi | hi <;> subst hi <;> refine ⟨?_, ?_, ?_⟩ <;> omega
  | k + 1 => by
    have ih := near_all h k
    exact (block_step h (k := k + 1) (by omega) (fun i a b => ih i a (by omega))).2

theorem block_all {a : Nat → Nat} (h : Greedy a) (k : Nat) (hk : 1 ≤ k) : Block a k :=
  (block_step h hk (fun i a b => near_all h k i a (by omega))).1

/-- **Conjecture 1**: `a(n) ≤ ⌊(4n-1)/3⌋`. The lower bound `⌊(4n-1)/3⌋ - 1` is also true. -/
theorem conjecture1 {a : Nat → Nat} (h : Greedy a) (n : Nat) (hn : 1 ≤ n) :
    a n ≤ (4 * n - 1) / 3 ∧ (4 * n - 1) / 3 ≤ a n + 1 := by
  have := near_all h n n hn (by omega)
  exact ⟨this.1, this.2.1⟩

/-! ## The defect `d(n) = ⌊(4n-1)/3⌋ - a(n)` and its self-similar rule -/

def defect (a : Nat → Nat) (n : Nat) : Nat := (4 * n - 1) / 3 - a n

/-- Sum of the defect on a window of three positions. -/
def win (a : Nat → Nat) (k : Nat) : Nat := defect a k + defect a (k + 1) + defect a (k + 2)

theorem win_sum {a : Nat → Nat} (h : Greedy a) {k : Nat} (hk : 1 ≤ k) :
    a k + a (k + 1) + a (k + 2) + win a k = 4 * k + 2 := by
  have h0 := near_all h k k hk (by omega)
  have h1 := near_all h k (k + 1) (by omega) (by omega)
  have h2 := near_all h k (k + 2) (by omega) (by omega)
  unfold win defect
  have := h0.1
  have := h1.1
  have := h2.1
  have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases this with h | h | h <;> omega

/-- The rule: a window with sum `0, 1, 2` at `k` gives `110, 100, 000` at `3k+1, 3k+2, 3k+3`. -/
theorem rule {a : Nat → Nat} (h : Greedy a) {k : Nat} (hk : 1 ≤ k) :
    win a k ≤ 2 ∧
    defect a (3 * k + 1) = (if win a k ≤ 1 then 1 else 0) ∧
    defect a (3 * k + 2) = (if win a k = 0 then 1 else 0) ∧
    defect a (3 * k + 3) = 0 := by
  have hw := win_sum h hk
  obtain ⟨b1, b2, b3⟩ := block_all h k hk
  have hs := near_sum hk (near_all h k k hk (by omega))
    (near_all h k (k + 1) (by omega) (by omega)) (near_all h k (k + 2) (by omega) (by omega))
  refine ⟨by omega, ?_, ?_, ?_⟩
  · unfold defect
    rw [b1]
    split <;> split <;> omega
  · unfold defect
    rw [b2]
    split <;> split <;> omega
  · unfold defect
    rw [b3]
    omega

/-! ## The exact block structure -/

/-- Induction hypothesis for one scale: zero defect on `[S, E]`, and window sum 1 just before. -/
structure Scale (a : Nat → Nat) (S E : Nat) : Prop where
  pos : 1 ≤ S
  three : E % 3 = 0
  len : S + 2 ≤ E
  wide : E ≤ 3 * S
  zero : ∀ n, S ≤ n → n ≤ E → defect a n = 0
  before : ∀ k, E ≤ 3 * k → k < S → win a k = 1

/-- The exact word of the defect between block `[S, E]` and block `[9S-1, 9E-9]`. -/
structure Gap (a : Nat → Nat) (S E : Nat) : Prop where
  /-- pattern 100 100 ... -/
  part1 : ∀ n, E < n → n ≤ 3 * S → defect a n = if n % 3 = 1 then 1 else 0
  /-- pattern 110 110 ... -/
  part2 : ∀ n, 3 * S < n → n ≤ 3 * E - 3 → defect a n = if n % 3 = 0 then 0 else 1
  /-- pattern 100 100 ... 1 -/
  part3 : ∀ n, 3 * E - 3 < n → n ≤ 9 * S → defect a n = if n % 3 = 1 then 1 else 0

theorem split3 (n : Nat) (hn : 1 ≤ n) :
    ∃ k, n = 3 * k + 1 ∨ n = 3 * k + 2 ∨ n = 3 * k + 3 :=
  ⟨(n - 1) / 3, by omega⟩

/-- A window sum 1 gives the pattern 100. -/
theorem of_win1 {a} (h : Greedy a) {k n : Nat} (hk : 1 ≤ k) (hw : win a k = 1)
    (hn : n = 3 * k + 1 ∨ n = 3 * k + 2 ∨ n = 3 * k + 3) :
    defect a n = if n % 3 = 1 then 1 else 0 := by
  obtain ⟨_, r1, r2, r3⟩ := rule h hk
  rw [hw] at r1 r2
  simp at r1 r2
  rcases hn with hn | hn | hn <;> subst hn
  · rw [if_pos (by omega)]; exact r1
  · rw [if_neg (by omega)]; exact r2
  · rw [if_neg (by omega)]; exact r3

theorem scale_gap {a} (h : Greedy a) {S E : Nat} (s : Scale a S E) : Gap a S E := by
  obtain ⟨hS, h3, hlen, hwide, hz, hb⟩ := s
  have p1 : ∀ n, E < n → n ≤ 3 * S → defect a n = if n % 3 = 1 then 1 else 0 := by
    intro n h1 h2
    obtain ⟨k, hk⟩ := split3 n (by omega)
    exact of_win1 h (by omega) (hb k (by omega) (by omega)) hk
  have p2 : ∀ n, 3 * S < n → n ≤ 3 * E - 3 → defect a n = if n % 3 = 0 then 0 else 1 := by
    intro n h1 h2
    obtain ⟨k, hk⟩ := split3 n (by omega)
    have w : win a k = 0 := by
      unfold win
      rw [hz k (by omega) (by omega), hz (k + 1) (by omega) (by omega),
        hz (k + 2) (by omega) (by omega)]
    obtain ⟨_, r1, r2, r3⟩ := rule h (k := k) (by omega)
    rw [w] at r1 r2
    simp at r1 r2
    rcases hk with hk | hk | hk <;> subst hk
    · rw [if_neg (by omega)]; exact r1
    · rw [if_neg (by omega)]; exact r2
    · rw [if_pos (by omega)]; exact r3
  -- values just after E and 3S
  have hE1 : defect a (E + 1) = 1 := by
    by_cases hc : E + 1 ≤ 3 * S
    · rw [p1 (E + 1) (by omega) hc, if_pos (by omega)]
    · rw [p2 (E + 1) (by omega) (by omega), if_neg (by omega)]
  have hS1 : defect a (3 * S + 1) = 1 := by
    rw [p2 (3 * S + 1) (by omega) (by omega), if_neg (by omega)]
  refine ⟨p1, p2, ?_⟩
  intro n h1 h2
  obtain ⟨k, hk⟩ := split3 n (by omega)
  refine of_win1 h (by omega) ?_ hk
  -- window sum 1 for E-1 ≤ k ≤ 3S-1
  have val : ∀ i, E < i → i ≤ 3 * S + 1 → defect a i = if i % 3 = 1 then 1 else 0 := by
    intro i hi1 hi2
    by_cases hc : i ≤ 3 * S
    · exact p1 i hi1 hc
    · have : i = 3 * S + 1 := by omega
      subst this
      rw [hS1, if_pos (by omega)]
  unfold win
  by_cases c1 : k = E - 1
  · have e1 : k + 1 = E := by omega
    have e2 : k + 2 = E + 1 := by omega
    rw [e1, e2, hE1, hz E (by omega) (by omega), hz k (by omega) (by omega)]
  · by_cases c2 : k = E
    · subst c2
      rw [hz k (by omega) (by omega), hE1]
      by_cases c3 : k + 2 ≤ 3 * S + 1
      · rw [val (k + 2) (by omega) c3, if_neg (by omega)]
      · -- then E = 3S and k ≤ 3S-1 is false
        omega
    · rw [val k (by omega) (by omega), val (k + 1) (by omega) (by omega),
        val (k + 2) (by omega) (by omega)]
      have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
      rcases this with hm | hm | hm
      · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

theorem scale_next {a} (h : Greedy a) {S E : Nat} (s : Scale a S E) :
    Scale a (9 * S - 1) (9 * E - 9) := by
  obtain ⟨p1, p2, p3⟩ := scale_gap h s
  obtain ⟨hS, h3, hlen, hwide, hz, hb⟩ := s
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  · intro n h1 h2
    by_cases hc : n ≤ 9 * S
    · rw [p3 n (by omega) hc, if_neg (by omega)]
    · obtain ⟨k, hk⟩ := split3 n (by omega)
      -- window sum 2 for 3S ≤ k ≤ 3E-4
      have w : win a k = 2 := by
        have v0 : defect a k = if k % 3 = 0 then 0 else 1 := by
          by_cases c : k = 3 * S
          · rw [if_pos (by omega)]
            by_cases c3 : k ≤ E
            · exact hz k (by omega) c3
            · rw [p1 k (by omega) (by omega), if_neg (by omega)]
          · exact p2 k (by omega) (by omega)
        have v1 : defect a (k + 1) = if (k + 1) % 3 = 0 then 0 else 1 :=
          p2 (k + 1) (by omega) (by omega)
        have v2 : defect a (k + 2) = if (k + 2) % 3 = 0 then 0 else 1 := by
          by_cases c : k + 2 ≤ 3 * E - 3
          · exact p2 (k + 2) (by omega) c
          · rw [p3 (k + 2) (by omega) (by omega), if_pos (by omega), if_neg (by omega)]
        unfold win
        rw [v0, v1, v2]
        have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases this with hm | hm | hm
        · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
      obtain ⟨_, r1, r2, r3⟩ := rule h (k := k) (by omega)
      rw [w] at r1 r2
      simp at r1 r2
      rcases hk with hk | hk | hk <;> subst hk
      · exact r1
      · exact r2
      · exact r3
  · intro k h1 h2
    have v0 : defect a k = if k % 3 = 1 then 1 else 0 := by
      by_cases c : k = 3 * E - 3
      · rw [p2 k (by omega) (by omega), if_pos (by omega), if_neg (by omega)]
      · exact p3 k (by omega) (by omega)
    have v1 := p3 (k + 1) (by omega) (by omega)
    have v2 := p3 (k + 2) (by omega) (by omega)
    unfold win
    rw [v0, v1, v2]
    have : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases this with hm | hm | hm
    · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega)]
    · rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]

/-- Start of stable block number `j + 1`. -/
def S (j : Nat) : Nat := (7 * 9 ^ j + 1) / 8
/-- End of stable block number `j + 1`. -/
def E (j : Nat) : Nat := (15 * 9 ^ j + 9) / 8

theorem nine_mod (j : Nat) : 9 ^ j % 8 = 1 := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.pow_succ]; omega

theorem S_succ (j : Nat) : S (j + 1) = 9 * S j - 1 := by
  have := nine_mod j
  unfold S
  rw [Nat.pow_succ]
  omega

theorem E_succ (j : Nat) : E (j + 1) = 9 * E j - 9 := by
  have := nine_mod j
  unfold E
  rw [Nat.pow_succ]
  omega

theorem scale_all {a} (h : Greedy a) : ∀ j, Scale a (S j) (E j)
  | 0 => by
    obtain ⟨h1, h2, h3⟩ := first_three h
    show Scale a 1 3
    refine ⟨by omega, by omega, by omega, by omega, ?_, by intro k _ _; omega⟩
    intro n hn1 hn2
    have : n = 1 ∨ n = 2 ∨ n = 3 := by omega
    unfold defect
    rcases this with hn | hn | hn <;> subst hn <;> omega
  | j + 1 => by
    rw [S_succ, E_succ]
    exact scale_next h (scale_all h j)

/-- **Conjecture 2**: in the stable block `j`, the formula `a(n) = ⌊(4n-1)/3⌋` is exact,
    the block has length `9^j + 2`, and the next block starts after a gap of `6·9^j - 2`. -/
theorem conjecture2 {a} (h : Greedy a) (j : Nat) :
    (∀ n, S j ≤ n → n ≤ E j → a n = (4 * n - 1) / 3) ∧
    E j + 1 = S j + (9 ^ j + 2) ∧ S (j + 1) = E j + 1 + (6 * 9 ^ j - 2) := by
  refine ⟨fun n h1 h2 => ?_, ?_, ?_⟩
  · have s := scale_all h j
    have z := s.zero n h1 h2
    have hn : 1 ≤ n := by have := s.pos; omega
    have c := conjecture1 h n hn
    unfold defect at z
    omega
  · have := nine_mod j
    unfold S E
    omega
  · have := nine_mod j
    have : 1 ≤ 9 ^ j := Nat.pos_of_ne_zero (by omega)
    unfold S E
    rw [Nat.pow_succ]
    omega

/-- **Conjecture 3**: the exact word of the defect in each gap. With `B = 9^j`, the gap after
    block `j` is `(100)^((B-1)/4) (110)^B (100)^(3(B-1)/4) 1`. -/
theorem conjecture3 {a} (h : Greedy a) (j : Nat) :
    let A := (9 ^ j - 1) / 4
    let B := 9 ^ j
    let C := 3 * (9 ^ j - 1) / 4
    (∀ i, i < A → defect a (E j + 1 + 3 * i) = 1 ∧ defect a (E j + 1 + 3 * i + 1) = 0 ∧
      defect a (E j + 1 + 3 * i + 2) = 0) ∧
    (∀ i, i < B → defect a (E j + 1 + 3 * A + 3 * i) = 1 ∧
      defect a (E j + 1 + 3 * A + 3 * i + 1) = 1 ∧
      defect a (E j + 1 + 3 * A + 3 * i + 2) = 0) ∧
    (∀ i, i < C → defect a (E j + 1 + 3 * A + 3 * B + 3 * i) = 1 ∧
      defect a (E j + 1 + 3 * A + 3 * B + 3 * i + 1) = 0 ∧
      defect a (E j + 1 + 3 * A + 3 * B + 3 * i + 2) = 0) ∧
    defect a (E j + 1 + 3 * A + 3 * B + 3 * C) = 1 ∧
    E j + 1 + 3 * A + 3 * B + 3 * C + 1 = S (j + 1) := by
  intro A B C
  have s := scale_all h j
  obtain ⟨p1, p2, p3⟩ := scale_gap h s
  have h3 := s.three
  have hm := nine_mod j
  have hS : S j = (7 * 9 ^ j + 1) / 8 := rfl
  have hE : E j = (15 * 9 ^ j + 9) / 8 := rfl
  have hA : A = (9 ^ j - 1) / 4 := rfl
  have hB : B = 9 ^ j := rfl
  have hC : C = 3 * (9 ^ j - 1) / 4 := rfl
  have hSs := S_succ j
  generalize 9 ^ j = N at *
  generalize A = A' at *
  generalize B = B' at *
  generalize C = C' at *
  have r1 : E j + 3 * A' = 3 * S j := by omega
  have r2 : 3 * S j + 3 * B' = 3 * E j - 3 := by omega
  have r3 : 3 * E j - 3 + 3 * C' + 3 = 9 * S j := by omega
  refine ⟨?_, ?_, ?_, ?_, by omega⟩
  · intro i hi
    refine ⟨?_, ?_, ?_⟩
    · rw [p1 _ (by omega) (by omega), if_pos (by omega)]
    · rw [p1 _ (by omega) (by omega), if_neg (by omega)]
    · rw [p1 _ (by omega) (by omega), if_neg (by omega)]
  · intro i hi
    refine ⟨?_, ?_, ?_⟩
    · rw [p2 _ (by omega) (by omega), if_neg (by omega)]
    · rw [p2 _ (by omega) (by omega), if_neg (by omega)]
    · rw [p2 _ (by omega) (by omega), if_pos (by omega)]
  · intro i hi
    refine ⟨?_, ?_, ?_⟩
    · rw [p3 _ (by omega) (by omega), if_pos (by omega)]
    · rw [p3 _ (by omega) (by omega), if_neg (by omega)]
    · rw [p3 _ (by omega) (by omega), if_neg (by omega)]
  · rw [p3 _ (by omega) (by omega), if_pos (by omega)]

/-! ## The greedy sequence exists and is unique -/

/-- Direct recursive formula for the sequence. -/
def c (n : Nat) : Nat :=
  if h : n ≤ 3 then n
  else
    4 * ((n - 1) / 3) + 1 + (n - 1) % 3 -
      (if (n - 1) % 3 < c ((n - 1) / 3) + c ((n - 1) / 3 + 1) + c ((n - 1) / 3 + 2)
        - 4 * ((n - 1) / 3) then 1 else 0)
termination_by n
decreasing_by all_goals omega

theorem c_small (n : Nat) (h : n ≤ 3) : c n = n := by
  rw [c]; simp [h]

theorem c_block (k t : Nat) (hk : 1 ≤ k) (ht : t < 3) :
    c (3 * k + 1 + t) = 4 * k + 1 + t -
      (if t < c k + c (k + 1) + c (k + 2) - 4 * k then 1 else 0) := by
  have e1 : (3 * k + 1 + t - 1) / 3 = k := by omega
  have e2 : (3 * k + 1 + t - 1) % 3 = t := by omega
  rw [c, dif_neg (by omega), e1, e2]

theorem c_near : ∀ k, ∀ i, 1 ≤ i → i ≤ 3 * k + 3 → Near c i
  | 0 => by
    intro i hi1 hi2
    have e := c_small i (by omega)
    unfold Near
    rw [e]
    have : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases this with hi | hi | hi <;> subst hi <;> omega
  | k + 1 => by
    have ih := c_near k
    intro i hi1 hi2
    by_cases hi : i ≤ 3 * k + 3
    · exact ih i hi1 hi
    · have hs := near_sum (a := c) (k := k + 1) (by omega) (ih (k + 1) (by omega) (by omega))
        (ih (k + 1 + 1) (by omega) (by omega)) (ih (k + 1 + 2) (by omega) (by omega))
      have e := c_block (k + 1) (i - (3 * (k + 1) + 1)) (by omega) (by omega)
      have e' : 3 * (k + 1) + 1 + (i - (3 * (k + 1) + 1)) = i := by omega
      rw [e'] at e
      unfold Near
      rw [e]
      refine ⟨?_, ?_, ?_⟩
      · split <;> omega
      · split <;> omega
      · intro hm
        rw [if_neg (by omega)]
        omega

theorem c_greedy : Greedy c := by
  have hN : ∀ n i, 1 ≤ i → i ≤ n → Near c i := fun n i h1 h2 => c_near n i h1 (by omega)
  have key : ∀ n, 1 ≤ n → c n < c (n + 1) ∧ ¬ Sum3 c n (c (n + 1)) ∧
      ∀ v, c n < v → v < c (n + 1) → Sum3 c n v := by
    intro n hn
    by_cases hsmall : n ≤ 2
    · have e1 := c_small n (by omega)
      have e2 := c_small (n + 1) (by omega)
      refine ⟨by omega, ?_, by intro v _ _; omega⟩
      rintro ⟨k, _, _, _⟩
      omega
    · -- n + 1 = 3k + 1 + t with k ≥ 1
      have hk : 1 ≤ n / 3 := by omega
      have hs := near_sum (a := c) hk (hN n _ hk (by omega)) (hN n _ (by omega) (by omega))
        (hN n _ (by omega) (by omega))
      have e := c_block (n / 3) (n % 3) hk (by omega)
      have e' : 3 * (n / 3) + 1 + n % 3 = n + 1 := by omega
      rw [e'] at e
      -- value of the term before
      have ep : c n = if n % 3 = 0 then 4 * (n / 3) - 1 else
          4 * (n / 3) + n % 3 -
          (if n % 3 - 1 < c (n / 3) + c (n / 3 + 1) + c (n / 3 + 2) - 4 * (n / 3)
            then 1 else 0) := by
        split
        · rename_i h0
          have := (hN n n hn (Nat.le_refl _)).2.2 h0
          omega
        · rename_i h0
          have f := c_block (n / 3) (n % 3 - 1) hk (by omega)
          have f' : 3 * (n / 3) + 1 + (n % 3 - 1) = n := by omega
          rw [f'] at f
          rw [f]
          split <;> omega
      have hsum : Sum3 c n (c (n / 3) + c (n / 3 + 1) + c (n / 3 + 2)) :=
        ⟨n / 3, hk, by omega, rfl⟩
      have hm : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
      refine ⟨?_, ?_, ?_⟩
      · rw [e, ep]
        rcases hm with hm | hm | hm <;> rw [hm] <;> simp <;> (repeat' split) <;> omega
      · intro hcon
        have hi := sum_index (k := n / 3) (hN n) hcon
          (by rw [e]; split <;> omega) (by rw [e]; split <;> omega)
        have h1 := hi.1
        have h2 := hi.2
        rw [e] at h1 h2
        split at h1 <;> omega
      · intro v hv1 hv2
        have : v = c (n / 3) + c (n / 3 + 1) + c (n / 3 + 2) := by
          rw [e] at hv2
          rw [ep] at hv1
          rcases hm with hm | hm | hm <;> rw [hm] at hv1 hv2 <;> simp at hv1 hv2 <;>
            (repeat' split at hv1) <;> (repeat' split at hv2) <;> omega
        rw [this]
        exact hsum
  refine ⟨c_small 1 (by omega), fun n hn => (key n hn).1, fun n hn => (key n hn).2.1,
    fun n v hn => (key n hn).2.2 v⟩

theorem greedy_unique {a a' : Nat → Nat} (h : Greedy a) (h' : Greedy a') :
    ∀ n, ∀ i, 1 ≤ i → i ≤ n → a i = a' i
  | 0 => by intro i _ _; omega
  | n + 1 => by
    have ih := greedy_unique h h' n
    intro i hi1 hi2
    by_cases hi : i ≤ n
    · exact ih i hi1 hi
    · have hin : i = n + 1 := by omega
      subst hin
      by_cases hn : n = 0
      · subst hn
        show a 1 = a' 1
        rw [h.one, h'.one]
      · have en := ih n (by omega) (Nat.le_refl _)
        have tr : ∀ v, Sum3 a n v ↔ Sum3 a' n v := by
          intro v
          constructor
          · rintro ⟨k, h1, h2, h3⟩
            refine ⟨k, h1, h2, ?_⟩
            rw [← ih k h1 (by omega), ← ih (k + 1) (by omega) (by omega),
              ← ih (k + 2) (by omega) (by omega)]
            exact h3
          · rintro ⟨k, h1, h2, h3⟩
            refine ⟨k, h1, h2, ?_⟩
            rw [ih k h1 (by omega), ih (k + 1) (by omega) (by omega),
              ih (k + 2) (by omega) (by omega)]
            exact h3
        have u := h.up n (by omega)
        have u' := h'.up n (by omega)
        by_cases c1 : a (n + 1) < a' (n + 1)
        · have := h'.least n _ (by omega) (by omega) c1
          exact absurd ((tr _).2 this) (h.free n (by omega))
        · by_cases c2 : a' (n + 1) < a (n + 1)
          · have := h.least n _ (by omega) (by omega) c2
            exact absurd ((tr _).1 this) (h'.free n (by omega))
          · omega

theorem exists_unique : ∃ a : Nat → Nat, Greedy a ∧
    ∀ a', Greedy a' → ∀ n, 1 ≤ n → a' n = a n :=
  ⟨c, c_greedy, fun _ h' n hn => greedy_unique h' c_greedy n n hn (Nat.le_refl _)⟩

end GreedySum

#eval (List.range 30).map fun n => GreedySum.c (n + 1)
#print axioms GreedySum.conjecture1
#print axioms GreedySum.conjecture2
#print axioms GreedySum.conjecture3
#print axioms GreedySum.exists_unique
