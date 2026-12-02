import OMAReductions.R_oeis_a301601_R1
import Mathlib

/-! Step H1 of oeis-a301601.R1: `35^6` is not a sum of eleven positive sixth powers.

Every entry lies in `[1, 34]`. Sorted in nonincreasing order, the eleven entries form a list that
the pruned depth-first search `chk` must accept (`chk_sound`). Splitting on the largest entry `x0`,
the cases `x0 ≤ 23` are excluded by size (`11 * 23^6 < 35^6`) and each case `24 ≤ x0 ≤ 34` is a
finite kernel computation (`decide +kernel`). Technique: Boolean checker with a soundness theorem,
as in the merged proof of oeis-a124868.R1.H1. -/

namespace OMA.A301601H1

open OMA.S_oeis_a301601

/-- One level of the search: try the largest remaining entry `y ≤ x` in decreasing order, stopping
as soon as `(r + 1) * y ^ 6 < rem` (then no smaller entry can work). `f rem' y` searches the
remaining `r` entries, all `≤ y`. -/
def loop (f : ℕ → ℕ → Bool) (rem r : ℕ) : ℕ → Bool
  | 0 => false
  | x + 1 =>
      if (r + 1) * (x + 1) ^ 6 < rem then false
      else (decide ((x + 1) ^ 6 + r ≤ rem) && f (rem - (x + 1) ^ 6) (x + 1)) || loop f rem r x

/-- `chk rem r m` : is `rem` the sum of the sixth powers of a nonincreasing list of length `r`
with entries in `[1, m]`? -/
def chk : ℕ → ℕ → ℕ → Bool
  | rem, 0, _ => rem == 0
  | rem, r + 1, m => loop (fun rem' m' => chk rem' r m') rem r m

theorem loop_sound (f : ℕ → ℕ → Bool) (rem r y : ℕ) (hy : 1 ≤ y) (hhi : rem ≤ (r + 1) * y ^ 6)
    (hlo : y ^ 6 + r ≤ rem) (hf : f (rem - y ^ 6) y = true) :
    ∀ x, y ≤ x → loop f rem r x = true := by
  intro x
  induction x with
  | zero => intro h; omega
  | succ x ih =>
    intro hyx
    have hb : ¬ (r + 1) * (x + 1) ^ 6 < rem := by
      have : y ^ 6 ≤ (x + 1) ^ 6 := Nat.pow_le_pow_left hyx 6
      have : (r + 1) * y ^ 6 ≤ (r + 1) * (x + 1) ^ 6 := Nat.mul_le_mul_left _ this
      omega
    rw [loop, if_neg hb]
    rcases Nat.eq_or_lt_of_le hyx with h | h
    · subst h
      simp [hlo, hf]
    · simp [ih (by omega)]

theorem length_le_sum (l : List ℕ) (h : ∀ x ∈ l, 1 ≤ x) : l.length ≤ (l.map (· ^ 6)).sum := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hx : 1 ≤ x ^ 6 := Nat.one_le_pow _ _ (h x (by simp))
    have := ih (fun y hy => h y (by simp [hy]))
    omega

theorem sum_le_length (l : List ℕ) (m : ℕ) (h : ∀ x ∈ l, x ≤ m) :
    (l.map (· ^ 6)).sum ≤ l.length * m ^ 6 := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hx : x ^ 6 ≤ m ^ 6 := Nat.pow_le_pow_left (h x (by simp)) 6
    have := ih (fun y hy => h y (by simp [hy]))
    nlinarith

theorem chk_sound : ∀ (l : List ℕ) (rem m : ℕ), l.Pairwise (fun a b => b ≤ a) →
    (∀ x ∈ l, 1 ≤ x ∧ x ≤ m) → (l.map (· ^ 6)).sum = rem → chk rem l.length m = true := by
  intro l
  induction l with
  | nil =>
    intro rem m _ _ hs
    simp only [List.map_nil, List.sum_nil] at hs
    subst hs
    rfl
  | cons x t ih =>
    intro rem m hp hb hs
    rw [List.pairwise_cons] at hp
    have hx1 : 1 ≤ x := (hb x (by simp)).1
    have hxm : x ≤ m := (hb x (by simp)).2
    have hlo := length_le_sum t (fun y hy => (hb y (by simp [hy])).1)
    have hhi := sum_le_length t x (fun y hy => hp.1 y hy)
    simp only [List.map_cons, List.sum_cons] at hs
    simp only [List.length_cons, chk]
    refine loop_sound _ rem t.length x hx1 ?_ (by omega) ?_ m hxm
    · have : (t.length + 1) * x ^ 6 = x ^ 6 + t.length * x ^ 6 := by ring
      omega
    · exact ih (rem - x ^ 6) x hp.2 (fun y hy => ⟨(hb y (by simp [hy])).1, hp.1 y hy⟩) (by omega)

set_option maxHeartbeats 0 in
theorem b24 : chk (35 ^ 6 - 24 ^ 6) 10 24 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem b25 : chk (35 ^ 6 - 25 ^ 6) 10 25 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem b26 : chk (35 ^ 6 - 26 ^ 6) 10 26 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem b27 : chk (35 ^ 6 - 27 ^ 6) 10 27 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem b28 : chk (35 ^ 6 - 28 ^ 6) 10 28 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem b29 : chk (35 ^ 6 - 29 ^ 6) 10 29 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem b30 : chk (35 ^ 6 - 30 ^ 6) 10 30 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem b31 : chk (35 ^ 6 - 31 ^ 6) 10 31 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem b32 : chk (35 ^ 6 - 32 ^ 6) 10 32 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem b33 : chk (35 ^ 6 - 33 ^ 6) 10 33 = false := by decide +kernel

set_option maxHeartbeats 0 in
theorem b34 : chk (35 ^ 6 - 34 ^ 6) 10 34 = false := by decide +kernel

theorem step : OMA.R_oeis_a301601_R1.H1 := by
  rintro ⟨x, hpos, hsum⟩
  let le : ℕ → ℕ → Bool := fun a b => decide (b ≤ a)
  let l := (List.ofFn x).mergeSort le
  have hperm : l.Perm (List.ofFn x) := List.mergeSort_perm _ _
  have hsorted : l.Pairwise (fun a b => b ≤ a) := by
    have := List.pairwise_mergeSort (le := le)
      (fun a b c hab hbc => by simp only [le, decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [le, Bool.or_eq_true, decide_eq_true_eq]; omega) (List.ofFn x)
    exact this.imp (fun {a b} h => by simpa [le] using h)
  have hlen : l.length = 11 := by rw [hperm.length_eq, List.length_ofFn]
  have hsl : (l.map (· ^ 6)).sum = 35 ^ 6 := by
    rw [(hperm.map _).sum_eq, List.map_ofFn, List.sum_ofFn]
    exact hsum
  have hlt : ∀ i, x i < 35 := by
    intro i
    have h1 : x i ^ 6 + 10 ≤ ∑ j, x j ^ 6 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have : 10 ≤ ∑ j ∈ Finset.univ.erase i, x j ^ 6 := by
        calc 10 = ∑ _j ∈ Finset.univ.erase i, 1 := by simp [Finset.card_erase_of_mem]
          _ ≤ ∑ j ∈ Finset.univ.erase i, x j ^ 6 :=
            Finset.sum_le_sum fun j _ => Nat.one_le_pow _ _ (hpos j)
      omega
    rw [hsum] at h1
    by_contra hc
    have : 35 ^ 6 ≤ x i ^ 6 := Nat.pow_le_pow_left (by omega) 6
    omega
  have hb : ∀ y ∈ l, 1 ≤ y ∧ y ≤ 34 := by
    intro y hy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp (hperm.subset hy)
    exact ⟨hpos i, by have := hlt i; omega⟩
  obtain ⟨x0, t, hl⟩ : ∃ x0 t, l = x0 :: t := by
    cases h : l with
    | nil => rw [h] at hlen; simp at hlen
    | cons a t => exact ⟨a, t, rfl⟩
  rw [hl] at hsorted hb hsl hlen
  rw [List.pairwise_cons] at hsorted
  simp only [List.map_cons, List.sum_cons] at hsl
  simp only [List.length_cons] at hlen
  have ht : chk (35 ^ 6 - x0 ^ 6) t.length x0 = true :=
    chk_sound t _ x0 hsorted.2 (fun y hy => ⟨(hb y (by simp [hy])).1, hsorted.1 y hy⟩) (by omega)
  have hx0 := hb x0 (by simp)
  have hhi := sum_le_length t x0 (fun y hy => hsorted.1 y hy)
  rw [show t.length = 10 by omega] at ht hhi
  obtain ⟨h1, h34⟩ := hx0
  interval_cases x0 <;> first
    | (rw [b24] at ht; exact Bool.false_ne_true ht)
    | (rw [b25] at ht; exact Bool.false_ne_true ht)
    | (rw [b26] at ht; exact Bool.false_ne_true ht)
    | (rw [b27] at ht; exact Bool.false_ne_true ht)
    | (rw [b28] at ht; exact Bool.false_ne_true ht)
    | (rw [b29] at ht; exact Bool.false_ne_true ht)
    | (rw [b30] at ht; exact Bool.false_ne_true ht)
    | (rw [b31] at ht; exact Bool.false_ne_true ht)
    | (rw [b32] at ht; exact Bool.false_ne_true ht)
    | (rw [b33] at ht; exact Bool.false_ne_true ht)
    | (rw [b34] at ht; exact Bool.false_ne_true ht)
    | omega

end OMA.A301601H1

theorem OMA.solution : OMA.R_oeis_a301601_R1.H1 := OMA.A301601H1.step
