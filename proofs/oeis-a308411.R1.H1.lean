import OMAReductions.R_oeis_a308411_R1
import Mathlib

/-! Step H1 of oeis-a308411.R1: every `n` with `1 < n ≤ 225` is `2^i * 3^j + A008347(k)`.
The primes `prime(1), …, prime(57)` are identified through `Nat.nth_count` (prime counts by
`decide`), the alternating sums `s k` follow from `s (k + 1) = prime(k + 1) - s k`, and each `n`
has an explicit certificate `(i, j, k)`. -/

namespace OMA.A308411H1

open OMA.S_oeis_a308411

theorem s_zero : s 0 = 0 := by simp [s]

theorem s_succ (k : ℕ) : s (k + 1) = (pr (k + 1) : ℤ) - s k := by
  unfold s
  rw [Finset.sum_Icc_succ_top (by omega), Nat.sub_self, pow_zero, one_mul]
  have : ∑ m ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k + 1 - m) * (pr m : ℤ) =
      -∑ m ∈ Finset.Icc 1 k, (-1 : ℤ) ^ (k - m) * (pr m : ℤ) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := (Finset.mem_Icc.mp hm).2
    rw [show k + 1 - m = (k - m) + 1 by omega, pow_succ]
    ring
  rw [this]
  ring

theorem p1 : pr 1 = 2 := by
  unfold pr
  rw [show (1 - 1 : ℕ) = Nat.count Nat.Prime 2 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p2 : pr 2 = 3 := by
  unfold pr
  rw [show (2 - 1 : ℕ) = Nat.count Nat.Prime 3 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p3 : pr 3 = 5 := by
  unfold pr
  rw [show (3 - 1 : ℕ) = Nat.count Nat.Prime 5 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p4 : pr 4 = 7 := by
  unfold pr
  rw [show (4 - 1 : ℕ) = Nat.count Nat.Prime 7 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p5 : pr 5 = 11 := by
  unfold pr
  rw [show (5 - 1 : ℕ) = Nat.count Nat.Prime 11 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p6 : pr 6 = 13 := by
  unfold pr
  rw [show (6 - 1 : ℕ) = Nat.count Nat.Prime 13 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p7 : pr 7 = 17 := by
  unfold pr
  rw [show (7 - 1 : ℕ) = Nat.count Nat.Prime 17 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p8 : pr 8 = 19 := by
  unfold pr
  rw [show (8 - 1 : ℕ) = Nat.count Nat.Prime 19 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p9 : pr 9 = 23 := by
  unfold pr
  rw [show (9 - 1 : ℕ) = Nat.count Nat.Prime 23 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p10 : pr 10 = 29 := by
  unfold pr
  rw [show (10 - 1 : ℕ) = Nat.count Nat.Prime 29 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p11 : pr 11 = 31 := by
  unfold pr
  rw [show (11 - 1 : ℕ) = Nat.count Nat.Prime 31 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p12 : pr 12 = 37 := by
  unfold pr
  rw [show (12 - 1 : ℕ) = Nat.count Nat.Prime 37 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p13 : pr 13 = 41 := by
  unfold pr
  rw [show (13 - 1 : ℕ) = Nat.count Nat.Prime 41 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p14 : pr 14 = 43 := by
  unfold pr
  rw [show (14 - 1 : ℕ) = Nat.count Nat.Prime 43 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p15 : pr 15 = 47 := by
  unfold pr
  rw [show (15 - 1 : ℕ) = Nat.count Nat.Prime 47 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p16 : pr 16 = 53 := by
  unfold pr
  rw [show (16 - 1 : ℕ) = Nat.count Nat.Prime 53 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p17 : pr 17 = 59 := by
  unfold pr
  rw [show (17 - 1 : ℕ) = Nat.count Nat.Prime 59 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p18 : pr 18 = 61 := by
  unfold pr
  rw [show (18 - 1 : ℕ) = Nat.count Nat.Prime 61 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p19 : pr 19 = 67 := by
  unfold pr
  rw [show (19 - 1 : ℕ) = Nat.count Nat.Prime 67 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p20 : pr 20 = 71 := by
  unfold pr
  rw [show (20 - 1 : ℕ) = Nat.count Nat.Prime 71 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p21 : pr 21 = 73 := by
  unfold pr
  rw [show (21 - 1 : ℕ) = Nat.count Nat.Prime 73 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p22 : pr 22 = 79 := by
  unfold pr
  rw [show (22 - 1 : ℕ) = Nat.count Nat.Prime 79 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p23 : pr 23 = 83 := by
  unfold pr
  rw [show (23 - 1 : ℕ) = Nat.count Nat.Prime 83 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p24 : pr 24 = 89 := by
  unfold pr
  rw [show (24 - 1 : ℕ) = Nat.count Nat.Prime 89 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p25 : pr 25 = 97 := by
  unfold pr
  rw [show (25 - 1 : ℕ) = Nat.count Nat.Prime 97 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p26 : pr 26 = 101 := by
  unfold pr
  rw [show (26 - 1 : ℕ) = Nat.count Nat.Prime 101 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p27 : pr 27 = 103 := by
  unfold pr
  rw [show (27 - 1 : ℕ) = Nat.count Nat.Prime 103 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p28 : pr 28 = 107 := by
  unfold pr
  rw [show (28 - 1 : ℕ) = Nat.count Nat.Prime 107 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p29 : pr 29 = 109 := by
  unfold pr
  rw [show (29 - 1 : ℕ) = Nat.count Nat.Prime 109 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p30 : pr 30 = 113 := by
  unfold pr
  rw [show (30 - 1 : ℕ) = Nat.count Nat.Prime 113 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p31 : pr 31 = 127 := by
  unfold pr
  rw [show (31 - 1 : ℕ) = Nat.count Nat.Prime 127 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p32 : pr 32 = 131 := by
  unfold pr
  rw [show (32 - 1 : ℕ) = Nat.count Nat.Prime 131 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p33 : pr 33 = 137 := by
  unfold pr
  rw [show (33 - 1 : ℕ) = Nat.count Nat.Prime 137 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p34 : pr 34 = 139 := by
  unfold pr
  rw [show (34 - 1 : ℕ) = Nat.count Nat.Prime 139 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p35 : pr 35 = 149 := by
  unfold pr
  rw [show (35 - 1 : ℕ) = Nat.count Nat.Prime 149 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p36 : pr 36 = 151 := by
  unfold pr
  rw [show (36 - 1 : ℕ) = Nat.count Nat.Prime 151 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p37 : pr 37 = 157 := by
  unfold pr
  rw [show (37 - 1 : ℕ) = Nat.count Nat.Prime 157 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p38 : pr 38 = 163 := by
  unfold pr
  rw [show (38 - 1 : ℕ) = Nat.count Nat.Prime 163 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p39 : pr 39 = 167 := by
  unfold pr
  rw [show (39 - 1 : ℕ) = Nat.count Nat.Prime 167 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p40 : pr 40 = 173 := by
  unfold pr
  rw [show (40 - 1 : ℕ) = Nat.count Nat.Prime 173 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p41 : pr 41 = 179 := by
  unfold pr
  rw [show (41 - 1 : ℕ) = Nat.count Nat.Prime 179 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p42 : pr 42 = 181 := by
  unfold pr
  rw [show (42 - 1 : ℕ) = Nat.count Nat.Prime 181 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p43 : pr 43 = 191 := by
  unfold pr
  rw [show (43 - 1 : ℕ) = Nat.count Nat.Prime 191 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p44 : pr 44 = 193 := by
  unfold pr
  rw [show (44 - 1 : ℕ) = Nat.count Nat.Prime 193 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p45 : pr 45 = 197 := by
  unfold pr
  rw [show (45 - 1 : ℕ) = Nat.count Nat.Prime 197 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p46 : pr 46 = 199 := by
  unfold pr
  rw [show (46 - 1 : ℕ) = Nat.count Nat.Prime 199 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p47 : pr 47 = 211 := by
  unfold pr
  rw [show (47 - 1 : ℕ) = Nat.count Nat.Prime 211 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p48 : pr 48 = 223 := by
  unfold pr
  rw [show (48 - 1 : ℕ) = Nat.count Nat.Prime 223 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p49 : pr 49 = 227 := by
  unfold pr
  rw [show (49 - 1 : ℕ) = Nat.count Nat.Prime 227 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p50 : pr 50 = 229 := by
  unfold pr
  rw [show (50 - 1 : ℕ) = Nat.count Nat.Prime 229 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p51 : pr 51 = 233 := by
  unfold pr
  rw [show (51 - 1 : ℕ) = Nat.count Nat.Prime 233 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p52 : pr 52 = 239 := by
  unfold pr
  rw [show (52 - 1 : ℕ) = Nat.count Nat.Prime 239 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p53 : pr 53 = 241 := by
  unfold pr
  rw [show (53 - 1 : ℕ) = Nat.count Nat.Prime 241 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p54 : pr 54 = 251 := by
  unfold pr
  rw [show (54 - 1 : ℕ) = Nat.count Nat.Prime 251 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p55 : pr 55 = 257 := by
  unfold pr
  rw [show (55 - 1 : ℕ) = Nat.count Nat.Prime 257 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p56 : pr 56 = 263 := by
  unfold pr
  rw [show (56 - 1 : ℕ) = Nat.count Nat.Prime 263 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem p57 : pr 57 = 269 := by
  unfold pr
  rw [show (57 - 1 : ℕ) = Nat.count Nat.Prime 269 by decide +kernel]
  exact Nat.nth_count (p := Nat.Prime) (by norm_num)

theorem s1 : s 1 = 2 := by
  rw [s_succ, s_zero, p1]; norm_num

theorem s2 : s 2 = 1 := by
  rw [s_succ, s1, p2]; norm_num

theorem s3 : s 3 = 4 := by
  rw [s_succ, s2, p3]; norm_num

theorem s4 : s 4 = 3 := by
  rw [s_succ, s3, p4]; norm_num

theorem s5 : s 5 = 8 := by
  rw [s_succ, s4, p5]; norm_num

theorem s6 : s 6 = 5 := by
  rw [s_succ, s5, p6]; norm_num

theorem s7 : s 7 = 12 := by
  rw [s_succ, s6, p7]; norm_num

theorem s8 : s 8 = 7 := by
  rw [s_succ, s7, p8]; norm_num

theorem s9 : s 9 = 16 := by
  rw [s_succ, s8, p9]; norm_num

theorem s10 : s 10 = 13 := by
  rw [s_succ, s9, p10]; norm_num

theorem s11 : s 11 = 18 := by
  rw [s_succ, s10, p11]; norm_num

theorem s12 : s 12 = 19 := by
  rw [s_succ, s11, p12]; norm_num

theorem s13 : s 13 = 22 := by
  rw [s_succ, s12, p13]; norm_num

theorem s14 : s 14 = 21 := by
  rw [s_succ, s13, p14]; norm_num

theorem s15 : s 15 = 26 := by
  rw [s_succ, s14, p15]; norm_num

theorem s16 : s 16 = 27 := by
  rw [s_succ, s15, p16]; norm_num

theorem s17 : s 17 = 32 := by
  rw [s_succ, s16, p17]; norm_num

theorem s18 : s 18 = 29 := by
  rw [s_succ, s17, p18]; norm_num

theorem s19 : s 19 = 38 := by
  rw [s_succ, s18, p19]; norm_num

theorem s20 : s 20 = 33 := by
  rw [s_succ, s19, p20]; norm_num

theorem s21 : s 21 = 40 := by
  rw [s_succ, s20, p21]; norm_num

theorem s22 : s 22 = 39 := by
  rw [s_succ, s21, p22]; norm_num

theorem s23 : s 23 = 44 := by
  rw [s_succ, s22, p23]; norm_num

theorem s24 : s 24 = 45 := by
  rw [s_succ, s23, p24]; norm_num

theorem s25 : s 25 = 52 := by
  rw [s_succ, s24, p25]; norm_num

theorem s26 : s 26 = 49 := by
  rw [s_succ, s25, p26]; norm_num

theorem s27 : s 27 = 54 := by
  rw [s_succ, s26, p27]; norm_num

theorem s28 : s 28 = 53 := by
  rw [s_succ, s27, p28]; norm_num

theorem s29 : s 29 = 56 := by
  rw [s_succ, s28, p29]; norm_num

theorem s30 : s 30 = 57 := by
  rw [s_succ, s29, p30]; norm_num

theorem s31 : s 31 = 70 := by
  rw [s_succ, s30, p31]; norm_num

theorem s32 : s 32 = 61 := by
  rw [s_succ, s31, p32]; norm_num

theorem s33 : s 33 = 76 := by
  rw [s_succ, s32, p33]; norm_num

theorem s34 : s 34 = 63 := by
  rw [s_succ, s33, p34]; norm_num

theorem s35 : s 35 = 86 := by
  rw [s_succ, s34, p35]; norm_num

theorem s36 : s 36 = 65 := by
  rw [s_succ, s35, p36]; norm_num

theorem s37 : s 37 = 92 := by
  rw [s_succ, s36, p37]; norm_num

theorem s38 : s 38 = 71 := by
  rw [s_succ, s37, p38]; norm_num

theorem s39 : s 39 = 96 := by
  rw [s_succ, s38, p39]; norm_num

theorem s40 : s 40 = 77 := by
  rw [s_succ, s39, p40]; norm_num

theorem s41 : s 41 = 102 := by
  rw [s_succ, s40, p41]; norm_num

theorem s42 : s 42 = 79 := by
  rw [s_succ, s41, p42]; norm_num

theorem s43 : s 43 = 112 := by
  rw [s_succ, s42, p43]; norm_num

theorem s44 : s 44 = 81 := by
  rw [s_succ, s43, p44]; norm_num

theorem s45 : s 45 = 116 := by
  rw [s_succ, s44, p45]; norm_num

theorem s46 : s 46 = 83 := by
  rw [s_succ, s45, p46]; norm_num

theorem s47 : s 47 = 128 := by
  rw [s_succ, s46, p47]; norm_num

theorem s48 : s 48 = 95 := by
  rw [s_succ, s47, p48]; norm_num

theorem s49 : s 49 = 132 := by
  rw [s_succ, s48, p49]; norm_num

theorem s50 : s 50 = 97 := by
  rw [s_succ, s49, p50]; norm_num

theorem s51 : s 51 = 136 := by
  rw [s_succ, s50, p51]; norm_num

theorem s52 : s 52 = 103 := by
  rw [s_succ, s51, p52]; norm_num

theorem s53 : s 53 = 138 := by
  rw [s_succ, s52, p53]; norm_num

theorem s54 : s 54 = 113 := by
  rw [s_succ, s53, p54]; norm_num

theorem s55 : s 55 = 144 := by
  rw [s_succ, s54, p55]; norm_num

theorem s56 : s 56 = 119 := by
  rw [s_succ, s55, p56]; norm_num

theorem s57 : s 57 = 150 := by
  rw [s_succ, s56, p57]; norm_num

theorem step : OMA.R_oeis_a308411_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact ⟨0, 0, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨0, 0, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨1, 0, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨0, 1, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨2, 0, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨1, 1, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨1, 1, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨3, 0, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨3, 0, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨0, 2, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨3, 0, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨2, 1, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨2, 1, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨2, 1, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨2, 1, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨4, 0, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨4, 0, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨1, 2, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨1, 2, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨1, 2, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨1, 2, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨1, 2, 6, by norm_num, by rw [s6]; norm_num⟩
  · exact ⟨4, 0, 5, by norm_num, by rw [s5]; norm_num⟩
  · exact ⟨3, 1, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨3, 1, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨3, 1, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨0, 3, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨0, 3, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨0, 3, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨0, 3, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨3, 1, 5, by norm_num, by rw [s5]; norm_num⟩
  · exact ⟨5, 0, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨5, 0, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨5, 0, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨5, 0, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨2, 2, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨2, 2, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨2, 2, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨2, 2, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨2, 2, 6, by norm_num, by rw [s6]; norm_num⟩
  · exact ⟨3, 1, 11, by norm_num, by rw [s11]; norm_num⟩
  · exact ⟨2, 2, 8, by norm_num, by rw [s8]; norm_num⟩
  · exact ⟨2, 2, 5, by norm_num, by rw [s5]; norm_num⟩
  · exact ⟨5, 0, 10, by norm_num, by rw [s10]; norm_num⟩
  · exact ⟨0, 3, 12, by norm_num, by rw [s12]; norm_num⟩
  · exact ⟨1, 2, 18, by norm_num, by rw [s18]; norm_num⟩
  · exact ⟨2, 2, 7, by norm_num, by rw [s7]; norm_num⟩
  · exact ⟨4, 1, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨4, 1, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨4, 1, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨4, 1, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨4, 1, 6, by norm_num, by rw [s6]; norm_num⟩
  · exact ⟨2, 2, 11, by norm_num, by rw [s11]; norm_num⟩
  · exact ⟨1, 3, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨1, 3, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨1, 3, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨1, 3, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨1, 3, 6, by norm_num, by rw [s6]; norm_num⟩
  · exact ⟨4, 1, 7, by norm_num, by rw [s7]; norm_num⟩
  · exact ⟨1, 3, 8, by norm_num, by rw [s8]; norm_num⟩
  · exact ⟨1, 3, 5, by norm_num, by rw [s5]; norm_num⟩
  · exact ⟨2, 2, 16, by norm_num, by rw [s16]; norm_num⟩
  · exact ⟨4, 1, 9, by norm_num, by rw [s9]; norm_num⟩
  · exact ⟨6, 0, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨6, 0, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨6, 0, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨6, 0, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨6, 0, 6, by norm_num, by rw [s6]; norm_num⟩
  · exact ⟨1, 3, 9, by norm_num, by rw [s9]; norm_num⟩
  · exact ⟨6, 0, 8, by norm_num, by rw [s8]; norm_num⟩
  · exact ⟨6, 0, 5, by norm_num, by rw [s5]; norm_num⟩
  · exact ⟨3, 2, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨3, 2, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨3, 2, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨3, 2, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨3, 2, 6, by norm_num, by rw [s6]; norm_num⟩
  · exact ⟨3, 1, 27, by norm_num, by rw [s27]; norm_num⟩
  · exact ⟨3, 2, 8, by norm_num, by rw [s8]; norm_num⟩
  · exact ⟨3, 2, 5, by norm_num, by rw [s5]; norm_num⟩
  · exact ⟨1, 3, 16, by norm_num, by rw [s16]; norm_num⟩
  · exact ⟨0, 4, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨0, 4, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨0, 4, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨0, 4, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨0, 4, 6, by norm_num, by rw [s6]; norm_num⟩
  · exact ⟨1, 3, 20, by norm_num, by rw [s20]; norm_num⟩
  · exact ⟨0, 4, 8, by norm_num, by rw [s8]; norm_num⟩
  · exact ⟨0, 4, 5, by norm_num, by rw [s5]; norm_num⟩
  · exact ⟨3, 2, 11, by norm_num, by rw [s11]; norm_num⟩
  · exact ⟨3, 2, 12, by norm_num, by rw [s12]; norm_num⟩
  · exact ⟨1, 3, 19, by norm_num, by rw [s19]; norm_num⟩
  · exact ⟨0, 4, 7, by norm_num, by rw [s7]; norm_num⟩
  · exact ⟨0, 4, 10, by norm_num, by rw [s10]; norm_num⟩
  · exact ⟨5, 0, 34, by norm_num, by rw [s34]; norm_num⟩
  · exact ⟨6, 0, 17, by norm_num, by rw [s17]; norm_num⟩
  · exact ⟨5, 1, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨5, 1, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨5, 1, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨5, 1, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨5, 1, 6, by norm_num, by rw [s6]; norm_num⟩
  · exact ⟨0, 4, 14, by norm_num, by rw [s14]; norm_num⟩
  · exact ⟨5, 1, 8, by norm_num, by rw [s8]; norm_num⟩
  · exact ⟨5, 1, 5, by norm_num, by rw [s5]; norm_num⟩
  · exact ⟨3, 2, 20, by norm_num, by rw [s20]; norm_num⟩
  · exact ⟨1, 3, 25, by norm_num, by rw [s25]; norm_num⟩
  · exact ⟨0, 4, 15, by norm_num, by rw [s15]; norm_num⟩
  · exact ⟨5, 1, 7, by norm_num, by rw [s7]; norm_num⟩
  · exact ⟨2, 3, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨2, 3, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨2, 3, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨2, 3, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨2, 3, 6, by norm_num, by rw [s6]; norm_num⟩
  · exact ⟨5, 1, 11, by norm_num, by rw [s11]; norm_num⟩
  · exact ⟨2, 3, 8, by norm_num, by rw [s8]; norm_num⟩
  · exact ⟨2, 3, 5, by norm_num, by rw [s5]; norm_num⟩
  · exact ⟨5, 1, 14, by norm_num, by rw [s14]; norm_num⟩
  · exact ⟨5, 1, 13, by norm_num, by rw [s13]; norm_num⟩
  · exact ⟨0, 4, 19, by norm_num, by rw [s19]; norm_num⟩
  · exact ⟨2, 3, 7, by norm_num, by rw [s7]; norm_num⟩
  · exact ⟨2, 3, 10, by norm_num, by rw [s10]; norm_num⟩
  · exact ⟨5, 1, 15, by norm_num, by rw [s15]; norm_num⟩
  · exact ⟨5, 1, 16, by norm_num, by rw [s16]; norm_num⟩
  · exact ⟨2, 3, 9, by norm_num, by rw [s9]; norm_num⟩
  · exact ⟨5, 1, 18, by norm_num, by rw [s18]; norm_num⟩
  · exact ⟨2, 3, 11, by norm_num, by rw [s11]; norm_num⟩
  · exact ⟨2, 3, 12, by norm_num, by rw [s12]; norm_num⟩
  · exact ⟨5, 1, 17, by norm_num, by rw [s17]; norm_num⟩
  · exact ⟨7, 0, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨7, 0, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨7, 0, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨7, 0, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨7, 0, 6, by norm_num, by rw [s6]; norm_num⟩
  · exact ⟨2, 3, 15, by norm_num, by rw [s15]; norm_num⟩
  · exact ⟨7, 0, 8, by norm_num, by rw [s8]; norm_num⟩
  · exact ⟨7, 0, 5, by norm_num, by rw [s5]; norm_num⟩
  · exact ⟨2, 3, 18, by norm_num, by rw [s18]; norm_num⟩
  · exact ⟨0, 4, 30, by norm_num, by rw [s30]; norm_num⟩
  · exact ⟨0, 3, 43, by norm_num, by rw [s43]; norm_num⟩
  · exact ⟨7, 0, 7, by norm_num, by rw [s7]; norm_num⟩
  · exact ⟨7, 0, 10, by norm_num, by rw [s10]; norm_num⟩
  · exact ⟨3, 2, 31, by norm_num, by rw [s31]; norm_num⟩
  · exact ⟨3, 2, 38, by norm_num, by rw [s38]; norm_num⟩
  · exact ⟨7, 0, 9, by norm_num, by rw [s9]; norm_num⟩
  · exact ⟨4, 2, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨4, 2, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨4, 2, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨4, 2, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨4, 2, 6, by norm_num, by rw [s6]; norm_num⟩
  · exact ⟨7, 0, 13, by norm_num, by rw [s13]; norm_num⟩
  · exact ⟨4, 2, 8, by norm_num, by rw [s8]; norm_num⟩
  · exact ⟨4, 2, 5, by norm_num, by rw [s5]; norm_num⟩
  · exact ⟨2, 3, 24, by norm_num, by rw [s24]; norm_num⟩
  · exact ⟨7, 0, 15, by norm_num, by rw [s15]; norm_num⟩
  · exact ⟨7, 0, 16, by norm_num, by rw [s16]; norm_num⟩
  · exact ⟨4, 2, 7, by norm_num, by rw [s7]; norm_num⟩
  · exact ⟨4, 2, 10, by norm_num, by rw [s10]; norm_num⟩
  · exact ⟨3, 2, 35, by norm_num, by rw [s35]; norm_num⟩
  · exact ⟨5, 1, 34, by norm_num, by rw [s34]; norm_num⟩
  · exact ⟨4, 2, 9, by norm_num, by rw [s9]; norm_num⟩
  · exact ⟨7, 0, 20, by norm_num, by rw [s20]; norm_num⟩
  · exact ⟨4, 2, 11, by norm_num, by rw [s11]; norm_num⟩
  · exact ⟨1, 4, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨1, 4, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨1, 4, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨1, 4, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨1, 4, 6, by norm_num, by rw [s6]; norm_num⟩
  · exact ⟨7, 0, 21, by norm_num, by rw [s21]; norm_num⟩
  · exact ⟨1, 4, 8, by norm_num, by rw [s8]; norm_num⟩
  · exact ⟨1, 4, 5, by norm_num, by rw [s5]; norm_num⟩
  · exact ⟨4, 2, 16, by norm_num, by rw [s16]; norm_num⟩
  · exact ⟨7, 0, 23, by norm_num, by rw [s23]; norm_num⟩
  · exact ⟨4, 2, 18, by norm_num, by rw [s18]; norm_num⟩
  · exact ⟨1, 4, 7, by norm_num, by rw [s7]; norm_num⟩
  · exact ⟨1, 4, 10, by norm_num, by rw [s10]; norm_num⟩
  · exact ⟨4, 2, 17, by norm_num, by rw [s17]; norm_num⟩
  · exact ⟨4, 2, 20, by norm_num, by rw [s20]; norm_num⟩
  · exact ⟨1, 4, 9, by norm_num, by rw [s9]; norm_num⟩
  · exact ⟨2, 3, 38, by norm_num, by rw [s38]; norm_num⟩
  · exact ⟨1, 4, 11, by norm_num, by rw [s11]; norm_num⟩
  · exact ⟨1, 4, 12, by norm_num, by rw [s12]; norm_num⟩
  · exact ⟨4, 2, 19, by norm_num, by rw [s19]; norm_num⟩
  · exact ⟨1, 4, 14, by norm_num, by rw [s14]; norm_num⟩
  · exact ⟨1, 4, 13, by norm_num, by rw [s13]; norm_num⟩
  · exact ⟨7, 0, 30, by norm_num, by rw [s30]; norm_num⟩
  · exact ⟨1, 3, 49, by norm_num, by rw [s49]; norm_num⟩
  · exact ⟨2, 3, 42, by norm_num, by rw [s42]; norm_num⟩
  · exact ⟨1, 4, 15, by norm_num, by rw [s15]; norm_num⟩
  · exact ⟨1, 4, 16, by norm_num, by rw [s16]; norm_num⟩
  · exact ⟨1, 3, 51, by norm_num, by rw [s51]; norm_num⟩
  · exact ⟨1, 4, 18, by norm_num, by rw [s18]; norm_num⟩
  · exact ⟨5, 1, 39, by norm_num, by rw [s39]; norm_num⟩
  · exact ⟨6, 1, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨6, 1, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨6, 1, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨6, 1, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨6, 1, 6, by norm_num, by rw [s6]; norm_num⟩
  · exact ⟨4, 2, 27, by norm_num, by rw [s27]; norm_num⟩
  · exact ⟨6, 1, 8, by norm_num, by rw [s8]; norm_num⟩
  · exact ⟨6, 1, 5, by norm_num, by rw [s5]; norm_num⟩
  · exact ⟨1, 4, 22, by norm_num, by rw [s22]; norm_num⟩
  · exact ⟨1, 4, 21, by norm_num, by rw [s21]; norm_num⟩
  · exact ⟨2, 3, 48, by norm_num, by rw [s48]; norm_num⟩
  · exact ⟨6, 1, 7, by norm_num, by rw [s7]; norm_num⟩
  · exact ⟨6, 1, 10, by norm_num, by rw [s10]; norm_num⟩
  · exact ⟨1, 4, 23, by norm_num, by rw [s23]; norm_num⟩
  · exact ⟨1, 4, 24, by norm_num, by rw [s24]; norm_num⟩
  · exact ⟨6, 1, 9, by norm_num, by rw [s9]; norm_num⟩
  · exact ⟨4, 2, 36, by norm_num, by rw [s36]; norm_num⟩
  · exact ⟨6, 1, 11, by norm_num, by rw [s11]; norm_num⟩
  · exact ⟨6, 1, 12, by norm_num, by rw [s12]; norm_num⟩
  · exact ⟨5, 1, 45, by norm_num, by rw [s45]; norm_num⟩
  · exact ⟨6, 1, 14, by norm_num, by rw [s14]; norm_num⟩
  · exact ⟨6, 1, 13, by norm_num, by rw [s13]; norm_num⟩
  · exact ⟨1, 4, 28, by norm_num, by rw [s28]; norm_num⟩
  · exact ⟨1, 4, 27, by norm_num, by rw [s27]; norm_num⟩
  · exact ⟨3, 3, 2, by norm_num, by rw [s2]; norm_num⟩
  · exact ⟨3, 3, 1, by norm_num, by rw [s1]; norm_num⟩
  · exact ⟨3, 3, 4, by norm_num, by rw [s4]; norm_num⟩
  · exact ⟨3, 3, 3, by norm_num, by rw [s3]; norm_num⟩
  · exact ⟨3, 3, 6, by norm_num, by rw [s6]; norm_num⟩
  · exact ⟨3, 2, 57, by norm_num, by rw [s57]; norm_num⟩
  · exact ⟨3, 3, 8, by norm_num, by rw [s8]; norm_num⟩
  · exact ⟨3, 3, 5, by norm_num, by rw [s5]; norm_num⟩
  · exact ⟨6, 1, 20, by norm_num, by rw [s20]; norm_num⟩

end OMA.A308411H1

theorem OMA.solution : OMA.R_oeis_a308411_R1.H1 := OMA.A308411H1.step
