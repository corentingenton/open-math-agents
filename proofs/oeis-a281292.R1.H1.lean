import OMAReductions.R_oeis_a281292_R1
import Mathlib

/-! Step H1 of oeis-a281292.R1: every `n` with `1 ≤ n ≤ 500` is `|x| + |y|` with `x ^ 2 + y ^ 2`
squarefree and a sum of two squares in exactly one way. For each `n` an explicit pair `(a, b)`,
`a ≤ b`, `a + b = n`, is checked by Boolean tests (trial division by squares; enumeration of the
possible smaller roots with `Nat.sqrt`), proved sound below, in `decide +kernel` blocks.
The trial-division pattern is adapted from the merged proof of oeis-a124868.R1.H1 (Marcus Buffett). -/

namespace OMA.A281292H1

open OMA.S_oeis_a281292

/-- Trial division of `s` by `q * q, (q + 1) * (q + 1), …` while `q * q ≤ s`. -/
def sqfLoop (s : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, q => if s < q * q then true else if s % (q * q) = 0 then false else sqfLoop s f (q + 1)

theorem sqfLoop_sound (s : ℕ) : ∀ f q, sqfLoop s f q = true → ∀ e, q ≤ e → e * e ≤ s → ¬ e * e ∣ s := by
  intro f
  induction f with
  | zero => intro q h; simp [sqfLoop] at h
  | succ f ih =>
    intro q h e hqe hes hdiv
    simp only [sqfLoop] at h
    split_ifs at h with h1 h2
    · have : q * q ≤ e * e := Nat.mul_le_mul hqe hqe
      omega
    · rcases Nat.eq_or_lt_of_le hqe with h3 | h3
      · subst h3; exact h2 (Nat.mod_eq_zero_of_dvd hdiv)
      · exact ih (q + 1) h e (by omega) hes hdiv

theorem sqf_of (s : ℕ) (hs : 0 < s) (h : sqfLoop s 1000 2 = true) : Squarefree s := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hdiv
  have hle : p * p ≤ s := Nat.le_of_dvd hs hdiv
  exact sqfLoop_sound s 1000 2 h p hp.two_le hle hdiv

/-- `m` is a perfect square. -/
def isSq (m : ℕ) : Bool := Nat.sqrt m * Nat.sqrt m == m

/-- The only `a` with `2 a² ≤ s` and `s - a²` a square is `a0`. -/
def uniqChk (s a0 : ℕ) : Bool :=
  (List.range (Nat.sqrt s + 1)).all (fun a => a == a0 || !(decide (2 * (a * a) ≤ s) && isSq (s - a * a)))

/-- The certificate `(a, b)` for `n`. -/
def okc (n : ℕ) (c : ℕ × ℕ) : Bool :=
  c.1 + c.2 == n && decide (c.1 ≤ c.2) && decide (0 < c.1 ^ 2 + c.2 ^ 2) &&
    sqfLoop (c.1 ^ 2 + c.2 ^ 2) 1000 2 && uniqChk (c.1 ^ 2 + c.2 ^ 2) c.1

theorem uniq_sound (a b : ℕ) (hab : a ≤ b) (h : uniqChk (a ^ 2 + b ^ 2) a = true) :
    ∃! p : ℕ × ℕ, p.1 ≤ p.2 ∧ p.1 ^ 2 + p.2 ^ 2 = a ^ 2 + b ^ 2 := by
  refine ⟨(a, b), ⟨hab, rfl⟩, ?_⟩
  rintro ⟨p, q⟩ ⟨hpq, hs⟩
  simp only at hpq hs
  have hp2 : 2 * (p * p) ≤ a ^ 2 + b ^ 2 := by nlinarith
  have hpr : p ≤ Nat.sqrt (a ^ 2 + b ^ 2) := Nat.le_sqrt.mpr (by nlinarith)
  have hall := List.all_eq_true.mp h p (List.mem_range.mpr (by omega))
  have hsq : isSq (a ^ 2 + b ^ 2 - p * p) = true := by
    have : a ^ 2 + b ^ 2 - p * p = q * q := by rw [← hs]; ring_nf; omega
    simp [isSq, this]
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not] at hall
  rcases hall with rfl | hall
  · have : q ^ 2 = b ^ 2 := by omega
    have hq : q = b := by
      have := (Nat.pow_left_injective (by norm_num : 2 ≠ 0)) this
      exact this
    rw [hq]
  · rcases hall with hall | hall
    · exact absurd hp2 hall
    · rw [hsq] at hall; exact absurd hall (by decide)

theorem okc_sound (n : ℕ) (c : ℕ × ℕ) (h : okc n c = true) :
    ∃ x y : ℤ, (n : ℤ) = |x| + |y| ∧ InA281292 (x ^ 2 + y ^ 2).toNat := by
  obtain ⟨a, b⟩ := c
  simp only [okc, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hn, hab⟩, hpos⟩, hsqf⟩, hu⟩ := h
  refine ⟨a, b, ?_, ?_⟩
  · rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
    exact_mod_cast hn.symm
  · have e : ((a : ℤ) ^ 2 + (b : ℤ) ^ 2).toNat = a ^ 2 + b ^ 2 := by
      rw [show ((a : ℤ) ^ 2 + (b : ℤ) ^ 2) = ((a ^ 2 + b ^ 2 : ℕ) : ℤ) by push_cast; ring]
      exact Int.toNat_natCast _
    rw [e]
    exact ⟨sqf_of _ hpos hsqf, uniq_sound a b hab hu⟩

def c0 : List (ℕ × ℕ) :=
  [(0, 1), (1, 1), (1, 2), (1, 3), (2, 3), (1, 5), (2, 5), (3, 5), (4, 5), (3, 7), (5, 6), (5, 7), (5, 8), (5, 9), (7, 8), (5, 11), (7, 10), (5, 13), (9, 10), (9, 11), (8, 13), (7, 15), (10, 13), (5, 19), (12, 13), (11, 15), (10, 17), (13, 15), (14, 15), (13, 17), (11, 20), (15, 17), (14, 19), (15, 19), (17, 18), (13, 23), (15, 22), (13, 25), (19, 20), (19, 21), (18, 23), (17, 25), (20, 23), (17, 27), (22, 23), (15, 31), (22, 25), (23, 25), (24, 25), (21, 29), (25, 26), (25, 27), (25, 28), (25, 29), (23, 32), (23, 33), (26, 31), (25, 33), (29, 30), (19, 41), (30, 31), (27, 35), (29, 34), (29, 35), (32, 33), (31, 35), (30, 37), (29, 39), (34, 35), (33, 37), (35, 36), (35, 37), (34, 39), (35, 39), (34, 41), (35, 41), (37, 40), (29, 49), (39, 40), (39, 41), (31, 50), (37, 45), (40, 43), (37, 47), (42, 43), (35, 51), (41, 46), (35, 53), (40, 49), (43, 47), (43, 48), (41, 51), (44, 49), (45, 49), (47, 48), (35, 61), (45, 52), (45, 53), (40, 59), (43, 57), (50, 51), (47, 55), (50, 53), (49, 55), (47, 58), (43, 63), (51, 56), (53, 55), (52, 57), (51, 59), (53, 58), (55, 57), (55, 58), (55, 59), (54, 61), (55, 61), (56, 61), (53, 65), (55, 64), (47, 73), (60, 61), (51, 71), (59, 64), (59, 65), (61, 64)]

set_option maxHeartbeats 0 in
theorem b0 : (List.range' 1 125).all (fun n => okc n (c0.getD (n - 1) (0, 0))) = true := by
  decide +kernel

def c1 : List (ℕ × ℕ) :=
  [(31, 95), (62, 65), (55, 73), (55, 74), (63, 67), (65, 66), (65, 67), (65, 68), (65, 69), (64, 71), (63, 73), (66, 71), (59, 79), (69, 70), (67, 73), (70, 71), (65, 77), (64, 79), (67, 77), (72, 73), (71, 75), (67, 80), (73, 75), (72, 77), (71, 79), (65, 86), (71, 81), (74, 79), (67, 87), (74, 81), (71, 85), (77, 80), (75, 83), (79, 80), (73, 87), (78, 83), (77, 85), (79, 84), (79, 85), (82, 83), (65, 101), (77, 90), (83, 85), (84, 85), (83, 87), (85, 86), (77, 95), (85, 88), (85, 89), (87, 88), (85, 91), (82, 95), (85, 93), (87, 92), (89, 91), (90, 91), (87, 95), (85, 98), (85, 99), (91, 94), (85, 101), (92, 95), (93, 95), (89, 100), (93, 97), (93, 98), (91, 101), (94, 99), (95, 99), (97, 98), (95, 101), (96, 101), (95, 103), (99, 100), (97, 103), (100, 101), (91, 111), (94, 109), (97, 107), (102, 103), (101, 105), (95, 112), (93, 115), (104, 105), (79, 131), (103, 108), (101, 111), (104, 109), (97, 117), (106, 109), (103, 113), (107, 110), (105, 113), (109, 110), (109, 111), (110, 111), (101, 121), (109, 114), (109, 115), (107, 118), (95, 131), (107, 120), (79, 149), (110, 119), (113, 117), (115, 116), (115, 117), (105, 128), (115, 119), (116, 119), (115, 121), (116, 121), (115, 123), (117, 122), (119, 121), (115, 126), (117, 125), (119, 124), (109, 135), (122, 123), (115, 131), (122, 125), (123, 125), (122, 127), (123, 127)]

set_option maxHeartbeats 0 in
theorem b1 : (List.range' 126 125).all (fun n => okc n (c1.getD (n - 126) (0, 0))) = true := by
  decide +kernel

def c2 : List (ℕ × ℕ) :=
  [(123, 128), (125, 127), (125, 128), (119, 135), (124, 131), (121, 135), (127, 130), (125, 133), (125, 134), (129, 131), (130, 131), (115, 147), (130, 133), (127, 137), (131, 134), (123, 143), (127, 140), (133, 135), (129, 140), (133, 137), (135, 136), (131, 141), (134, 139), (135, 139), (137, 138), (133, 143), (136, 141), (129, 149), (139, 140), (137, 143), (136, 145), (101, 181), (135, 148), (139, 145), (139, 146), (133, 153), (142, 145), (133, 155), (144, 145), (139, 151), (130, 161), (145, 147), (145, 148), (145, 149), (146, 149), (143, 153), (145, 152), (135, 163), (149, 150), (149, 151), (146, 155), (147, 155), (145, 158), (129, 175), (147, 158), (145, 161), (152, 155), (149, 159), (154, 155), (153, 157), (148, 163), (155, 157), (155, 158), (147, 167), (157, 158), (153, 163), (152, 165), (143, 175), (157, 162), (159, 161), (160, 161), (151, 171), (159, 164), (155, 169), (162, 163), (161, 165), (157, 170), (159, 169), (164, 165), (161, 169), (155, 176), (161, 171), (164, 169), (165, 169), (167, 168), (155, 181), (165, 172), (163, 175), (160, 179), (169, 171), (168, 173), (157, 185), (165, 178), (165, 179), (172, 173), (163, 183), (172, 175), (155, 193), (174, 175), (169, 181), (173, 178), (175, 177), (169, 184), (175, 179), (172, 183), (161, 195), (176, 181), (175, 183), (177, 182), (179, 181), (178, 183), (175, 187), (173, 190), (177, 187), (181, 184), (181, 185), (182, 185), (183, 185), (179, 190), (179, 191), (185, 186), (161, 211), (179, 194), (177, 197), (187, 188)]

set_option maxHeartbeats 0 in
theorem b2 : (List.range' 251 125).all (fun n => okc n (c2.getD (n - 251) (0, 0))) = true := by
  decide +kernel

def c3 : List (ℕ × ℕ) :=
  [(185, 191), (187, 190), (173, 205), (189, 190), (187, 193), (178, 203), (187, 195), (188, 195), (185, 199), (186, 199), (191, 195), (191, 196), (185, 203), (189, 200), (179, 211), (195, 196), (171, 221), (194, 199), (189, 205), (196, 199), (193, 203), (197, 200), (183, 215), (199, 200), (197, 203), (193, 208), (187, 215), (193, 210), (199, 205), (202, 203), (201, 205), (201, 206), (203, 205), (204, 205), (199, 211), (200, 211), (205, 207), (204, 209), (205, 209), (207, 208), (201, 215), (205, 212), (203, 215), (207, 212), (209, 211), (206, 215), (207, 215), (209, 214), (209, 215), (212, 213), (205, 221), (207, 220), (209, 219), (212, 217), (213, 217), (213, 218), (211, 221), (208, 225), (215, 219), (217, 218), (215, 221), (212, 225), (215, 223), (215, 224), (217, 223), (220, 221), (217, 225), (220, 223), (215, 229), (222, 223), (205, 241), (220, 227), (223, 225), (224, 225), (211, 239), (225, 226), (217, 235), (209, 244), (219, 235), (223, 232), (223, 233), (221, 236), (225, 233), (229, 230), (229, 231), (230, 231), (227, 235), (229, 234), (227, 237), (223, 242), (231, 235), (232, 235), (223, 245), (225, 244), (233, 237), (235, 236), (235, 237), (235, 238), (227, 247), (224, 251), (225, 251), (236, 241), (229, 249), (235, 244), (239, 241), (238, 243), (225, 257), (239, 244), (239, 245), (241, 244), (241, 245), (242, 245), (239, 249), (230, 259), (243, 247), (236, 255), (235, 257), (240, 253), (235, 259), (241, 254), (241, 255), (246, 251), (245, 253), (247, 252), (249, 251)]

set_option maxHeartbeats 0 in
theorem b3 : (List.range' 376 125).all (fun n => okc n (c3.getD (n - 376) (0, 0))) = true := by
  decide +kernel

theorem step : OMA.R_oeis_a281292_R1.H1 := by
  intro n h1 h2
  by_cases e0 : 1 ≤ n ∧ n < 126
  · exact okc_sound n _ (List.all_eq_true.mp b0 n (List.mem_range'_1.mpr ⟨e0.1, by omega⟩))
  by_cases e1 : 126 ≤ n ∧ n < 251
  · exact okc_sound n _ (List.all_eq_true.mp b1 n (List.mem_range'_1.mpr ⟨e1.1, by omega⟩))
  by_cases e2 : 251 ≤ n ∧ n < 376
  · exact okc_sound n _ (List.all_eq_true.mp b2 n (List.mem_range'_1.mpr ⟨e2.1, by omega⟩))
  by_cases e3 : 376 ≤ n ∧ n < 501
  · exact okc_sound n _ (List.all_eq_true.mp b3 n (List.mem_range'_1.mpr ⟨e3.1, by omega⟩))
  omega

end OMA.A281292H1

theorem OMA.solution : OMA.R_oeis_a281292_R1.H1 := OMA.A281292H1.step
