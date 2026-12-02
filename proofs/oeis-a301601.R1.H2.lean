import OMAReductions.R_oeis_a301601_R1
import Mathlib

/-! Step H2 of oeis-a301601.R1: for 35 < k ≤ 82, an explicit eleven-term certificate
`k^6 = x_1^6 + ... + x_11^6` with positive entries (found by a depth-first search). -/

namespace OMA.A301601H2

open OMA.S_oeis_a301601

theorem t36 : IsTerm 36 :=
  ⟨![35, 25, 20, 17, 12, 12, 7, 7, 5, 5, 1], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t37 : IsTerm 37 :=
  ⟨![35, 26, 25, 23, 15, 13, 13, 13, 8, 7, 7], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t38 : IsTerm 38 :=
  ⟨![35, 30, 25, 20, 19, 19, 17, 14, 13, 13, 7], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t39 : IsTerm 39 :=
  ⟨![35, 29, 28, 26, 25, 19, 11, 11, 7, 3, 3], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t40 : IsTerm 40 :=
  ⟨![35, 34, 25, 23, 23, 23, 17, 8, 7, 7, 6], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t41 : IsTerm 41 :=
  ⟨![35, 34, 29, 29, 21, 19, 17, 16, 11, 11, 7], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t42 : IsTerm 42 :=
  ⟨![39, 31, 31, 23, 17, 14, 14, 13, 12, 7, 7], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t43 : IsTerm 43 :=
  ⟨![42, 28, 22, 22, 22, 14, 11, 10, 2, 2, 2], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t44 : IsTerm 44 :=
  ⟨![41, 32, 31, 27, 19, 19, 17, 17, 14, 14, 7], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t45 : IsTerm 45 :=
  ⟨![44, 26, 25, 25, 23, 21, 15, 13, 7, 7, 1], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t46 : IsTerm 46 :=
  ⟨![44, 35, 25, 19, 19, 17, 14, 13, 13, 7, 6], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t47 : IsTerm 47 :=
  ⟨![43, 39, 28, 26, 23, 7, 7, 5, 5, 1, 1], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t48 : IsTerm 48 :=
  ⟨![46, 35, 31, 15, 14, 14, 11, 11, 9, 1, 1], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t49 : IsTerm 49 :=
  ⟨![41, 35, 35, 35, 35, 31, 29, 25, 15, 8, 2], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t50 : IsTerm 50 :=
  ⟨![49, 31, 26, 26, 23, 21, 17, 16, 11, 11, 7], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t51 : IsTerm 51 :=
  ⟨![49, 38, 25, 25, 25, 15, 7, 7, 5, 3, 2], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t52 : IsTerm 52 :=
  ⟨![49, 41, 31, 24, 20, 17, 14, 13, 7, 1, 1], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t53 : IsTerm 53 :=
  ⟨![51, 35, 35, 29, 23, 19, 19, 19, 14, 5, 2], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t54 : IsTerm 54 :=
  ⟨![53, 35, 29, 21, 21, 17, 11, 5, 4, 2, 2], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t55 : IsTerm 55 :=
  ⟨![51, 37, 37, 35, 35, 32, 23, 19, 14, 5, 1], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t56 : IsTerm 56 :=
  ⟨![53, 37, 35, 35, 35, 28, 22, 9, 8, 5, 5], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t57 : IsTerm 57 :=
  ⟨![56, 34, 32, 30, 20, 18, 14, 10, 10, 8, 7], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t58 : IsTerm 58 :=
  ⟨![57, 35, 35, 20, 17, 14, 5, 5, 5, 2, 1], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t59 : IsTerm 59 :=
  ⟨![53, 47, 41, 37, 35, 19, 16, 15, 14, 7, 1], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t60 : IsTerm 60 :=
  ⟨![59, 38, 33, 23, 17, 9, 7, 7, 7, 4, 2], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t61 : IsTerm 61 :=
  ⟨![60, 35, 34, 28, 28, 22, 22, 22, 22, 20, 4], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t62 : IsTerm 62 :=
  ⟨![61, 35, 35, 31, 29, 22, 14, 6, 5, 5, 5], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t63 : IsTerm 63 :=
  ⟨![61, 43, 35, 31, 31, 30, 24, 23, 7, 7, 7], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t64 : IsTerm 64 :=
  ⟨![63, 37, 35, 31, 28, 25, 22, 17, 17, 16, 5], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t65 : IsTerm 65 :=
  ⟨![62, 49, 35, 35, 31, 23, 19, 15, 13, 11, 8], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t66 : IsTerm 66 :=
  ⟨![64, 48, 28, 28, 28, 24, 16, 16, 16, 16, 2], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t67 : IsTerm 67 :=
  ⟨![64, 44, 44, 42, 29, 28, 28, 22, 20, 10, 8], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t68 : IsTerm 68 :=
  ⟨![67, 41, 35, 34, 25, 17, 14, 7, 3, 2, 1], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t69 : IsTerm 69 :=
  ⟨![68, 42, 34, 32, 28, 27, 20, 14, 10, 10, 8], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t70 : IsTerm 70 :=
  ⟨![68, 50, 35, 33, 16, 13, 13, 7, 7, 7, 1], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t71 : IsTerm 71 :=
  ⟨![70, 46, 28, 25, 22, 20, 20, 14, 10, 10, 6], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t72 : IsTerm 72 :=
  ⟨![71, 42, 41, 31, 21, 10, 8, 7, 1, 1, 1], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t73 : IsTerm 73 :=
  ⟨![71, 50, 37, 37, 35, 27, 25, 14, 7, 5, 1], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t74 : IsTerm 74 :=
  ⟨![71, 55, 39, 35, 35, 28, 26, 25, 23, 19, 8], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t75 : IsTerm 75 :=
  ⟨![73, 53, 37, 35, 19, 17, 12, 10, 9, 7, 7], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t76 : IsTerm 76 :=
  ⟨![75, 47, 35, 35, 22, 20, 20, 17, 7, 5, 5], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t77 : IsTerm 77 :=
  ⟨![76, 50, 19, 16, 14, 14, 14, 14, 12, 8, 8], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t78 : IsTerm 78 :=
  ⟨![77, 49, 33, 31, 26, 26, 21, 17, 17, 13, 8], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t79 : IsTerm 79 :=
  ⟨![77, 56, 35, 34, 27, 17, 17, 11, 11, 11, 5], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t80 : IsTerm 80 :=
  ⟨![78, 53, 46, 37, 35, 31, 14, 13, 11, 7, 1], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t81 : IsTerm 81 :=
  ⟨![80, 50, 36, 34, 28, 24, 22, 22, 17, 14, 14], by decide, by simp [Fin.sum_univ_succ]⟩

theorem t82 : IsTerm 82 :=
  ⟨![80, 55, 49, 25, 19, 17, 17, 10, 7, 7, 6], by decide, by simp [Fin.sum_univ_succ]⟩

theorem step : OMA.R_oeis_a301601_R1.H2 := by
  intro k hk1 hk2
  interval_cases k
  · exact t36
  · exact t37
  · exact t38
  · exact t39
  · exact t40
  · exact t41
  · exact t42
  · exact t43
  · exact t44
  · exact t45
  · exact t46
  · exact t47
  · exact t48
  · exact t49
  · exact t50
  · exact t51
  · exact t52
  · exact t53
  · exact t54
  · exact t55
  · exact t56
  · exact t57
  · exact t58
  · exact t59
  · exact t60
  · exact t61
  · exact t62
  · exact t63
  · exact t64
  · exact t65
  · exact t66
  · exact t67
  · exact t68
  · exact t69
  · exact t70
  · exact t71
  · exact t72
  · exact t73
  · exact t74
  · exact t75
  · exact t76
  · exact t77
  · exact t78
  · exact t79
  · exact t80
  · exact t81
  · exact t82

end OMA.A301601H2

theorem OMA.solution : OMA.R_oeis_a301601_R1.H2 := OMA.A301601H2.step
