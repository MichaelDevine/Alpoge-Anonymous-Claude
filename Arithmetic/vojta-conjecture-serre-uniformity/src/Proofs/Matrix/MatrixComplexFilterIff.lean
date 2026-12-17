module
public import Proofs.Weierstrass.WeierstrassValuationMvpoly2

@[expose] public section

namespace AuxNs3019

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma aux_iff_lem_1889 (g : SL(2, ℤ)) :
    g • UpperHalfPlane.I = UpperHalfPlane.I ↔ g 0 0 = g 1 1 ∧ g 0 1 = -g 1 0 := by
  have aux_sym_6395 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.det_coe
  have hden : ((g 1 0 : ℂ) * Complex.I + (g 1 1 : ℂ)) ≠ 0 := by
    intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Fin.isValue, add_re, mul_re, intCast_re, Complex.I_re, mul_zero, intCast_im,
      Complex.I_im, mul_one, sub_self, zero_add, zero_re, Int.cast_eq_zero, add_im, mul_im,
      add_zero, zero_im] at h1 h2
    rw [h1, h2] at aux_sym_6395
    simp at aux_sym_6395
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_I]
  simp only [eq_intCast, Complex.ofReal_intCast]
  rw [div_eq_iff hden, Complex.ext_iff]
  simp only [Fin.isValue, add_re, mul_re, intCast_re, Complex.I_re, mul_zero, intCast_im,
    Complex.I_im, mul_one, sub_self, zero_add, zero_mul, add_im, mul_im, add_zero, one_mul,
    zero_sub, Int.cast_inj]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨h2, by exact_mod_cast h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by exact_mod_cast h2, h1⟩

private lemma finset_iff_lem_10 (g : SL(2, ℤ)) :
    g • UpperHalfPlane.I = UpperHalfPlane.I ↔
      g ∈ ({1, -1, ModularGroup.S, -ModularGroup.S} : Finset SL(2, ℤ)) := by
  classical
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨aux_sym_5150, hbc⟩ := (aux_iff_lem_1889 g).1 h
    have aux_sym_6395 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
      rw [← Matrix.det_fin_two]; exact g.det_coe
    rw [← aux_sym_5150, hbc] at aux_sym_6395
    have aux_sym_4153 : g 0 0 ≤ 1 := by nlinarith [sq_nonneg (g 1 0)]
    have aux_sym_2090 : -1 ≤ g 0 0 := by nlinarith [sq_nonneg (g 1 0)]
    have hc1 : g 1 0 ≤ 1 := by nlinarith [sq_nonneg (g 0 0)]
    have aux_sym_514 : -1 ≤ g 1 0 := by nlinarith [sq_nonneg (g 0 0)]
    have aux_sym_9549 : ∀ M : SL(2, ℤ), M 0 0 = g 0 0 → M 0 1 = g 0 1 → M 1 0 = g 1 0 →
        M 1 1 = g 1 1 → g = M := by
      intro M h_step_44196 aux_sym_3145 h_step_42554 h_step_11541
      ext i j
      fin_cases i <;> fin_cases j <;> simp [h_step_44196, aux_sym_3145, h_step_42554, h_step_11541]
    interval_cases hA : g 0 0 <;> interval_cases hC : g 1 0 <;> simp at aux_sym_6395
    · exact Or.inr (Or.inl (aux_sym_9549 _ (by simp) (by simp [hbc]) (by simp) (by simp [← aux_sym_5150])))
    · exact Or.inr (Or.inr (Or.inr (aux_sym_9549 _ (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, hbc]) (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, ← aux_sym_5150]))))
    · exact Or.inr (Or.inr (Or.inl (aux_sym_9549 _ (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, hbc]) (by simp [ModularGroup.coe_S])
        (by simp [ModularGroup.coe_S, ← aux_sym_5150]))))
    · exact Or.inl (aux_sym_9549 _ (by simp) (by simp [hbc]) (by simp) (by simp [← aux_sym_5150]))
  · rintro (rfl | rfl | rfl | rfl)
    · exact one_smul _ _
    · rw [ModularGroup.SL_neg_smul, one_smul]
    · rw [aux_iff_lem_1889, ModularGroup.coe_S]; simp
    · rw [ModularGroup.SL_neg_smul, aux_iff_lem_1889, ModularGroup.coe_S]; simp

theorem card_eq_lem_12 :
    Nat.card {g : SL(2, ℤ) // g • UpperHalfPlane.I = UpperHalfPlane.I} = 4 := by
  classical
  rw [Nat.card_congr (Equiv.subtypeEquivRight finset_iff_lem_10), Nat.card_eq_fintype_card,
    Fintype.card_coe]
  decide

end AuxNs3019
