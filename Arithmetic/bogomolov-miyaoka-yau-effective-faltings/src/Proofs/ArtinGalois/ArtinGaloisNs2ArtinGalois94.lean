import Proofs.MatrixLinear.ArtinGaloisNs2MatrixLinearPred16
import Proofs.ArtinGalois.ArtinGaloisNs2Le4

noncomputable section

namespace Arithmetic2.Parshin.ArtinGaloisNs2

open Module CoreArithmeticNs3662 IntermediateField CoreArithmeticNs12
open scoped NNReal Classical Matrix

theorem artin_galois_prop_lem_94 {L Ω K : Type} [Field L] [Field Ω] [Field K] [Algebra L Ω] [Algebra Ω K] {t : Ω} {x : K}
    {B : ArtinGaloisNs28 K →ₗ[ℚ] ArtinGaloisNs28 K →ₗ[ℚ] ℝ} (hI : ArtinGaloisStruct472 L t x B) {ι : Type} [Fintype ι] {s : ι → K} (hs : s ≠ 0) :
    IsMatrixLinearLePred8 L Ω B (IsSubmoduleIffPred s) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hs
  rw [IsSubmoduleIffPred, dif_pos ⟨s i, by simp, hi⟩]
  exact hI.core_arithmetic_eq_lem_8186 _

theorem artin_galois_eq_lem_9760 : WittSubspaceNs1142 := by
  intro k abs_exists_lem_148 convexMeasureDef_662 polynomial_rings_eq_lem_2330 polynomial_rings_eq_lem hT hG hN hF hS L Ω K _ _ _ _ _ t x hb hK A A' hA r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 h B z hI hn hst
  obtain ⟨a, ha0, ha⟩ := h.flat
  obtain ⟨ε, hε, hg⟩ := hG L Ω t hb r ν P a h.val_fld_1726 ha0
  obtain ⟨mvpoly_poly_submodule_exists_lem_6, hfl⟩ := hF L Ω K t x hb hK A A' hA r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 h
  obtain ⟨e, he⟩ := hfl ε hε
  obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := hfl 1 (by simp)
  obtain ⟨M, hM⟩ := polynomial_rings_eq_lem_2330 L Ω K t x hb hK _ _ G e mvpoly_poly_submodule_exists_lem_6
  obtain ⟨M', hM'⟩ := polynomial_rings_eq_lem_2330 L Ω K t x hb hK _ _ G e' mvpoly_poly_submodule_exists_lem_6
  obtain ⟨p1, p2, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := hS L Ω K t x hb hK A A' hA r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 h B z hI hn ε e M hε he hM
  obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -⟩ := hS L Ω K t x hb hK A A' hA r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 h B z hI hn 1 e' M' (by simp) matrix_linear_eq_zero_lem_1192 hM'
  have s1 := (hT L Ω t hb _ ν h.val_fld_1726 ε hε).2.1
  have s2 := (hT L Ω t hb _ ν h.val_fld_1726 1 (by simp)).2.1
  set δ := submoduleDef_78 ν (⊤ : Submodule Ω (Fin (r + 1) → Ω))
  have hδ : 0 ≤ δ := s2 ▸ Finset.sum_nonneg fun i _ => hst i
  have hf : IsMatrixLinearLePred8 L Ω B (convex_measure_eq_lem_120 K t) := artin_galois_prop_lem_94 hI (Function.ne_iff.2 ⟨0, by simp⟩)
  have fL := hn.fL
  have matrixDef_200 := hn.matrixDef_200
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨q, polynomial_rings_eq_lem_774, norm_le_lem_540⟩ := exists_rat_btwn (lt_add_of_pos_right δ (div_pos hη fL))
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q := hδ.trans_lt polynomial_rings_eq_lem_774
  have ev : ∀ N, B (PolynomialRingsNs2010 + q • convex_measure_eq_lem_120 K t) N = B PolynomialRingsNs2010 N + q * B (convex_measure_eq_lem_120 K t) N := fun N => by
    simp [Rat.smul_def]
  have HH : B (PolynomialRingsNs2010 + q • convex_measure_eq_lem_120 K t) (PolynomialRingsNs2010 + q • convex_measure_eq_lem_120 K t) = B PolynomialRingsNs2010 PolynomialRingsNs2010 + 2 * q * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 := by
    rw [ev, hI.symm PolynomialRingsNs2010, hI.symm (convex_measure_eq_lem_120 K t) (_ + _), ev, ev, hn.artin_galois_prop_of_ideal_lem_22, hI.symm PolynomialRingsNs2010 (convex_measure_eq_lem_120 K t)]
    ring
  have Hc : B (PolynomialRingsNs2010 + q • convex_measure_eq_lem_120 K t) (∑ i, (M i - D)) = B PolynomialRingsNs2010 PolynomialRingsNs2010 + (q + δ) * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 := by
    rw [map_sum, Fin.sum_univ_castSucc, ev, p1, p2, ← s1, add_mul, Finset.sum_mul,
      Finset.sum_congr rfl fun i _ => by rw [ev, (core_arithmetic_ne_zero_lem_70 i).1, (core_arithmetic_ne_zero_lem_70 i).2, mul_zero, add_zero]]
    ring
  have hH : 0 < B PolynomialRingsNs2010 PolynomialRingsNs2010 + 2 * q * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 := by positivity
  have key := polynomial_rings_eq_lem L Ω K t x hb hK B hI _ _ G e e' M M' D (PolynomialRingsNs2010 + q • convex_measure_eq_lem_120 K t) hM hM'.1 (fun i => ?_) (fun N hN' => ?_)
    (HH ▸ hH) (hN L Ω K t x hb hK A A' hA r κ ν P G D PolynomialRingsNs2010 PolynomialRingsNs1076 h)
  · rw [HH, Hc] at key
    have linear_recurrence_eq_lem_486 : (B PolynomialRingsNs2010 PolynomialRingsNs2010 + (q + δ) * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010) ^ 2 ≤ (B PolynomialRingsNs2010 PolynomialRingsNs2010 + 2 * q * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith) 2
    have linear_recurrence_eq_lem_500 := matrix_linear_le_lem_512 a hg ha
    have linear_recurrence_eq_lem_320 : 3 * ∑ i, B (M i - D) (M i - D) ≤ B PolynomialRingsNs2010 PolynomialRingsNs2010 + 2 * q * B (convex_measure_eq_lem_120 K t) PolynomialRingsNs2010 :=
      le_of_mul_le_mul_right (by nlinarith) hH
    have linear_recurrence_eq_lem_844 := mul_lt_mul_of_pos_right norm_le_lem_540 fL
    rw [add_mul, div_mul_cancel₀ _ fL.ne'] at linear_recurrence_eq_lem_844
    linarith
  · rw [ev]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182]
      positivity
    · rw [(matrix_linear_ne_zero_lem_334 i).1, (matrix_linear_ne_zero_lem_334 i).2, mul_zero, add_zero]
      exact mul_nonneg (hst i) fL.le
  · rw [ev]
    exact add_nonneg (hn.val_fld_2798 N hN') (mul_nonneg polynomial_rings_eq_lem_1442.le (hf N hN'))

end Arithmetic2.Parshin.ArtinGaloisNs2
