import Proofs.MatrixLinear.WittSubspaceNs1056SubmodulePrime10

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82 (wittSubspaceDef_772 IsCardLePred44 absDef_528)

namespace PolynomialRingsNs1050

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m : ℕ}

private abbrev primeDef_154 (r m : ℕ) (y : CoreArithmeticNs2806 r) : ConvexMeasureNs106 (matrixLinearDef_134 r m) := ⟨(y, 0), Nat.succ_pos m⟩

omit [Fact p.Prime] in
private theorem polynomial_rings_eq_lem_5562 (y : CoreArithmeticNs2806 r) (N : ℕ) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (X y ^ N) = monomial (Finsupp.single (primeDef_154 r m y) (p ^ m * N)) 1 := by
  rw [map_pow, ← X_pow_eq_monomial]
  simp [IsPolynomialRingsExistsPred102, threeSiteGhzOrWittVar, matrixLinearDef_134, primeDef_154, ← pow_mul]

private theorem polynomial_rings_eq_lem_1690 (y : CoreArithmeticNs2806 r) (N : ℕ) (ω : CoreArithmeticNs2806 r → ℝ) :
    deg_ne_lem p ω (Finsupp.single (primeDef_154 r m y) (p ^ m * N)) = N * ω y := by
  have hp : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  rw [deg_ne_lem, Finsupp.weight_single, nsmul_eq_mul]
  simp only [val_iff_lem_160, matrixLinearDef_134]
  push_cast
  field_simp
  ring

private theorem polynomial_rings_mem_lem_346 (y : CoreArithmeticNs2806 r) (N : ℕ) {ω : CoreArithmeticNs2806 r → ℝ} {γ : ℝ} (h : N * ω y ≤ γ) :
    IsPolynomialRingsExistsPred102 p (matrixLinearDef_134 r m) K (X y ^ N) ∈ IsSubmoduleAbsLePred p (matrixLinearDef_134 r m) K ω γ := by
  rw [polynomial_rings_eq_lem_5562]
  refine supp_iff_lem_50.2 fun a ha => ?_
  rw [Finset.mem_singleton.1 (support_monomial_subset ha), polynomial_rings_eq_lem_1690]
  exact h

private theorem polynomial_rings_le_lem_1422 {q s l m κ r : ℕ} (hq : 1 ≤ q) (hr : 2 ≤ r) :
    wittSubspaceDef_772 q s l m + κ ≤ IsCardLePred44 1 q r s l m κ := by
  unfold IsCardLePred44
  have h_step_hyp_51420 : 0 < r ^ 4 := by positivity
  have hst : wittSubspaceDef_772 q s l m + κ ≤ Arithmetic2.WittSubspaceNs82.absDef_218 1 q s l m κ (1 + 1) := by
    simp only [Arithmetic2.WittSubspaceNs82.absDef_218, Arithmetic2.WittSubspaceNs82.absDef_384]
    exact (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
  have hc : 0 < 100 * 1 * q * r ^ 4 := Nat.mul_pos (Nat.mul_pos (by norm_num) hq) h_step_hyp_51420
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ hc)

end PolynomialRingsNs1050

open PolynomialRingsNs1050 in
theorem polynomial_rings_le_lem_334 : PolynomialRingsNs1050 := by
  intro q s l m κ r hq hr p _ K _ δ hδ τ hτ
  have hN : wittSubspaceDef_772 q s l m + δ ≤ wittSubspaceDef_772 q s l m + κ := by omega
  have hS := polynomial_rings_le_lem_1422 (s := s) (l := l) (m := m) (κ := κ) hq hr
  refine ⟨polynomial_rings_mem_lem_346 _ _ ?_, polynomial_rings_mem_lem_346 _ _ ?_⟩
  · simp only [Pi.one_apply, mul_one]
    exact_mod_cast hN.trans hS
  · have hw : τ CoreArithmeticNs2806.coreArithmeticDef_472 ≤ Arithmetic2.WittSubspaceNs82.wittSubspaceDef_260 q r (τ ∘ mvpolyPolyAbsDef_48 r) := le_max_left _ _
    have h0 : 0 ≤ τ CoreArithmeticNs2806.coreArithmeticDef_472 := hτ _
    have hN' : ((wittSubspaceDef_772 q s l m + δ : ℕ) : ℝ) ≤ (wittSubspaceDef_772 q s l m : ℝ) + κ := by exact_mod_cast hN
    simp only [absDef_528, Nat.cast_one, one_mul, sub_self, zero_mul, add_zero]
    exact (mul_le_mul_of_nonneg_right hN' h0).trans (mul_le_mul_of_nonneg_left hw (by positivity))

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.WittSubspaceNs1056
