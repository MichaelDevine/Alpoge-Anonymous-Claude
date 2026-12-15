module
public import Proofs.MatrixLinear.CorollariesMatrixLinear820
import Mathlib.NumberTheory.ModularForms.EisensteinSeries.QExpansion
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

@[expose] public section

namespace Corollaries

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma zeta_lseries_eq_lem_8 : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_eq_bernoulli'_of_ne_one (by norm_num), bernoulli'_def]
  have h5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, bernoulli'_zero, bernoulli'_one,
    bernoulli'_two, bernoulli'_three, bernoulli'_four, h5]
  norm_num [Nat.choose]

private lemma riemann_zeta_eq_lem_10 : riemannZeta 6 = (π : ℂ) ^ 6 / 945 := by
  have h := riemannZeta_two_mul_nat (k := 3) (by norm_num)
  rw [zeta_lseries_eq_lem_8] at h
  norm_num [Nat.factorial] at h
  rw [h]
  ring

private lemma riemann_zeta_eq_lem_14 (τ : ℍ) {μ : ℂ} (hμ : μ ≠ 0) {k : ℕ} (hk : 3 ≤ k) :
    (matrixLinearDef_820 τ μ hμ).G k = (μ ^ k)⁻¹ * (2 * riemannZeta k * ModularForm.E hk τ) := by
  set L := matrixLinearDef_820 τ μ hμ
  let e : (Fin 2 → ℤ) ≃ L.lattice :=
    ((finTwoArrowEquiv ℤ).trans (Equiv.prodComm ℤ ℤ)).trans L.latticeEquivProd.symm.toEquiv
  have h1 : L.G k = ∑' v : Fin 2 → ℤ, (μ ^ k)⁻¹ * EisensteinSeries.eisSummand k v τ := by
    rw [PeriodPair.G, ← e.tsum_eq]
    refine tsum_congr fun v ↦ ?_
    simp only [e, Equiv.trans_apply, finTwoArrowEquiv_apply, Equiv.prodComm_apply,
      LinearEquiv.coe_toEquiv, L.latticeEquiv_symm_apply]
    change (((v 1 : ℂ) * μ + (v 0 : ℂ) * (μ * τ)) ^ k)⁻¹ = _
    simp only [EisensteinSeries.eisSummand, zpow_neg, zpow_natCast]
    rw [show (v 1 : ℂ) * μ + v 0 * (μ * τ) = μ * (v 0 * τ + v 1) by ring, mul_pow, mul_inv]
  have hE : ModularForm.E hk τ = (1 / 2 : ℂ) * eisensteinSeries (N := 1) 0 k τ := rfl
  rw [h1, tsum_mul_left, tsum_eisSummand_eq_riemannZeta_mul_eisensteinSeries hk τ, hE]
  ring

theorem zeta_lseries_eq_lem_6 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) :
    (matrixLinearDef_820 τ μ hμ).g₂ = (2 * (π : ℂ)) ^ 4 * ModularForm.E₄ τ / (12 * μ ^ 4) := by
  rw [PeriodPair.g₂, riemann_zeta_eq_lem_14 τ hμ (by norm_num : 3 ≤ 4)]
  rw [show ((4 : ℕ) : ℂ) = 4 by norm_num, riemannZeta_four]
  have hE : ModularForm.E (by norm_num : 3 ≤ 4) τ = ModularForm.E₄ τ := rfl
  rw [hE]
  field_simp
  ring

theorem zeta_lseries_eq_lem_32 (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0) :
    (matrixLinearDef_820 τ μ hμ).g₃ = (2 * (π : ℂ)) ^ 6 * ModularForm.E₆ τ / (216 * μ ^ 6) := by
  rw [PeriodPair.g₃, riemann_zeta_eq_lem_14 τ hμ (by norm_num : 3 ≤ 6)]
  rw [show ((6 : ℕ) : ℂ) = 6 by norm_num, riemann_zeta_eq_lem_10]
  have hE : ModularForm.E (by norm_num : 3 ≤ 6) τ = ModularForm.E₆ τ := rfl
  rw [hE]
  field_simp
  ring

end Corollaries
