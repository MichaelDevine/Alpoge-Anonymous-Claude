module
public import Proofs.ArtinGalois.CurveReductionArtinGaloisLePart2

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V ArtinGaloisNs2170 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace Arithmetic2.CurveReduction

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

variable (k) in
def artinGaloisDef_828 (x : F) (n : ℕ) (t γ : F) (i : ℕ) : CoreArithmeticNs226 k F → F :=
  IsArtinGaloisLePred110 t (-(γ * (t ^ (i + 1))⁻¹ * matrixLinearDef_196 k x t * (matrixLinearDef_196 k x t ^ n)⁻¹))

theorem coeff_mem_lem_68 (x : F) (n : ℕ) (t γ : F) (i : ℕ) : artinGaloisDef_828 k x n t γ i ∈ submoduleDef_132 k F := by
  exact abs_mem_lem_268 t _

theorem coeff_eq_lem_1016 {x t : F} (hx : IsDerivCoeffExistsPred2 k x) (ht : IsDerivCoeffExistsPred2 k t) {n : ℕ}
    {h h' γ : F} (hh : h = h' * matrixLinearDef_196 k x t ^ n) {Q : k[X]}
    (hQ : Algebra.trace k⟮t⟯ F (h' * γ) = aeval (AdjoinSimple.gen k t) Q) (i : ℕ) :
    sumDef_82 k x (h • artinGaloisDef_828 k x n t γ i) = Q.coeff i := by
  have hD : matrixLinearDef_196 k x t ≠ 0 := (artin_galois_iff_lem_552 hx).1 ht
  have matrix_linear_mem_lem_1702 : Algebra.trace k⟮t⟯ F (-(h' * γ)) = aeval (AdjoinSimple.gen k t) (-Q) := by
    rw [map_neg, hQ, map_neg]
  have e : h * -(γ * (t ^ (i + 1))⁻¹ * matrixLinearDef_196 k x t * (matrixLinearDef_196 k x t ^ n)⁻¹) =
      -(h' * γ) * (t ^ (i + 1))⁻¹ * matrixLinearDef_196 k x t := by
    rw [hh]
    field_simp
  rw [artinGaloisDef_828, artin_galois_ne_zero_lem_582, e, coeff_eq_lem_778 hx ht matrix_linear_mem_lem_1702, coeff_neg, neg_neg]

variable (p : ℕ) [Fact p.Prime] [CharP F p]

theorem coeff_eq_lem_514 {x t : F} (hx : IsDerivCoeffExistsPred2 k x) (ht : IsDerivCoeffExistsPred2 k t) {n M : ℕ}
    (hM : M + p = p * n + 1) {h h' γ : F} (hh : h = h' * matrixLinearDef_196 k x t ^ M) {Q : k[X]}
    (hQ : Algebra.trace k⟮t⟯ F (h' * γ ^ p) = aeval (AdjoinSimple.gen k t) Q) (i : ℕ) :
    sumDef_82 k x (h • artinGaloisDef_828 k x n t γ i ^ p) = Q.coeff (p * (i + 1) - 1) := by
  have hD : matrixLinearDef_196 k x t ≠ 0 := (artin_galois_iff_lem_552 hx).1 ht
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have matrix_linear_mem_lem_1702 : Algebra.trace k⟮t⟯ F (-(h' * γ ^ p)) = aeval (AdjoinSimple.gen k t) (-Q) := by
    rw [map_neg, hQ, map_neg]
  have h_step_hyp_44440 : matrixLinearDef_196 k x t ^ M * matrixLinearDef_196 k x t ^ p = matrixLinearDef_196 k x t ^ (p * n) * matrixLinearDef_196 k x t := by
    rw [← pow_add, hM, pow_succ]
  have e : h * (-(γ * (t ^ (i + 1))⁻¹ * matrixLinearDef_196 k x t * (matrixLinearDef_196 k x t ^ n)⁻¹)) ^ p =
      -(h' * γ ^ p) * (t ^ (p * (i + 1) - 1 + 1))⁻¹ * matrixLinearDef_196 k x t := by
    rw [hh, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 (mul_ne_zero hp (Nat.succ_ne_zero i))),
      mul_comm p (i + 1), pow_mul, neg_pow, neg_one_pow_char F p, mul_pow, mul_pow, mul_pow,
      inv_pow, inv_pow, ← pow_mul (matrixLinearDef_196 k x t) n p, ← pow_mul t, mul_comm n p]
    generalize (t ^ ((i + 1) * p))⁻¹ = s
    have h_exists_hyp_264 : matrixLinearDef_196 k x t ^ (p * n) ≠ 0 := pow_ne_zero _ hD
    field_simp
    linear_combination (-(h' * γ ^ p)) * s * h_step_hyp_44440
  rw [artinGaloisDef_828, artin_galois_eq_lem_5860 _ _ hp, artin_galois_ne_zero_lem_582, e, coeff_eq_lem_778 hx ht matrix_linear_mem_lem_1702, coeff_neg, neg_neg]

theorem sum_eq_lem_896 {x : F} (hx : IsDerivCoeffExistsPred2 k x) {ι : Type} [Fintype ι]
    {α : ι → CoreArithmeticNs226 k F → F} (hα : ∀ l, α l ∈ submoduleDef_132 k F) (c : ι → k) (h : F) :
    sumDef_82 k x (h • ∑ l, c l • α l) = ∑ l, c l * sumDef_82 k x (h • α l) := by
  have hmem : ∀ l ∈ Finset.univ, c l • h • α l ∈ submoduleDef_132 k F := fun l _ =>
    artin_galois_mem_lem_166 ((submoduleDef_132 k F).smul_mem h (hα l)) (c l)
  rw [Finset.smul_sum]
  simp_rw [smul_comm h]
  rw [sum_mem_lem_606 hx _ hmem]
  exact Finset.sum_congr rfl fun l _ => artin_galois_eq_lem_1308 hx ((submoduleDef_132 k F).smul_mem h (hα l)) (c l)

theorem sum_eq_lem_1262 {x : F} (hx : IsDerivCoeffExistsPred2 k x) {ι : Type} [Fintype ι]
    {α : ι → CoreArithmeticNs226 k F → F} (hα : ∀ l, α l ∈ submoduleDef_132 k F) (c : ι → k) (h : F) :
    sumDef_82 k x (h • (∑ l, c l • α l) ^ p) = ∑ l, c l ^ p * sumDef_82 k x (h • α l ^ p) := by
  have e : (∑ l, c l • α l) ^ p = ∑ l, c l ^ p • α l ^ p := by
    funext P
    simp only [Pi.pow_apply, Finset.sum_apply, Pi.smul_apply]
    rw [sum_pow_char]
    exact Finset.sum_congr rfl fun l _ => smul_pow _ _ _
  rw [e]
  exact sum_eq_lem_896 hx (fun l => abs_mem_lem_414 (hα l) p) _ h

end Arithmetic2.CurveReduction
