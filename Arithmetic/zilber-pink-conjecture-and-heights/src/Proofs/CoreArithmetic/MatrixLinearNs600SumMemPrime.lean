import Proofs.MatrixLinear.MatrixLinearNs600SubmoduleEqZero
import Proofs.ArtinGalois.CoreArithmeticNs3740LogCardExists

set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 200000
open PureShimuraBounds.X
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs2568.MatrixLinearNs600
open Matrix Finset PureShimura.L MatrixLinearNs1282 CoreArithmeticNs3380
section
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {K : Type} [Field K] [CharZero K] {v : Val K} {x y y' z h : IsPolynomialRingsEqPred490 n K} {g g' : GL (Fin n) K} {c : ℕ}
  {i k : ℤ} {r r' b : ℝ}
omit [CharZero K]
end
variable {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {c a β : ℕ} {B : Prop} {δ w t g : PolynomialRingsNs2040 n l} (d : ArtinGaloisNs1516 L l c a β B δ w t)
  {y : IsPolynomialRingsEqPred490 n ℚ_[l]}
theorem sum_mem_of_prime_lem_10 [PureShimuraBounds.T.Sc] (convexMeasureDef_422 : PureShimura.CoreArithmeticNs2568.T.IsFinrankEqPred26) (c : ℕ) : PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 c) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun C : ℕ => ∀ {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {a β : ℕ} {B : Prop} {δ w t : PolynomialRingsNs2040 n l}
    (d : ArtinGaloisNs1516 L l c a β B δ w t), ∃ π : ℤ → CoreArithmeticNs1920 n ℚ_[l], ∑ k ∈ Icc (-2) 2, π k = 1 ∧ ∀ k, MatrixLinearNs2280 (polynomialRingsDef_1212 l) (l ^ (C * β)) (π k) ∧ ∀ y,
      π k *ᵥ y ∈ wt L d.x k ∧ (d.e *ᵥ y = y → d.e *ᵥ π k *ᵥ y = π k *ᵥ y) ∧ ∀ i, y ∈ wt L d.h i → π k *ᵥ y ∈ wt L d.h i := by
  obtain ⟨C, convexMeasureDef_422⟩ := convexMeasureDef_422 c
  refine ⟨C, fun {n L l _ a β B δ w t} d => ?_⟩
  have z := d.ty.1.sum_prop_of_coeff_lem.2.1
  choose π p1 p2 core_arithmetic_ne_zero_lem_70 using fun k => convexMeasureDef_422 _ L _ _ _ d.ok.1 d.x (matrix_linear_eq_lem_10942 z (by have := d.ok.1.1; omega)) (d.IsMvpolyPolyCardExistsPred10.1 _ (by simp)) {k}
  refine ⟨π, matrix_linear_exists_lem_22 z fun i m y q => ?_, fun k => ⟨pow_mul' (l : ℝ) C β ▸ p2 k, fun y => ⟨matrix_linear_eq_of_abs_lem_14 z (π k *ᵥ · ∈ _)
    (by simp) (fun x y p q => mulVec_add (π k) x y ▸ add_mem p q) (fun j _ y q => ?_) y, fun m => by
      rw [mulVec_mulVec, (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (coreArithmeticDef_1180 d)).eq, ← mulVec_mulVec, m],
    fun i => matrix_linear_mem_of_matrix_lem_32 (Algebra.commute_of_mem_adjoin_singleton_of_commute (p1 k) (sub_eq_zero.1 (by
      rw [← matrix_linear_eq_lem_4996, matrix_linear_iff_lem_1094.1 d.ty.1.sum_prop_of_coeff_lem.2.2.1, Int.cast_zero, zero_smul, sum_eq_zero_lem_176]))).eq.symm⟩⟩⟩
  · rw [sum_mulVec, sum_eq_single i (fun k _ o => (core_arithmetic_ne_zero_lem_70 k i y q).2 o.symm) fun o => (o (mem_Icc.2 (by simpa using m))).elim,
      (core_arithmetic_ne_zero_lem_70 i i y q).1 rfl, one_mulVec]
  · by_cases o : j = k
    · rwa [(core_arithmetic_ne_zero_lem_70 k j y q).1 o, ← o]
    · rw [(core_arithmetic_ne_zero_lem_70 k j y q).2 o]; exact zero_mem _
theorem prime_mem_lem_44 [PureShimuraBounds.T.Sc] (core_arithmetic_exists_lem_338 : PureShimura.CoreArithmeticNs2568.T.IsArtinGaloisExistsPred356) (c : ℕ) : PureShimuraBounds.T.WittSubspaceNs304 (PureShimuraBounds.T.CoreArithmeticNs3798 c) (PureShimuraBounds.T.convex_measure_le_lem_54 1) PureShimuraBounds.T.CoreArithmeticNs3798 fun C : ℕ => ∀ {n : ℕ} {L : MatrixMatrixSumStruct n} {l : ℕ} [Fact l.Prime] {β : ℕ}, ConvexMeasureSitesNs2 L (polynomialRingsDef_1212 l) c (l ^ β) →
    (∀ y g, ∀ k ∈ G L ℚ_[l], WittSubspaceNs304 L y g → WittSubspaceNs304 L (k⁻¹.1 *ᵥ y) (k⁻¹ * g * k)) ∧
    ∀ y g (j : ℕ), WittSubspaceNs304 L y g → ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (l ^ (C * β + j))⁻¹ y → g ∈ IsMvpolyPolyTotDegEqZeroPred2 L (polynomialRingsDef_1212 l) (l ^ j)⁻¹ := by
  obtain ⟨C, core_arithmetic_exists_lem_338⟩ := core_arithmetic_exists_lem_338 c
  refine ⟨C, fun {n L l _ β} o => ⟨fun y g k m e => (core_arithmetic_exists_lem_338 _ L _ _ _ o).2.1 y g k⁻¹ e (submodule_iff_lem_66.1 (inv_mem m)).1, fun y g j e p => ?_⟩⟩
  have k : ∀ y g, WittSubspaceNs304 L y g → ConvexMeasureSitesNs (polynomialRingsDef_1212 l) (l ^ (C * β + j))⁻¹ y → WittSubspaceNs304 L (-y) g⁻¹ ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) (l ^ j)⁻¹ (g.1 - 1) ∧ MatrixLinearNs2280 (polynomialRingsDef_1212 l) 1 g.1 :=
    fun y g e p => by
      obtain ⟨g, e', a, b⟩ := (core_arithmetic_exists_lem_338 _ L _ _ _ o).2.2 y e.1
      obtain rfl := complex_analytic_eq_lem_660 e e'
      have := b _ (by positivity) ((inv_le_one_of_one_le₀ (artinGaloisDef _)).trans (artinGaloisDef β)) p
      rw [pow_add, mul_inv, ← pow_mul', mul_inv_cancel_left₀ (one_pos.trans_le (artinGaloisDef _)).ne'] at this
      exact ⟨a, this, by simpa using (matrix_eq_lem_2668 this (inv_le_one_of_one_le₀ (artinGaloisDef j))).add mvpoly_poly_matrix_le_lem_16⟩
  exact (core_arithmetic_iff_lem_560 (by positivity)).2 ⟨polynomial_rings_mem_lem_104 e, ⟨(k y g e p).2.2, (k _ _ (k y g e p).1 (matrix_linear_exists_lem_1228 p)).2.2⟩, (k y g e p).2.1⟩
end PureShimura.CoreArithmeticNs2568.MatrixLinearNs600
