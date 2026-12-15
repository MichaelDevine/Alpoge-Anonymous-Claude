import Proofs.CoreArithmetic.LinearRecurrenceNs130EchelonDerivEq10

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

variable {A : Subalgebra ℂ ℂ⸨X⸩} {k : ℕ} {φ : A} {b : Fin k → A}

theorem sum_eq_lem_2240 {T : ℂ} {x : A →ₐ[ℂ] ℂ} (hx : x ∈ matrix_linear_nonempty_lem_12 φ T) (q : Fin k → ℂ[X]) (h : Fin k → A) :
    x (∑ a, aeval φ (q a) * h a) = ∑ a, (q a).eval T * x (h a) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul, core_arithmetic_eq_lem_20908, show x φ = T from hx]

theorem LinearRecurrenceNs4.core_arithmetic_eq_lem_2728 (hb : LinearRecurrenceNs4 φ b) {q q' : Fin k → ℂ[X]}
    (h : ∑ a, aeval φ (q a) * b a = ∑ a, aeval φ (q' a) * b a) : q = q' := by
  exact (hb _).unique rfl h

theorem LinearRecurrenceNs4.matrix_exists_lem_84 (hb : LinearRecurrenceNs4 φ b) (h : Fin k → A) :
    ∃ M : Matrix (Fin k) (Fin k) ℂ[X], ∀ a, h a = ∑ a', aeval φ (M a a') * b a' := by
  choose M hM using fun a => (hb (h a)).exists
  exact ⟨Matrix.of M, hM⟩

theorem inj_eq_of_ncard_lem {T : ℂ} (hk : 0 < k) (hT : (matrix_linear_nonempty_lem_12 φ T).ncard = k) :
    ∃ w : Fin k → A →ₐ[ℂ] ℂ, Function.Injective w ∧ range w = matrix_linear_nonempty_lem_12 φ T := by
  have hfin : (matrix_linear_nonempty_lem_12 φ T).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have : Finite (matrix_linear_nonempty_lem_12 φ T) := hfin
  let e : matrix_linear_nonempty_lem_12 φ T ≃ Fin k := Finite.equivFinOfCardEq hT
  refine ⟨fun i => e.symm i, Subtype.val_injective.comp e.symm.injective, ?_⟩
  rw [show (fun i => (e.symm i).1) = Subtype.val ∘ e.symm from rfl, e.symm.surjective.range_comp, Subtype.range_coe]

theorem LinearRecurrenceNs4.det_ne_zero_of_fin_place_matrix_lem (hb : LinearRecurrenceNs4 φ b) {T : ℂ} {w : Fin k → A →ₐ[ℂ] ℂ} (hw : Function.Injective w)
    (hT : ∀ i, w i ∈ matrix_linear_nonempty_lem_12 φ T) : (Matrix.of fun i a => w i (b a)).det ≠ 0 := by
  intro h0
  obtain ⟨l, hl, hV⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  have hli := (linearIndependent_algHom_toLinearMap ℂ A ℂ).comp w hw
  refine hl (funext (Fintype.linearIndependent_iff.1 hli l (LinearMap.ext fun y => ?_)))
  obtain ⟨q, hq⟩ := (hb y).exists
  have h1 : ∀ a, ∑ i, l i * w i (b a) = 0 := fun a => congrFun hV a
  have h2 : ∀ i, w i y = ∑ a, (q a).eval T * w i (b a) := fun i => by rw [hq, sum_eq_lem_2240 (hT i)]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, Function.comp_apply, AlgHom.toLinearMap_apply, smul_eq_mul,
    LinearMap.zero_apply, h2, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [mul_left_comm _ ((q a).eval T)]
  rw [← Finset.mul_sum, h1, mul_zero]

theorem LinearRecurrenceNs4.matrix_linear_eq_zero_of_ncard_sum_lem (hb : LinearRecurrenceNs4 φ b) {T : ℂ} (hk : 0 < k) (hT : (matrix_linear_nonempty_lem_12 φ T).ncard = k) {c : Fin k → ℂ}
    (h : ∀ x ∈ matrix_linear_nonempty_lem_12 φ T, ∑ a, c a * x (b a) = 0) : c = 0 := by
  obtain ⟨w, hw, hr⟩ := inj_eq_of_ncard_lem hk hT
  have hm : ∀ i, w i ∈ matrix_linear_nonempty_lem_12 φ T := fun i => hr ▸ mem_range_self i
  refine Matrix.eq_zero_of_mulVec_eq_zero (hb.det_ne_zero_of_fin_place_matrix_lem hw hm) (funext fun i => ?_)
  simpa only [Matrix.mulVec, dotProduct, Matrix.of_apply, mul_comm, Pi.zero_apply] using h _ (hm i)

theorem matrix_det_eq_of_sum_lem {T : ℂ} {w : Fin k → A →ₐ[ℂ] ℂ} (hT : ∀ i, w i ∈ matrix_linear_nonempty_lem_12 φ T) {h : Fin k → A}
    {N : Matrix (Fin k) (Fin k) ℂ[X]} (hN : ∀ a, h a = ∑ a', aeval φ (N a a') * b a') :
    (Matrix.of fun i a => w i (h a)).det = N.det.eval T * (Matrix.of fun i a => w i (b a)).det := by
  have h1 : (Matrix.of fun i a => w i (h a)) =
      (Matrix.of fun i a => w i (b a)) * ((evalRingHom T).mapMatrix N).transpose := by
    ext i a
    rw [Matrix.of_apply, hN, sum_eq_lem_2240 (hT i), Matrix.mul_apply]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [h1, Matrix.det_mul, Matrix.det_transpose, ← RingHom.map_det, mul_comm, coe_evalRingHom]

theorem matrix_det_eq_of_inj_lem_2 {T : ℂ} {w : Fin k → A →ₐ[ℂ] ℂ} (hw : Function.Injective w) (hT : range w = matrix_linear_nonempty_lem_12 φ T)
    (h : Fin k → A) : matrixMatrixDef_4 φ h T = (Matrix.of fun i a => w i (h a)).det ^ 2 := by
  have h1 : (Matrix.of fun a a' => ∑ᶠ x ∈ matrix_linear_nonempty_lem_12 φ T, x (h a) * x (h a')) =
      (Matrix.of fun i a => w i (h a)).transpose * Matrix.of fun i a => w i (h a) := by
    ext a a'
    rw [Matrix.of_apply, ← hT, finsum_mem_range hw, finsum_eq_sum_of_fintype, Matrix.mul_apply]
    rfl
  rw [matrixMatrixDef_4, h1, Matrix.det_mul, Matrix.det_transpose, pow_two]

theorem LinearRecurrenceNs4.matrix_linear_ne_zero_of_ncard_lem (hb : LinearRecurrenceNs4 φ b) {T : ℂ} (hk : 0 < k) (hT : (matrix_linear_nonempty_lem_12 φ T).ncard = k) :
    matrixMatrixDef_4 φ b T ≠ 0 := by
  obtain ⟨w, hw, hr⟩ := inj_eq_of_ncard_lem hk hT
  rw [matrix_det_eq_of_inj_lem_2 hw hr]
  exact pow_ne_zero _ (hb.det_ne_zero_of_fin_place_matrix_lem hw fun i => hr ▸ mem_range_self i)

theorem matrix_det_prod_eq_lem_72 {v : Fin k → A} {y : A} {N : Matrix (Fin k) (Fin k) ℂ[X]} {q : Fin k → ℂ[X]}
    (core_arithmetic_eq_lem_15176 : ∀ a, v a = ∑ a', aeval φ (N a a') * b a') (hy : y = ∑ a', aeval φ (q a') * b a') :
    aeval φ N.det * y = ∑ i, aeval φ (N.updateRow i q).det * v i := by
  have h1 : ∀ a', N.det * q a' = ∑ i, (N.updateRow i q).det * N i a' := fun a' => by
    have h := congrFun (Matrix.mulVec_cramer N.transpose q) a'
    rw [Matrix.det_transpose, Pi.smul_apply, smul_eq_mul] at h
    rw [← h]
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.cramer_transpose_apply, mul_comm]
  simp only [core_arithmetic_eq_lem_15176, hy, Finset.mul_sum, ← mul_assoc, ← map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [h1, map_sum, Finset.sum_mul]

theorem matrix_linear_exists_lem_1396 {s : Set (A →ₐ[ℂ] ℂ)} (hs : s.Finite) {x : A →ₐ[ℂ] ℂ} (hx : x ∉ s) :
    ∃ y, x y = 1 ∧ ∀ x' ∈ s, x' y = 0 := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨1, map_one x, fun _ h => h.elim⟩
  | @insert x₁ s _ _ ih =>
    obtain ⟨y, hy, hy'⟩ := ih fun h => hx (mem_insert_of_mem _ h)
    obtain ⟨z, hz⟩ := DFunLike.ne_iff.1 fun h : x = x₁ => hx (h ▸ mem_insert _ _)
    refine ⟨y * (algebraMap ℂ A (x z - x₁ z)⁻¹ * (z - algebraMap ℂ A (x₁ z))), ?_, ?_⟩
    · simp [hy, inv_mul_cancel₀ (sub_ne_zero.2 hz)]
    · rintro x' (rfl | h)
      · simp
      · simp [hy' x' h]

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
