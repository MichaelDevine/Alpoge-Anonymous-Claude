module

public import Proofs.MatrixLinear.CoreArithmeticEntriesNsValMatrixLinearMem
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure1588
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDegNatDeg

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
open ConvexMeasureNs2026
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]
variable (K) in
def IsCoreArithmeticEqPred10 (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (matrix_linear_eq_of_mvpoly_poly_lem_274 (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem matrix_coeff_eq_zero_of_sum_lem (e : ℕ) (x : Fin e → W) : IsCoreArithmeticEqPred10 K e x = ∑ i : Fin e, matrix_linear_eq_of_mvpoly_poly_lem_274 (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp only [IsCoreArithmeticEqPred10, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, mk_apply]

theorem sum_eq_of_matrix_coeff_lem {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    IsCoreArithmeticEqPred10 K e (arithmeticAction W t x) = ∑ j, matrix_linear_eq_of_mvpoly_poly_lem_274 (f j) ⊗ₜ x j := by
  simp only [matrix_coeff_eq_zero_of_sum_lem, matrix_sum_iff_lem_12, tmul_sum, ← smul_tmul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hj | hj
  · rw [← sum_tmul]
    congr 1
    conv_rhs => rw [← (f j).sum_C_mul_X_pow_eq, ← sum_fin _ (by simp) hj, map_sum]
    exact Finset.sum_congr rfl fun r _ => by rw [map_mul, RatFunc.algebraMap_C, RatFunc.smul_eq_C_mul]
  · simp [hj]

theorem matrix_linear_eq_of_nat_deg_lem_20 {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    IsCoreArithmeticEqPred10 K e' (arithmeticAction W (matrixCoeffDef_6 q e e') x) = matrix_linear_eq_of_mvpoly_poly_lem_274 q • IsCoreArithmeticEqPred10 K e x := by
  rw [sum_eq_of_matrix_coeff_lem (fun i : Fin e => q * X ^ (i : ℕ)) (matrixCoeffDef_6 q e e') (fun _ _ => rfl) x
    fun j => .inl (CoreArithmeticNs112.deg_lt_of_nat_deg_lem le_rfl (CoreArithmeticNs112.matrix_deg_nat_deg_le_lem j.2) h), matrix_coeff_eq_zero_of_sum_lem, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem matrix_linear_prop_of_sum_lem_42 (c : K) (e : ℕ) (u : Fin e → W) :
    IsCoreArithmeticEqPred10 K e (arithmeticAction W (matrixDef_736 (matrixDef_26 (c : OnePoint K)) e) u) = ∑ j : Fin e, matrix_linear_eq_of_mvpoly_poly_lem_274 ((X - C c) ^ (j : ℕ)) ⊗ₜ u j := by
  refine sum_eq_of_matrix_coeff_lem _ _ (fun r j => ?_) u fun j => .inl (CoreArithmeticNs112.deg_nat_deg_ne_zero_lem (by simp [natDegree_pow]))
  simp [matrixDef_736, matrixMatrixDef_274, matrixDef_26, sub_eq_add_neg]

theorem submodule_nat_deg_exists_lem (c : K) (e : ℕ) (x : Fin e → W) : MatrixLinearNs1646 c (IsCoreArithmeticEqPred10 K e x) (arithmeticAction W (matrixDef_770 (c, 1) e) x ()) := by
  rw [matrix_coeff_eq_zero_of_sum_lem, matrix_sum_iff_lem_12]
  exact sum_mem_lem_466 _ fun i _ => by simpa [matrixDef_770] using matrix_linear_eq_lem_13282 c (X ^ (i : ℕ)) (x i)

theorem matrix_linear_eq_of_submodule_nat_deg_lem {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (matrix_linear_eq_of_mvpoly_poly_lem_274 q)⁻¹) • IsCoreArithmeticEqPred10 K e' y ∈ cont_eventually_lem_24 OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, IsCoreArithmeticEqPred10 K e x = IsCoreArithmeticEqPred10 K e' y := by
  refine ⟨arithmeticAction W (matrixCoeffDef_6 (1 : K[X]) e' e) y, ?_⟩
  rw [sum_eq_of_matrix_coeff_lem (fun j : Fin e' => (X : K[X]) ^ (j : ℕ)) (matrixCoeffDef_6 1 e' e) (fun _ _ => by simp [matrixCoeffDef_6]) y, matrix_coeff_eq_zero_of_sum_lem]
  intro j
  refine (lt_or_ge (j : ℕ) e).imp CoreArithmeticNs112.matrix_deg_nat_deg_le_lem fun hj => (Module.forall_dual_apply_eq_zero_iff K _).1 fun φ => ?_
  have hφ := matrix_linear_mem_of_submodule_matrix_lem_6 φ h
  rw [map_smul, matrix_coeff_eq_zero_of_sum_lem, sum_eq_lem_472, smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv] at hφ
  set p := ∑ i : Fin e', φ (y i) • (X ^ (i : ℕ) : K[X]) with hp
  have hc : p.coeff j = φ (y j) := by simp [hp, finsetSum_coeff, coeff_X_pow, Fin.val_inj]
  rw [← hc]
  rcases eq_or_ne p 0 with h₀ | h₀
  · simp [h₀]
  · have := (nat_deg_iff_lem_18 c h₀ hq).1 hφ
    exact coeff_eq_zero_of_natDegree_lt (by omega)
end Module

variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1988 M}

def MatrixLinearModuleNs (a : ConvexMeasureNs1988 M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = IsCoreArithmeticEqPred10 K e y

theorem MatrixLinearModuleNs.matrix_linear_prop_lem_24 (h : a.ConvexMeasureNs82) {w w'} (hw : MatrixLinearModuleNs a w) (hw' : MatrixLinearModuleNs a w') (q q' : K[X]) :
    MatrixLinearModuleNs a (matrix_linear_eq_of_mvpoly_poly_lem_274 q • w + matrix_linear_eq_of_mvpoly_poly_lem_274 q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have he : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have matrix_linear_eq_zero_lem_1192 : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  exact ⟨_, _, add_mem (CoreArithmeticNs112.matrix_linear_le_of_nat_deg_lem_4 h he ⟨y, hy, rfl⟩) (CoreArithmeticNs112.matrix_linear_le_of_nat_deg_lem_4 h matrix_linear_eq_zero_lem_1192 ⟨y', hy', rfl⟩),
    by rw [map_add, matrix_linear_eq_of_nat_deg_lem_20 he, matrix_linear_eq_of_nat_deg_lem_20 matrix_linear_eq_zero_lem_1192]⟩

theorem MatrixLinearModuleNs.matrix_linear_prop_of_submodule_lem_24 (h : a.IsSaturated) {c : K} {w} (hw : w ∈ cont_eventually_lem_24 (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : MatrixLinearModuleNs a (threeSiteGhzOrWittVar c • w)) : MatrixLinearModuleNs a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have inj : ∀ {u u' : RatFunc K ⊗[K] M.W}, threeSiteGhzOrWittVar c • u = threeSiteGhzOrWittVar c • u' → u = u' := fun h =>
    smul_right_injective _ (core_arithmetic_ne_zero_lem_172 c) h
  cases e with
  | zero => exact ⟨0, y, hy, inj (by simp [he, matrix_coeff_eq_zero_of_sum_lem])⟩
  | succ e =>
    have h₀ : arithmeticAction M.W (matrixDef_770 (c, 1) (e + 1)) y () = 0 := (he ▸ submodule_nat_deg_exists_lem c _ y).convex_measure_mem_lem_14 (matrix_linear_eq_of_submodule_lem_116 hw)
    have hk : y ∈ (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (matrixDef_770 (c, 1) (e + 1)) ⊥).1 := funext fun _ => h₀
    rw [matrix_linear_prop_lem_1500 (by simp)] at hk
    obtain ⟨y', -, rfl⟩ := hk
    refine ⟨e, y', by rw [← h 1 (-c) e (by simp)]; exact hy, inj ?_⟩
    rw [he, matrix_coeff_eq_lem_4, matrix_linear_eq_of_nat_deg_lem_20 (Nat.add_le_add_left natDegree_linear_le e), ← core_arithmetic_ne_zero_lem_144]
    simp [sub_eq_add_neg]

theorem MatrixLinearModuleNs.matrix_linear_prop_of_matrix_det_lem_2 [IsAlgClosed K] (h : a.IsSaturated) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ cont_eventually_lem_24 (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : MatrixLinearModuleNs a (matrix_linear_eq_of_mvpoly_poly_lem_274 q • w)) :
    MatrixLinearModuleNs a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨r, rfl⟩ := natDegree_eq_zero.1 hn
    have := h'.matrix_linear_prop_lem_24 h.mul h' (C r⁻¹) 0
    rwa [map_zero, zero_smul, add_zero, smul_smul, ← map_mul, ← C_mul, inv_mul_cancel₀ (C_ne_zero.1 hq), C_1, map_one,
      one_smul] at this
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (degree_ne_of_natDegree_ne (n := 0) (by omega))
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    rw [map_mul, core_arithmetic_ne_zero_lem_144, mul_smul] at h'
    refine ih hq' (fun c' hc' => hw c' (by simp [hc'])) (h'.matrix_linear_prop_of_submodule_lem_24 h (matrix_linear_mem_of_submodule_lem_194 (core_arithmetic_mem_lem_1258 c q') (hw c hc))) ?_
    rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn
    omega

def clear (h : a.ConvexMeasureNs82) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ MatrixLinearModuleNs a (matrix_linear_eq_of_mvpoly_poly_lem_274 q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by rw [smul_zero, map_zero]⟩
  add_mem' := by
    rintro w w' ⟨q, hq, hw⟩ ⟨q', hq', hw'⟩
    refine ⟨q * q', mul_ne_zero hq hq', ?_⟩
    convert hw.matrix_linear_prop_lem_24 h hw' q' q using 1
    simp only [smul_add, smul_smul, map_mul, mul_comm]
  smul_mem' := by
    rintro r w ⟨q, hq, hw⟩
    refine ⟨q * r.denom, mul_ne_zero hq r.denom_ne_zero, ?_⟩
    convert hw.matrix_linear_prop_lem_24 h hw r.num 0 using 1
    simp only [smul_smul, map_mul, map_zero, zero_mul, zero_smul, add_zero, ← core_arithmetic_eq_lem_13288 r]
    congr 1; ring

theorem core_arithmetic_exists_lem_738 [IsAlgClosed K] {w : RatFunc K ⊗[K] M.W}
    (hw : ∀ c : K, w ∈ cont_eventually_lem_24 (c : OnePoint K) (⊤ : Submodule K M.W)) : ∃ e y, w = IsCoreArithmeticEqPred10 K e y := by
  have hs : ConvexMeasureNs1988.IsSaturated (M := M) fun _ => ⊤ := fun _ _ _ _ => CoreArithmeticNs170.Sub.matrix_mem_lem _
  have : w ∈ clear hs.mul := by
    clear hw
    induction w with
    | add _ _ h h' => exact add_mem h h'
    | tmul r x =>
      have : (1 : RatFunc K) ⊗ₜ[K] x ∈ clear hs.mul := ⟨1, one_ne_zero, 1, fun _ => x, trivial, by simp [matrix_coeff_eq_zero_of_sum_lem]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r this
  obtain ⟨q, hq, h⟩ := this
  obtain ⟨e, y, -, h⟩ := h.matrix_linear_prop_of_matrix_det_lem_2 hs hq fun c _ => hw c
  exact ⟨e, y, h⟩

def linearRecurrenceDef (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem matrix_linear_iff_lem_1232 {A : M.Sub Unit} {x : M.W} : x ∈ linearRecurrenceDef A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem matrix_linear_le_lem_818 {A B : M.Sub Unit} (h : A ≤ B) : linearRecurrenceDef A ≤ linearRecurrenceDef B := Submodule.comap_mono h
theorem matrix_linear_iff_lem_1138 {A B : M.Sub Unit} (h : ∀ x ∈ linearRecurrenceDef A, x ∈ linearRecurrenceDef B) : A ≤ B := fun x hx => h (x ()) hx

theorem prod_iff_lem [IsAlgClosed K] (𝔟 : MatrixLinearNs1896 M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : MatrixLinearNs1646 s w x) :
    x ∈ linearRecurrenceDef (𝔟.convex_measure_eq_lem_120 (s, 1)) := by
  obtain ⟨q, hq, h⟩ := hw
  obtain ⟨q', e', hq'⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  rw [e', map_mul, mul_smul] at h
  have core_arithmetic_eq_lem_15176 := matrix_linear_eq_lem_2656 q' hx
  obtain ⟨e, y, hy, he⟩ := h.matrix_linear_prop_of_matrix_det_lem_2 𝔟.sat (pow_ne_zero _ (X_sub_C_ne_zero s)) fun c hc => by
    obtain rfl : c = s := by
      rw [eval_pow] at hc
      simpa [sub_eq_zero] using pow_eq_zero_iff'.1 hc |>.1
    exact submodule_mem_lem_264 core_arithmetic_eq_lem_15176
  have hy' : arithmeticAction M.W (matrixDef_770 (s, 1) e) y () ∈ linearRecurrenceDef (𝔟.convex_measure_eq_lem_120 (s, 1)) :=
    matrix_linear_le_lem_818 (le_iSup (fun e => (𝔟.b e).map (matrixDef_770 (s, 1) e)) e) ⟨y, hy, rfl⟩
  rw [he] at core_arithmetic_eq_lem_15176
  rw [← core_arithmetic_eq_lem_15176.convex_measure_mem_lem_14 (submodule_nat_deg_exists_lem s e y)] at hy'
  exact (Submodule.smul_mem_iff _ fun h₀ => hq' (dvd_iff_isRoot.2 h₀)).1 hy'

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
