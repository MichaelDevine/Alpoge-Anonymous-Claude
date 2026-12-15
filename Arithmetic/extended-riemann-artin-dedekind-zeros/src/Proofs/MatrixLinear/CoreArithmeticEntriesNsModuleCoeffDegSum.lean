module
public import Proofs.MatrixLinear.CoreArithmeticEntriesNsValMatrixLinearMemPart2
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart4
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDegNatDeg

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
open ConvexMeasureNs2026
variable {K : Type} [Field K]

section Module
variable {W : Type} [AddCommGroup W] [Module K W]

private theorem coeff_deg_sum_lt_lem_6 (c : K) (p : K[X]) : c • matrix_linear_eq_of_mvpoly_poly_lem_274 p = matrix_linear_eq_of_mvpoly_poly_lem_274 (c • p) :=
  (map_smul (IsScalarTower.toAlgHom K K[X] (RatFunc K)) c p).symm
private theorem sum_mem_lem_332 {f : K[X]} {e : ℕ} (hf : f.degree < e) :
    ∑ r : Fin e, f.coeff r • matrix_linear_eq_of_mvpoly_poly_lem_274 (X ^ (r : ℕ)) = matrix_linear_eq_of_mvpoly_poly_lem_274 f := by
  rw [sum_fin (fun i a => a • matrix_linear_eq_of_mvpoly_poly_lem_274 (X ^ i)) (by simp) hf, Polynomial.sum]
  simp only [coeff_deg_sum_lt_lem_6, smul_X_eq_monomial, ← map_sum]
  exact congrArg matrix_linear_eq_of_mvpoly_poly_lem_274 (sum_monomial_eq f)
variable (K) in
def IsCoreArithmeticEqPred10 (e : ℕ) : (Fin e → W) →ₗ[K] RatFunc K ⊗[K] W :=
  ∑ i : Fin e, TensorProduct.mk K (RatFunc K) W (matrix_linear_eq_of_mvpoly_poly_lem_274 (X ^ (i : ℕ))) ∘ₗ LinearMap.proj i
theorem matrix_coeff_eq_zero_of_sum_lem (e : ℕ) (x : Fin e → W) : IsCoreArithmeticEqPred10 K e x = ∑ i : Fin e, matrix_linear_eq_of_mvpoly_poly_lem_274 (X ^ (i : ℕ) : K[X]) ⊗ₜ x i := by
  simp [IsCoreArithmeticEqPred10]

theorem sum_eq_of_matrix_coeff_lem {J : Type} [Fintype J] {e : ℕ} (f : J → K[X]) (t : Matrix (Fin e) J K)
    (ht : ∀ r j, t r j = (f j).coeff r) (x : J → W) (h : ∀ j, (f j).degree < e ∨ x j = 0) :
    IsCoreArithmeticEqPred10 K e (arithmeticAction W t x) = ∑ j, matrix_linear_eq_of_mvpoly_poly_lem_274 (f j) ⊗ₜ x j := by
  simp only [matrix_coeff_eq_zero_of_sum_lem, matrix_sum_iff_lem_12, tmul_sum, tmul_smul, ht]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases h j with hd | h0
  · simp only [smul_tmul', ← sum_tmul, sum_mem_lem_332 hd]
  · simp [h0]

theorem matrix_linear_eq_of_nat_deg_lem_20 {q : K[X]} {e e' : ℕ} (h : e + q.natDegree ≤ e') (x : Fin e → W) :
    IsCoreArithmeticEqPred10 K e' (arithmeticAction W (matrixCoeffDef_6 q e e') x) = matrix_linear_eq_of_mvpoly_poly_lem_274 q • IsCoreArithmeticEqPred10 K e x := by
  rw [sum_eq_of_matrix_coeff_lem (fun j : Fin e => q * X ^ (j : ℕ)) (matrixCoeffDef_6 q e e') (fun _ _ => rfl) x
    fun j => Or.inl (CoreArithmeticNs112.deg_lt_of_nat_deg_lem le_rfl (CoreArithmeticNs112.matrix_deg_nat_deg_le_lem j.2) h), matrix_coeff_eq_zero_of_sum_lem, Finset.smul_sum]
  simp only [map_mul, smul_tmul', smul_eq_mul]

theorem matrix_linear_prop_of_sum_lem_42 (c : K) (e : ℕ) (u : Fin e → W) :
    IsCoreArithmeticEqPred10 K e (arithmeticAction W (matrixDef_736 (matrixDef_26 (c : OnePoint K)) e) u) = ∑ j : Fin e, matrix_linear_eq_of_mvpoly_poly_lem_274 ((X - C c) ^ (j : ℕ)) ⊗ₜ u j :=
  sum_eq_of_matrix_coeff_lem _ _ (fun r j => by simp [matrixDef_736, matrixDef_26, matrixMatrixDef_274, sub_eq_add_neg]) u
    fun j => Or.inl (CoreArithmeticNs112.deg_nat_deg_ne_zero_lem (by simp))

theorem submodule_nat_deg_exists_lem (c : K) (e : ℕ) (x : Fin e → W) : MatrixLinearNs1646 c (IsCoreArithmeticEqPred10 K e x) (arithmeticAction W (matrixDef_770 (c, 1) e) x ()) := by
  rw [matrix_coeff_eq_zero_of_sum_lem, matrix_sum_iff_lem_12]
  exact sum_mem_lem_466 _ fun i _ => by simpa [matrixDef_770] using matrix_linear_eq_lem_13282 c (X ^ (i : ℕ)) (x i)

theorem matrix_linear_eq_of_submodule_nat_deg_lem {e' : ℕ} (y : Fin e' → W) {q : K[X]} (hq : q ≠ 0) {c : ℤ} {e : ℕ}
    (he : (q.natDegree : ℤ) < c + e)
    (h : (RatFunc.X ^ c * (matrix_linear_eq_of_mvpoly_poly_lem_274 q)⁻¹) • IsCoreArithmeticEqPred10 K e' y ∈ cont_eventually_lem_24 OnePoint.infty (⊤ : Submodule K W)) :
    ∃ x : Fin e → W, IsCoreArithmeticEqPred10 K e x = IsCoreArithmeticEqPred10 K e' y := by
  have hy : ∀ i : Fin e', e ≤ (i : ℕ) → y i = 0 := fun i hi => by
    refine (Module.forall_dual_apply_eq_zero_iff K (y i)).1 fun φ => ?_
    have hc : (∑ j : Fin e', φ (y j) • (X : K[X]) ^ (j : ℕ)).coeff i = φ (y i) := by
      simp [finsetSum_coeff, coeff_X_pow, Fin.val_inj]
    rcases eq_or_ne (∑ j : Fin e', φ (y j) • (X : K[X]) ^ (j : ℕ)) 0 with h0 | h0
    · rw [← hc, h0, coeff_zero]
    have hm := matrix_linear_mem_of_submodule_matrix_lem_6 φ h
    rw [LinearMap.map_smul, matrix_coeff_eq_zero_of_sum_lem, sum_eq_lem_472, smul_eq_mul, mul_assoc, ← div_eq_inv_mul,
      nat_deg_iff_lem_18 c h0 hq] at hm
    exact hc ▸ coeff_eq_zero_of_natDegree_lt (by omega)
  refine ⟨arithmeticAction W (ConvexMeasureNs2026.trunc K e e') y, ?_⟩
  rw [sum_eq_of_matrix_coeff_lem (fun j : Fin e' => X ^ (j : ℕ)) (ConvexMeasureNs2026.trunc K e e') (fun r j => (coeff_X_pow _ _).symm) y
    fun j => (lt_or_ge (j : ℕ) e).imp CoreArithmeticNs112.matrix_deg_nat_deg_le_lem (hy j), matrix_coeff_eq_zero_of_sum_lem]
end Module

variable {M : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1988 M}

def MatrixLinearModuleNs (a : ConvexMeasureNs1988 M) (w : RatFunc K ⊗[K] M.W) : Prop := ∃ e, ∃ y ∈ (a e).1, w = IsCoreArithmeticEqPred10 K e y

theorem MatrixLinearModuleNs.matrix_linear_prop_lem_24 (h : a.ConvexMeasureNs82) {w w'} (hw : MatrixLinearModuleNs a w) (hw' : MatrixLinearModuleNs a w') (q q' : K[X]) :
    MatrixLinearModuleNs a (matrix_linear_eq_of_mvpoly_poly_lem_274 q • w + matrix_linear_eq_of_mvpoly_poly_lem_274 q' • w') := by
  obtain ⟨e, y, hy, rfl⟩ := hw
  obtain ⟨e', y', hy', rfl⟩ := hw'
  have h1 : e + q.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  have h2 : e' + q'.natDegree ≤ e + q.natDegree + (e' + q'.natDegree) := by omega
  refine ⟨_, _, add_mem (CoreArithmeticNs112.matrix_linear_le_of_nat_deg_lem_4 h h1 (Submodule.mem_map_of_mem hy))
    (CoreArithmeticNs112.matrix_linear_le_of_nat_deg_lem_4 h h2 (Submodule.mem_map_of_mem hy')), ?_⟩
  rw [map_add, matrix_linear_eq_of_nat_deg_lem_20 h1, matrix_linear_eq_of_nat_deg_lem_20 h2]

theorem MatrixLinearModuleNs.matrix_linear_prop_of_submodule_lem_24 (h : a.IsSaturated) {c : K} {w} (hw : w ∈ cont_eventually_lem_24 (c : OnePoint K) (⊤ : Submodule K M.W))
    (h' : MatrixLinearModuleNs a (threeSiteGhzOrWittVar c • w)) : MatrixLinearModuleNs a w := by
  obtain ⟨e, y, hy, he⟩ := h'
  have h0 : arithmeticAction M.W (matrixDef_770 (c, 1) e) y = 0 := by
    funext u; cases u
    exact ((he ▸ matrix_linear_eq_of_submodule_lem_116 hw).convex_measure_mem_lem_14 (submodule_nat_deg_exists_lem c e y)).symm
  cases e with
  | zero =>
    refine ⟨0, y, hy, smul_right_injective _ (core_arithmetic_ne_zero_lem_172 c) ?_⟩
    simp [he, matrix_coeff_eq_zero_of_sum_lem]
  | succ e =>
    have hk : y ∈ (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (matrixDef_770 (c, 1) (e + 1)) ⊥).1 :=
      Submodule.mem_comap.2 ((Submodule.mem_bot K).2 h0)
    rw [matrix_linear_prop_lem_1500 (by simp) e] at hk
    obtain ⟨z, -, hz⟩ := hk
    dsimp only at hz
    have hl : (C 1 * X + C (-c) : K[X]) = X - C c := by simp [sub_eq_add_neg]
    refine ⟨e, z, ?_, ?_⟩
    · rw [← h 1 (-c) e (by simp)]
      exact Submodule.mem_comap.2 (hz ▸ hy)
    · refine smul_right_injective _ (core_arithmetic_ne_zero_lem_172 c) ?_
      show threeSiteGhzOrWittVar c • w = threeSiteGhzOrWittVar c • IsCoreArithmeticEqPred10 K e z
      rw [he, ← hz, matrix_coeff_eq_lem_4, matrix_linear_eq_of_nat_deg_lem_20 (by have := natDegree_linear_le (a := (1 : K)) (b := -c); omega), hl,
        core_arithmetic_ne_zero_lem_144]

theorem MatrixLinearModuleNs.matrix_linear_prop_of_matrix_det_lem_2 [IsAlgClosed K] (h : a.IsSaturated) {q : K[X]} (hq : q ≠ 0) {w}
    (hw : ∀ c, q.eval c = 0 → w ∈ cont_eventually_lem_24 (c : OnePoint K) (⊤ : Submodule K M.W)) (h' : MatrixLinearModuleNs a (matrix_linear_eq_of_mvpoly_poly_lem_274 q • w)) :
    MatrixLinearModuleNs a w := by
  induction hn : q.natDegree generalizing q with
  | zero =>
    obtain ⟨d, rfl⟩ := natDegree_eq_zero.1 hn
    have hd : d ≠ 0 := by rintro rfl; exact hq C_0
    obtain ⟨e, y, hy, he⟩ := h'
    refine ⟨e, d⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩
    rw [map_smul, ← he, ← mul_one (C d), ← smul_eq_C_mul, ← coeff_deg_sum_lt_lem_6, map_one, smul_assoc, one_smul, smul_smul,
      inv_mul_cancel₀ hd, one_smul]
  | succ n ih =>
    obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q (by rw [degree_eq_natDegree hq, hn]; exact_mod_cast n.succ_ne_zero)
    obtain ⟨q', rfl⟩ := dvd_iff_isRoot.2 hc
    have hq' : q' ≠ 0 := right_ne_zero_of_mul hq
    refine ih hq' (fun c' hc' => hw c' (by simp [hc']))
      (MatrixLinearModuleNs.matrix_linear_prop_of_submodule_lem_24 h (matrix_linear_mem_of_submodule_lem_194 (core_arithmetic_mem_lem_1258 c q') (hw c (by simp))) ?_) ?_
    · rwa [smul_smul, ← core_arithmetic_ne_zero_lem_144, ← map_mul]
    · rw [natDegree_mul (X_sub_C_ne_zero c) hq', natDegree_X_sub_C] at hn; omega

private theorem MatrixLinearModuleNs.matrix_linear_prop_of_submodule_lem_88 (h : a.IsSaturated) {c : K} {w} (hw : w ∈ cont_eventually_lem_24 (c : OnePoint K) (⊤ : Submodule K M.W))
    (q : K[X]) (k : ℕ) (h' : MatrixLinearModuleNs a (matrix_linear_eq_of_mvpoly_poly_lem_274 ((X - C c) ^ k * q) • w)) : MatrixLinearModuleNs a (matrix_linear_eq_of_mvpoly_poly_lem_274 q • w) := by
  induction k with
  | zero => simpa using h'
  | succ k ih =>
    refine ih (MatrixLinearModuleNs.matrix_linear_prop_of_submodule_lem_24 h (matrix_linear_mem_of_submodule_lem_194 (core_arithmetic_mem_lem_1258 c _) hw) ?_)
    rwa [smul_smul, ← core_arithmetic_ne_zero_lem_144, ← map_mul, ← mul_assoc, ← pow_succ']

def clear (h : a.ConvexMeasureNs82) : Submodule (RatFunc K) (RatFunc K ⊗[K] M.W) where
  carrier := {w | ∃ q : K[X], q ≠ 0 ∧ MatrixLinearModuleNs a (matrix_linear_eq_of_mvpoly_poly_lem_274 q • w)}
  zero_mem' := ⟨1, one_ne_zero, 0, 0, zero_mem _, by simp [matrix_coeff_eq_zero_of_sum_lem]⟩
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
  have hc : ∀ u, u ∈ clear (MatrixLinearNs1896.const (⊤ : M.Sub Unit)).sat.mul := fun u => by
    induction u with
    | tmul r x =>
      have h1 : (1 : RatFunc K) ⊗ₜ x ∈ clear (MatrixLinearNs1896.const (⊤ : M.Sub Unit)).sat.mul :=
        ⟨1, one_ne_zero, 1, fun _ => x, by rw [MatrixLinearNs1896.convex_measure_eq_lem_7372]; exact Submodule.mem_top, by simp [matrix_coeff_eq_zero_of_sum_lem]⟩
      simpa [smul_tmul'] using Submodule.smul_mem _ r h1
    | add u v hu core_arithmetic_eq_lem_15176 => exact add_mem hu core_arithmetic_eq_lem_15176
  obtain ⟨q, hq, hI⟩ := hc w
  exact (MatrixLinearModuleNs.matrix_linear_prop_of_matrix_det_lem_2 (MatrixLinearNs1896.const (⊤ : M.Sub Unit)).sat hq (fun c _ => hw c) hI).imp fun e ⟨y, _, he⟩ => ⟨y, he⟩

def linearRecurrenceDef (A : M.Sub Unit) : Submodule K M.W := A.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem matrix_linear_iff_lem_1232 {A : M.Sub Unit} {x : M.W} : x ∈ linearRecurrenceDef A ↔ (fun _ => x) ∈ A.1 := Iff.rfl
theorem matrix_linear_le_lem_818 {A B : M.Sub Unit} (h : A ≤ B) : linearRecurrenceDef A ≤ linearRecurrenceDef B := fun _ hx => (show A.1 ≤ B.1 from h) hx
theorem matrix_linear_iff_lem_1138 {A B : M.Sub Unit} (h : ∀ x ∈ linearRecurrenceDef A, x ∈ linearRecurrenceDef B) : A ≤ B :=
  show A.1 ≤ B.1 from fun y hy => matrix_linear_iff_lem_1232.1 (h (y ()) (matrix_linear_iff_lem_1232.2 hy))

theorem prod_iff_lem [IsAlgClosed K] (𝔟 : MatrixLinearNs1896 M) {s : K} {w} (hw : w ∈ clear 𝔟.sat.mul) {x : M.W} (hx : MatrixLinearNs1646 s w x) :
    x ∈ linearRecurrenceDef (𝔟.convex_measure_eq_lem_120 (s, 1)) := by
  obtain ⟨q, hq, hI⟩ := hw
  obtain ⟨q₀, hq₀, hnd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd q hq s
  have hs : q₀.eval s ≠ 0 := fun h0 => hnd (dvd_iff_isRoot.2 h0)
  obtain ⟨e, y, hy, he⟩ := MatrixLinearModuleNs.matrix_linear_prop_of_submodule_lem_88 𝔟.sat (submodule_mem_lem_264 hx) q₀ _ (hq₀ ▸ hI)
  have core_arithmetic_eq_lem_15176 := (he ▸ matrix_linear_eq_lem_2656 q₀ hx).convex_measure_mem_lem_14 (submodule_nat_deg_exists_lem s e y)
  refine matrix_linear_le_lem_818 (le_iSup (fun e => (𝔟.b e).map (matrixDef_770 (s, 1) e)) e)
    (matrix_linear_iff_lem_1232.2 ⟨(q₀.eval s)⁻¹ • y, Submodule.smul_mem _ _ hy, ?_⟩)
  funext u; cases u
  rw [map_smul, Pi.smul_apply, ← core_arithmetic_eq_lem_15176, smul_smul, inv_mul_cancel₀ hs, one_smul]

end PlacedTensorLiouville.MatrixLinearNs370.CoreArithmeticEntriesNs
