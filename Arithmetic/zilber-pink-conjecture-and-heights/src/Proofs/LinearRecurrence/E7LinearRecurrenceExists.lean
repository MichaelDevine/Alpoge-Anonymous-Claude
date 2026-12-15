import Mathlib
import Proofs.ArtinGalois.E7PrimeCoprimeLe
import Proofs.MatrixLinear.LMvpolyPolyCoeff

set_option autoImplicit false
noncomputable section
namespace PureShimura.E7
open Matrix PureShimura.PolynomialRingsNs606
open PureShimura.Lie (MatrixLinearNs34 matrix_linear_le_of_matrix_lem_2)

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K]

theorem linear_recurrence_exists_lem_14 (h : IsPolynomialRingsEqPred490 n K) (hfx : ⨆ i : ℤ, Module.End.eigenspace (ad L K h).mulVecLin (i : K) = ⊤) :
    ∃ (v : Module.Basis (Fin n) K (IsPolynomialRingsEqPred490 n K)) (w : Fin n → ℤ),
      ∀ b, v b ∈ Module.End.eigenspace (ad L K h).mulVecLin (w b : K) := by
  classical
  set S0 : Set (IsPolynomialRingsEqPred490 n K) := ⋃ i : ℤ, (Module.End.eigenspace (ad L K h).mulVecLin (i : K) : Set (IsPolynomialRingsEqPred490 n K)) with hS0
  obtain ⟨b, h_le_hyp_6578, h_mem_hyp_2074, hli⟩ := exists_linearIndependent K S0
  have htop : Submodule.span K S0 = ⊤ := by
    rw [hS0, ← Submodule.iSup_eq_span]; exact hfx
  have hle : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → IsPolynomialRingsEqPred490 n K)) := by
    rw [Subtype.range_coe, h_mem_hyp_2074, htop]
  let v0 := Module.Basis.mk hli hle
  let v := v0.reindex (v0.indexEquiv (Pi.basisFun K (Fin n)))
  have core_arithmetic_eq_lem_15176 : ∀ c, v c ∈ S0 := fun c => by
    simp only [v, Module.Basis.reindex_apply, v0, Module.Basis.mk_apply]
    exact h_le_hyp_6578 (Subtype.mem _)
  choose w hw using fun c => Set.mem_iUnion.1 (core_arithmetic_eq_lem_15176 c)
  exact ⟨v, w, hw⟩

theorem linear_recurrence_eq_lem_866 (c : K) (x : IsPolynomialRingsEqPred490 n K) : ad L K (c • x) = c • ad L K x := by
  rw [PureShimura.L.matrix_linear_eq_lem_13338, PureShimura.L.matrix_linear_eq_lem_13338, map_smul]

theorem linear_recurrence_eq_lem_918 (x y : IsPolynomialRingsEqPred490 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  rw [PureShimura.L.matrix_linear_eq_lem_13338, PureShimura.L.matrix_linear_eq_lem_13338, PureShimura.L.matrix_linear_eq_lem_13338, map_add]

theorem linear_recurrence_eq_lem_382 {α : Type} {p : Prop} [Decidable p] {x y : α} (h : p) : (if p then x else y) = x := by simp [h]
theorem linear_recurrence_eq_lem_280 {α : Type} {p : Prop} [Decidable p] {x y : α} (h : ¬ p) : (if p then x else y) = y := by simp [h]

def IsLinearRecurrenceEqZeroPred4 (w : Fin n → ℤ) (M : CoreArithmeticNs1920 n K) : Prop := ∀ a b, w a < w b → M a b = 0

def matrixDef_294 (w : Fin n → ℤ) (M : CoreArithmeticNs1920 n K) : CoreArithmeticNs1920 n K := Matrix.of fun a b => if w a = w b then M a b else 0

theorem linear_recurrence_prop_lem_162 {w : Fin n → ℤ} {M N : CoreArithmeticNs1920 n K} (hM : IsLinearRecurrenceEqZeroPred4 w M) (hN : IsLinearRecurrenceEqZeroPred4 w N) :
    IsLinearRecurrenceEqZeroPred4 w (M * N) := by
  intro a b hab
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge (w a) (w c) with h | h
  · rw [hM a c h, zero_mul]
  · rw [hN c b (lt_of_le_of_lt h hab), mul_zero]

theorem linear_recurrence_eq_lem_326 {w : Fin n → ℤ} {M N : CoreArithmeticNs1920 n K} (hM : IsLinearRecurrenceEqZeroPred4 w M) (hN : IsLinearRecurrenceEqZeroPred4 w N) :
    matrixDef_294 w (M * N) = matrixDef_294 w M * matrixDef_294 w N := by
  ext a b
  simp only [matrixDef_294, of_apply, mul_apply]
  by_cases hab : w a = w b
  · rw [linear_recurrence_eq_lem_382 hab]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy (w a) (w c) with h | h | h
    · rw [hM a c h, zero_mul, linear_recurrence_eq_lem_280 h.ne, zero_mul]
    · rw [linear_recurrence_eq_lem_382 h, linear_recurrence_eq_lem_382 (h.symm.trans hab)]
    · rw [hN c b (h.trans_eq hab), mul_zero, linear_recurrence_eq_lem_280 (h.trans_eq hab).ne, mul_zero]
  · rw [linear_recurrence_eq_lem_280 hab]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : w a = w c
    · by_cases h2 : w c = w b
      · exact absurd (h1.trans h2) hab
      · rw [linear_recurrence_eq_lem_280 h2, mul_zero]
    · rw [linear_recurrence_eq_lem_280 h1, zero_mul]

theorem matrix_lt_lem_64 (w : Fin n → ℤ) (M N : CoreArithmeticNs1920 n K) : matrixDef_294 w (M + N) = matrixDef_294 w M + matrixDef_294 w N := by
  ext a b; simp only [matrixDef_294, of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem matrix_eq_lem_2574 (w : Fin n → ℤ) (c : K) : matrixDef_294 w (c • (1 : CoreArithmeticNs1920 n K)) = c • 1 := by
  ext a b; simp only [matrixDef_294, of_apply, Matrix.smul_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

theorem linear_recurrence_ne_lem_6 (w : Fin n → ℤ) (c : K) : IsLinearRecurrenceEqZeroPred4 w (c • (1 : CoreArithmeticNs1920 n K)) := by
  intro a b hab
  have : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
  simp [Matrix.smul_apply, one_apply, this]

theorem linear_recurrence_eq_lem_904 {Q idealDef_250 : CoreArithmeticNs1920 n K} (hQ : Q * idealDef_250 = 1) (X Y : CoreArithmeticNs1920 n K) :
    idealDef_250 * (X * Y) * Q = (idealDef_250 * X * Q) * (idealDef_250 * Y * Q) := by
  calc idealDef_250 * (X * Y) * Q = idealDef_250 * X * (Q * idealDef_250) * Y * Q := by rw [hQ, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem linear_recurrence_eq_lem_266 {Q idealDef_250 : CoreArithmeticNs1920 n K} (hQ : Q * idealDef_250 = 1) (X : CoreArithmeticNs1920 n K) : Q * (idealDef_250 * X * Q) * idealDef_250 = X := by
  calc Q * (idealDef_250 * X * Q) * idealDef_250 = (Q * idealDef_250) * X * (Q * idealDef_250) := by simp only [mul_assoc]
    _ = X := by rw [hQ, one_mul, mul_one]

def submoduleDef_118 {Q idealDef_250 : CoreArithmeticNs1920 n K} (hQ : Q * idealDef_250 = 1) (hQ' : idealDef_250 * Q = 1) (w : Fin n → ℤ)
    (s : Submodule K (IsPolynomialRingsEqPred490 n K)) : Subalgebra K (CoreArithmeticNs1920 n K) where
  carrier := {X | IsLinearRecurrenceEqZeroPred4 w (idealDef_250 * X * Q) ∧ ∀ v ∈ s, (Q * matrixDef_294 w (idealDef_250 * X * Q) * idealDef_250) *ᵥ v ∈ s}
  mul_mem' := by
    intro X Y hX hY
    refine ⟨?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · rw [linear_recurrence_eq_lem_904 hQ]; exact linear_recurrence_prop_lem_162 hX.1 hY.1
    · rw [linear_recurrence_eq_lem_904 hQ, linear_recurrence_eq_lem_326 hX.1 hY.1]
      have e : Q * (matrixDef_294 w (idealDef_250 * X * Q) * matrixDef_294 w (idealDef_250 * Y * Q)) * idealDef_250 =
          (Q * matrixDef_294 w (idealDef_250 * X * Q) * idealDef_250) * (Q * matrixDef_294 w (idealDef_250 * Y * Q) * idealDef_250) := by
        calc _ = Q * matrixDef_294 w (idealDef_250 * X * Q) * (idealDef_250 * Q) * matrixDef_294 w (idealDef_250 * Y * Q) * idealDef_250 := by
                rw [hQ', mul_one]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
      rw [e, ← mulVec_mulVec]
      exact hX.2 _ (hY.2 v core_arithmetic_eq_lem_15176)
  add_mem' := by
    intro X Y hX hY
    have e : idealDef_250 * (X + Y) * Q = idealDef_250 * X * Q + idealDef_250 * Y * Q := by rw [mul_add, add_mul]
    refine ⟨?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · intro a b hab; rw [e, Matrix.add_apply, hX.1 a b hab, hY.1 a b hab, add_zero]
    · rw [e, matrix_lt_lem_64, mul_add, add_mul, add_mulVec]
      exact s.add_mem (hX.2 v core_arithmetic_eq_lem_15176) (hY.2 v core_arithmetic_eq_lem_15176)
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    have e : idealDef_250 * (c • (1 : CoreArithmeticNs1920 n K)) * Q = c • 1 := by
      rw [mul_smul_comm, mul_one, smul_mul_assoc, hQ']
    refine ⟨?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · rw [e]; exact linear_recurrence_ne_lem_6 w c
    · rw [e, matrix_eq_lem_2574, mul_smul_comm, mul_one, smul_mul_assoc, hQ, smul_mulVec, one_mulVec]
      exact s.smul_mem c core_arithmetic_eq_lem_15176

theorem linear_recurrence_eq_lem_968 {Q idealDef_250 : CoreArithmeticNs1920 n K} (hQ' : idealDef_250 * Q = 1) (A : CoreArithmeticNs1920 n K) (c : Fin n → K)
    (h : ∀ b, A *ᵥ (fun i => Q i b) = c b • fun i => Q i b) : idealDef_250 * A * Q = diagonal c := by
  have e : A * Q = Q * diagonal c := by
    ext i b
    have := congrFun (h b) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_apply, this, mul_diagonal, mul_comm]
  rw [mul_assoc, e, ← mul_assoc, hQ', one_mul]

theorem linear_recurrence_ne_zero_lem_2 [CharZero K] {Q idealDef_250 : CoreArithmeticNs1920 n K} (hQ : Q * idealDef_250 = 1) (w : Fin n → ℤ) (h : IsPolynomialRingsEqPred490 n K)
    (hD : idealDef_250 * ad L K h * Q = diagonal fun b => (w b : K)) (i : ℤ) (x : IsPolynomialRingsEqPred490 n K)
    (hx : ad L K h *ᵥ x = (i : K) • x) :
    ∀ a b, (idealDef_250 * ad L K x * Q) a b ≠ 0 → w a = w b + i := by
  have e := PureShimura.L.matrix_linear_eq_lem_4996 (L := L) h x
  rw [hx, linear_recurrence_eq_lem_866] at e
  have e' := congrArg (fun X => idealDef_250 * X * Q) e
  simp only [mul_sub, sub_mul, linear_recurrence_eq_lem_904 hQ, hD, smul_mul_assoc, mul_smul_comm] at e'
  intro a b coeff_ne_zero_of_val_lem
  by_contra hc
  apply coeff_ne_zero_of_val_lem
  have := congrFun (congrFun e' a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at this
  have h0 : ((w a - w b - i : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have h1 : ((w a - w b - i : ℤ) : K) * (idealDef_250 * ad L K x * Q) a b = 0 := by
    push_cast; linear_combination -this
  exact (mul_eq_zero.1 h1).resolve_left h0

end

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K]

def IsLinearRecurrenceEqPred224 (X : CoreArithmeticNs1920 n K) : Prop := ∀ x, X * ad L K x = ad L K (X *ᵥ x) * X

theorem linear_recurrence_eq_lem_292 {X Y : CoreArithmeticNs1920 n K} (hX : IsLinearRecurrenceEqPred224 L X) (hY : IsLinearRecurrenceEqPred224 L Y) : IsLinearRecurrenceEqPred224 L (X * Y) := by
  intro x
  rw [mul_assoc, hY x, ← mul_assoc, hX, mul_assoc, mulVec_mulVec]

theorem linear_recurrence_eq_lem_156 : IsLinearRecurrenceEqPred224 L (1 : CoreArithmeticNs1920 n K) := fun x => by rw [one_mul, one_mulVec, mul_one]

theorem abs_eq_lem_316 {X : CoreArithmeticNs1920 n K} (hX : IsLinearRecurrenceEqPred224 L X) (m : ℕ) : IsLinearRecurrenceEqPred224 L (X ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact linear_recurrence_eq_lem_156 L
  | succ m ih => rw [pow_succ]; exact linear_recurrence_eq_lem_292 L ih hX

theorem linear_recurrence_eq_lem_546 {X Y : CoreArithmeticNs1920 n K} (hX : IsLinearRecurrenceEqPred224 L X) (h1 : X * Y = 1) (h2 : Y * X = 1) : IsLinearRecurrenceEqPred224 L Y := by
  intro x
  have e : X *ᵥ (Y *ᵥ x) = x := by rw [mulVec_mulVec, h1, one_mulVec]
  calc Y * ad L K x = Y * (ad L K (X *ᵥ (Y *ᵥ x)) * X) * Y := by
          rw [e]; simp only [mul_assoc, h1, mul_one]
    _ = Y * (X * ad L K (Y *ᵥ x)) * Y := by rw [hX]
    _ = ad L K (Y *ᵥ x) * Y := by rw [← mul_assoc Y X, h2, one_mul]

theorem linear_recurrence_eq_lem_824 (v : Module.Basis (Fin n) K (IsPolynomialRingsEqPred490 n K)) :
    ∃ Q idealDef_250 : CoreArithmeticNs1920 n K, Q * idealDef_250 = 1 ∧ idealDef_250 * Q = 1 ∧ ∀ b, (fun i => Q i b) = v b :=
  ⟨(Pi.basisFun K (Fin n)).toMatrix v, v.toMatrix (Pi.basisFun K (Fin n)),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    fun b => by ext i; simp [Module.Basis.toMatrix_apply]⟩

theorem linear_recurrence_ne_zero_lem_14 {Q idealDef_250 : CoreArithmeticNs1920 n K} (hQ' : idealDef_250 * Q = 1) (D : CoreArithmeticNs1920 n K) : idealDef_250 * (Q * D * idealDef_250) * Q = D := by
  rw [show idealDef_250 * (Q * D * idealDef_250) * Q = (idealDef_250 * Q) * D * (idealDef_250 * Q) by simp only [mul_assoc], hQ', one_mul, mul_one]

theorem linear_recurrence_prop_lem_70 [CharZero K] (v : Module.Basis (Fin n) K (IsPolynomialRingsEqPred490 n K)) (w : Fin n → ℤ) (h : IsPolynomialRingsEqPred490 n K)
    (core_arithmetic_eq_lem_15176 : ∀ b, ad L K h *ᵥ v b = (w b : K) • v b) (t : K) (ht : t ≠ 0) (lm : CoreArithmeticNs1920 n K)
    (hlm : ∀ b, lm *ᵥ v b = (t ^ (w b)) • v b) : IsLinearRecurrenceEqPred224 L lm := by
  obtain ⟨Q, idealDef_250, hQ, hQ', hcol⟩ := linear_recurrence_eq_lem_824 v
  have hD : idealDef_250 * ad L K h * Q = diagonal fun b => (w b : K) :=
    linear_recurrence_eq_lem_968 hQ' _ _ fun b => by rw [hcol]; exact core_arithmetic_eq_lem_15176 b
  have hL : idealDef_250 * lm * Q = diagonal fun b => t ^ (w b) :=
    linear_recurrence_eq_lem_968 hQ' _ _ fun b => by rw [hcol]; exact hlm b
  have key : ∀ c, lm * ad L K (v c) = ad L K (lm *ᵥ v c) * lm := by
    intro c
    rw [hlm c, linear_recurrence_eq_lem_866, ← linear_recurrence_eq_lem_266 hQ (lm * ad L K (v c)), ← linear_recurrence_eq_lem_266 hQ ((t ^ w c • ad L K (v c)) * lm)]
    congr 2
    rw [linear_recurrence_eq_lem_904 hQ, linear_recurrence_eq_lem_904 hQ, hL]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    have IsPolyCoeffNatDegLePred6 := linear_recurrence_ne_zero_lem_2 L hQ w h hD (w c) (v c) (core_arithmetic_eq_lem_15176 c)
    ext a b
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases hM : (idealDef_250 * ad L K (v c) * Q) a b = 0
    · simp [hM]
    · rw [IsPolyCoeffNatDegLePred6 a b hM, zpow_add₀ ht]; ring
  let f : IsPolynomialRingsEqPred490 n K →ₗ[K] CoreArithmeticNs1920 n K := LinearMap.mulLeft K lm ∘ₗ PureShimura.L.matrixDef_478 L K -
    (LinearMap.mulRight K lm ∘ₗ PureShimura.L.matrixDef_478 L K) ∘ₗ lm.mulVecLin
  have hf : f = 0 := v.ext fun c => by
    simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, ← PureShimura.L.matrix_linear_eq_lem_13338, key c, sub_self, LinearMap.zero_apply]
  intro x
  have := LinearMap.congr_fun hf x
  simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, ← PureShimura.L.matrix_linear_eq_lem_13338, LinearMap.zero_apply] at this
  exact sub_eq_zero.1 this

end

section
open Filter Topology
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [NormedField K]

theorem sum_eq_of_cont_lem_4 (x : IsPolynomialRingsEqPred490 n K) : Continuous fun M : CoreArithmeticNs1920 n K => ad L K (M *ᵥ x) := by
  have e : ∀ v : IsPolynomialRingsEqPred490 n K, ad L K v = ∑ i, v i • (L.c i).map (Int.cast : ℤ → K) := fun v => rfl
  simp only [e]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).smul continuous_const

theorem linear_recurrence_prop_of_norm_lem_2 {Q idealDef_250 : CoreArithmeticNs1920 n K} (hQ : Q * idealDef_250 = 1) (hQ' : idealDef_250 * Q = 1) (w : Fin n → ℤ) (t : K) (ht : t ≠ 0)
    (core_arithmetic_eq_lem_1284 : ‖t‖ < 1) (lm : CoreArithmeticNs1920 n K) (hL : idealDef_250 * lm * Q = diagonal fun b => t ^ (w b)) (hlm : IsLinearRecurrenceEqPred224 L lm)
    (Y : CoreArithmeticNs1920 n K) (hY : IsLinearRecurrenceEqPred224 L Y) (mvpoly_poly_ideal_exists_lem_42 : IsLinearRecurrenceEqZeroPred4 w (idealDef_250 * Y * Q)) :
    IsLinearRecurrenceEqPred224 L (Q * matrixDef_294 w (idealDef_250 * Y * Q) * idealDef_250) := by
  set d : Fin n → K := fun b => t ^ (w b) with hd
  have core_arithmetic_exists_lem_828 : ∀ b, d b ≠ 0 := fun b => zpow_ne_zero _ ht
  let Λ : ℕ → CoreArithmeticNs1920 n K := fun m => Q * diagonal (fun b => (d b ^ m)⁻¹) * idealDef_250
  have h_step_hyp_52388 : lm = Q * diagonal d * idealDef_250 := by rw [← hL, linear_recurrence_eq_lem_266 hQ]
  have h_step_hyp_57016 : ∀ D1 D2 : Fin n → K, Q * diagonal D1 * idealDef_250 * (Q * diagonal D2 * idealDef_250) = Q * diagonal (D1 * D2) * idealDef_250 := by
    intro D1 D2
    rw [show Q * diagonal D1 * idealDef_250 * (Q * diagonal D2 * idealDef_250) = Q * (diagonal D1 * (idealDef_250 * Q) * diagonal D2) * idealDef_250 by
      simp only [mul_assoc], hQ', mul_one, diagonal_mul_diagonal]
    rfl
  have deriv_coeff_nat_deg_le_lem_6 : ∀ m : ℕ, lm ^ m = Q * diagonal (fun b => d b ^ m) * idealDef_250 := by
    intro m
    induction m with
    | zero => simp [hQ]
    | succ m ih =>
      rw [pow_succ, ih, h_step_hyp_52388, h_step_hyp_57016]
      have e : ((fun b => d b ^ m) * d) = fun b => d b ^ (m + 1) := by
        funext b; simp only [Pi.mul_apply, pow_succ]
      rw [e]
  have h1 : ∀ m, lm ^ m * Λ m = 1 := by
    intro m
    rw [deriv_coeff_nat_deg_le_lem_6, h_step_hyp_57016]
    have : ((fun b => d b ^ m) * fun b => (d b ^ m)⁻¹) = fun _ => (1 : K) := by
      funext b; exact mul_inv_cancel₀ (pow_ne_zero _ (core_arithmetic_exists_lem_828 b))
    rw [this, diagonal_one, mul_one, hQ]
  have h2 : ∀ m, Λ m * lm ^ m = 1 := by
    intro m
    rw [deriv_coeff_nat_deg_le_lem_6, h_step_hyp_57016]
    have : ((fun b => (d b ^ m)⁻¹) * fun b => d b ^ m) = fun _ => (1 : K) := by
      funext b; exact inv_mul_cancel₀ (pow_ne_zero _ (core_arithmetic_exists_lem_828 b))
    rw [this, diagonal_one, mul_one, hQ]
  have hX : ∀ m, IsLinearRecurrenceEqPred224 L (lm ^ m * Y * Λ m) := fun m =>
    linear_recurrence_eq_lem_292 L (linear_recurrence_eq_lem_292 L (abs_eq_lem_316 L hlm m) hY) (linear_recurrence_eq_lem_546 L (abs_eq_lem_316 L hlm m) (h1 m) (h2 m))
  have hpr : ∀ m, idealDef_250 * (lm ^ m * Y * Λ m) * Q =
      diagonal (fun b => d b ^ m) * (idealDef_250 * Y * Q) * diagonal (fun b => (d b ^ m)⁻¹) := by
    intro m
    rw [linear_recurrence_eq_lem_904 hQ, linear_recurrence_eq_lem_904 hQ, deriv_coeff_nat_deg_le_lem_6, linear_recurrence_ne_zero_lem_14 hQ']
    simp only [Λ]
    rw [linear_recurrence_ne_zero_lem_14 hQ']
  have hT : Tendsto (fun m => idealDef_250 * (lm ^ m * Y * Λ m) * Q) atTop (𝓝 (matrixDef_294 w (idealDef_250 * Y * Q))) := by
    simp only [hpr]
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    simp only [diagonal_mul, mul_diagonal, matrixDef_294, of_apply]
    rcases lt_trichotomy (w a) (w b) with hab | hab | hab
    · rw [linear_recurrence_eq_lem_280 hab.ne, mvpoly_poly_ideal_exists_lem_42 a b hab]
      simp only [mul_zero, zero_mul]
      exact tendsto_const_nhds
    · rw [linear_recurrence_eq_lem_382 hab]
      have e : ∀ m : ℕ, d a ^ m * (idealDef_250 * Y * Q) a b * (d b ^ m)⁻¹ = (idealDef_250 * Y * Q) a b := by
        intro m
        have : d a = d b := by simp only [hd, hab]
        rw [this, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (core_arithmetic_exists_lem_828 b)), one_mul]
      simp only [e]
      exact tendsto_const_nhds
    · rw [linear_recurrence_eq_lem_280 hab.ne']
      obtain ⟨k, hk⟩ : ∃ k : ℕ, w a = w b + ((k + 1 : ℕ) : ℤ) := ⟨(w a - w b - 1).toNat, by omega⟩
      have e : ∀ m : ℕ, d a ^ m * (idealDef_250 * Y * Q) a b * (d b ^ m)⁻¹ = (t ^ (k + 1)) ^ m * (idealDef_250 * Y * Q) a b := by
        intro m
        have : d a = d b * t ^ (k + 1) := by simp only [hd, hk, zpow_add₀ ht, zpow_natCast]
        rw [this, mul_pow]
        field_simp [pow_ne_zero m (core_arithmetic_exists_lem_828 b)]
      simp only [e]
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := t ^ (k + 1))
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) core_arithmetic_eq_lem_1284 (Nat.succ_ne_zero k))).mul_const ((idealDef_250 * Y * Q) a b)
      simpa using this
  have hc : Continuous fun M : CoreArithmeticNs1920 n K => Q * M * idealDef_250 :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hX' : Tendsto (fun m => lm ^ m * Y * Λ m) atTop (𝓝 (Q * matrixDef_294 w (idealDef_250 * Y * Q) * idealDef_250)) := by
    have := (hc.tendsto _).comp hT
    simpa only [Function.comp_def, linear_recurrence_eq_lem_266 hQ] using this
  intro x
  have hFc : Continuous fun M : CoreArithmeticNs1920 n K => M * ad L K x - ad L K (M *ᵥ x) * M :=
    (continuous_id.matrix_mul continuous_const).sub ((sum_eq_of_cont_lem_4 L x).matrix_mul continuous_id)
  have h_tendsto_hyp_38 := (hFc.tendsto _).comp hX'
  have h_tendsto_hyp_84 : Tendsto (fun m => (lm ^ m * Y * Λ m) * ad L K x - ad L K ((lm ^ m * Y * Λ m) *ᵥ x) * (lm ^ m * Y * Λ m))
      atTop (𝓝 0) := by
    simp only [fun m => sub_eq_zero.2 (hX m x)]
    exact tendsto_const_nhds
  exact sub_eq_zero.1 (tendsto_nhds_unique h_tendsto_hyp_38 h_tendsto_hyp_84)

end

section
variable {n : ℕ} {K : Type} [NormedField K]

theorem linear_recurrence_le_lem_68 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ (n : ℝ) * (a * b) :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ha hb)

theorem linear_recurrence_prop_lem_134 {a b : ℝ} {X Y : CoreArithmeticNs1920 n K} (ha : 0 ≤ a) (hX : ArtinGaloisNs2372 a X) (hY : ArtinGaloisNs2372 b Y) :
    ArtinGaloisNs2372 ((n : ℝ) * (a * b)) (X * Y) := by
  intro i j
  rw [mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖X i k * Y k j‖ ≤ ∑ _k : Fin n, a * b := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ha
    _ = (n : ℝ) * (a * b) := by simp

theorem matrix_le_lem_118 {a b : ℝ} {X Y : CoreArithmeticNs1920 n K} (hX : ArtinGaloisNs2372 a X) (hY : ArtinGaloisNs2372 b Y) : ArtinGaloisNs2372 (a + b) (X + Y) := fun i j => by
  rw [Matrix.add_apply]; exact (norm_add_le _ _).trans (add_le_add (hX i j) (hY i j))

theorem norm_sum_eq_lem_16 {a b : ℝ} {X : CoreArithmeticNs1920 n K} (hX : ArtinGaloisNs2372 a X) (hab : a ≤ b) : ArtinGaloisNs2372 b X := fun i j => (hX i j).trans hab

theorem norm_sum_eq_lem_10 (X : CoreArithmeticNs1920 n K) : ArtinGaloisNs2372 (∑ i, ∑ j, ‖X i j‖) X := fun i j =>
  (Finset.single_le_sum (f := fun j => ‖X i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

theorem norm_sum_le_lem_22 (X : CoreArithmeticNs1920 n K) : 0 ≤ ∑ i, ∑ j, ‖X i j‖ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem sum_mem_lem_2062 (w : Fin n → ℤ) {c : ℝ} {M : CoreArithmeticNs1920 n K} (hc : 0 ≤ c) (hM : ArtinGaloisNs2372 c M) : ArtinGaloisNs2372 c (matrixDef_294 w M) := fun a b => by
  simp only [matrixDef_294, of_apply]
  split_ifs with h
  · exact hM a b
  · simpa using hc

theorem sum_mem_lem_64 {ι : Type} (s : Finset ι) (c : ι → ℝ) (X : ι → CoreArithmeticNs1920 n K) (h : ∀ i ∈ s, ArtinGaloisNs2372 (c i) (X i)) :
    ArtinGaloisNs2372 (∑ i ∈ s, c i) (∑ i ∈ s, X i) := fun a b => by
  rw [Matrix.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi a b)

theorem linear_recurrence_eq_zero_lem_58 {F : Type} [Field F] (A : CoreArithmeticNs1920 n F) (hA : IsNilpotent A) : A ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ Fintype.card (Fin n) := sub_eq_zero.1 h1.eq_zero
  have h3 := Matrix.aeval_self_charpoly A
  rw [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at h3
  exact h3

theorem norm_le_lem_388 [CharZero K] (A : CoreArithmeticNs1920 n K) (hA : A ^ n = 0) : ∃ polynomialRingsDef_178 : ℝ, 0 ≤ polynomialRingsDef_178 ∧ ∀ (R : ℝ) (s : K), 1 ≤ R →
    ‖s‖ ≤ R → ArtinGaloisNs2372 (polynomialRingsDef_178 * R ^ n) (IsNilpotent.exp (s • A)) := by
  let c : ℕ → ℝ := fun i => ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * ∑ p, ∑ q, ‖(A ^ i) p q‖
  have hc : ∀ i, 0 ≤ c i := fun i => mul_nonneg (norm_nonneg _) (norm_sum_le_lem_22 _)
  refine ⟨∑ i ∈ Finset.range n, c i, Finset.sum_nonneg fun i _ => hc i, fun R s hR hs => ?_⟩
  have hsn : (s • A) ^ n = 0 := by rw [smul_pow, hA, smul_zero]
  rw [IsNilpotent.exp_eq_sum hsn, Finset.sum_mul]
  refine sum_mem_lem_64 _ _ _ fun i hi => ?_
  intro p q
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, Rat.smul_def, smul_eq_mul, norm_mul, norm_mul, norm_pow]
  have hi' : i ≤ n := (Finset.mem_range.1 hi).le
  have h1 : ‖s‖ ^ i ≤ R ^ n :=
    (pow_le_pow_left₀ (norm_nonneg _) hs i).trans (pow_le_pow_right₀ hR hi')
  have h2 : ‖(A ^ i) p q‖ ≤ ∑ p, ∑ q, ‖(A ^ i) p q‖ := norm_sum_eq_lem_10 _ p q
  calc ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * (‖s‖ ^ i * ‖(A ^ i) p q‖)
      ≤ ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * (R ^ n * ∑ p, ∑ q, ‖(A ^ i) p q‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg (zero_le_one.trans hR) _))
          (norm_nonneg _)
    _ = c i * R ^ n := by simp only [c]; ring

theorem norm_eq_lem_402 (w : Fin n → ℤ) (t : K) (ht : t ≠ 0) (core_arithmetic_eq_lem_1284 : ‖t‖ ≤ 1) (M : CoreArithmeticNs1920 n K) (mvpoly_poly_ideal_exists_lem_42 : IsLinearRecurrenceEqZeroPred4 w M) (c : ℝ)
    (hc : ArtinGaloisNs2372 c M) (m : ℕ) :
    ArtinGaloisNs2372 (‖t‖ ^ m * c) (diagonal (fun b => (t ^ (w b)) ^ m) * M * diagonal (fun b => ((t ^ (w b)) ^ m)⁻¹) -
      matrixDef_294 w M) := by
  intro a b
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc a b)
  have hm0 : 0 ≤ ‖t‖ ^ m * c := mul_nonneg (pow_nonneg (norm_nonneg _) _) hc0
  simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, matrixDef_294, of_apply]
  rcases lt_trichotomy (w a) (w b) with hab | hab | hab
  · rw [linear_recurrence_eq_lem_280 hab.ne, mvpoly_poly_ideal_exists_lem_42 a b hab]; simpa using hm0
  · rw [linear_recurrence_eq_lem_382 hab, hab, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ ht)), one_mul,
      sub_self, norm_zero]
    exact hm0
  · rw [linear_recurrence_eq_lem_280 hab.ne']
    obtain ⟨k, hk⟩ : ∃ k : ℕ, w a = w b + ((k + 1 : ℕ) : ℤ) := ⟨(w a - w b - 1).toNat, by omega⟩
    have e : (t ^ w a) ^ m * M a b * ((t ^ w b) ^ m)⁻¹ = (t ^ (k + 1)) ^ m * M a b := by
      rw [hk, zpow_add₀ ht, zpow_natCast, mul_pow]
      field_simp [pow_ne_zero m (zpow_ne_zero (w b) ht)]
    rw [e, sub_zero, norm_mul, norm_pow, norm_pow, ← pow_mul]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) core_arithmetic_eq_lem_1284 (Nat.le_mul_of_pos_left m (Nat.succ_pos k)))
      (hc a b) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

end

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

theorem linear_recurrence_prop_of_submodule_prime_lem {l : ℕ} [Fact l.Prime] (h Z : IsPolynomialRingsEqPred490 n ℚ_[l]) (𝔰 : Submodule ℚ_[l] (IsPolynomialRingsEqPred490 n ℚ_[l])) (T lam : CoreArithmeticNs1920 n ℚ_[l])
    (e : ℕ) (he : 0 < e) {Q idealDef_250 : CoreArithmeticNs1920 n ℚ_[l]} (hQ : Q * idealDef_250 = 1) (hQ' : idealDef_250 * Q = 1) (w : Fin n → ℤ)
    (hD : idealDef_250 * ad L ℚ_[l] h * Q = diagonal fun b => (w b : ℚ_[l]))
    (hL : idealDef_250 * lam * Q = diagonal fun b => ((l : ℚ_[l]) ^ e) ^ (w b)) (val_fld_4140 : IsLinearRecurrenceEqPred224 L lam)
    (hT : MatrixLinearNs34 L T) (h_eq_hyp_1070 : T *ᵥ h = h) (hTs : ∀ a ∈ 𝔰, T *ᵥ a = a) (IsConvexMeasureExistsPred82 : Z ∈ 𝔰)
    (h_le_hyp_1566 : IsNilpotent (ad L ℚ_[l] Z)) :
    ∃ C : ℝ, ∀ ϑ : CoreArithmeticNs1920 n ℚ_[l], MatrixLinearNs34 L ϑ → ArtinGaloisNs2372 1 ϑ → ArtinGaloisNs2372 1 ϑ⁻¹ → ϑ ∈ submoduleDef_118 hQ hQ' w 𝔰 →
      ϑ⁻¹ ∈ submoduleDef_118 hQ hQ' w 𝔰 → ∀ (B : ℕ) (s : ℚ_[l]), ‖s‖ ≤ (l : ℝ) ^ B →
      ArtinGaloisNs2372 C ((IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ) * T *
        (IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ)⁻¹) := by
  set t : ℚ_[l] := (l : ℚ_[l]) ^ e with h_step_hyp_45322
  have val_fld_1682 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have h_ne_zero_hyp_608 : (0 : ℝ) < l := zero_lt_one.trans val_fld_1682
  have hnl : ‖(l : ℚ_[l])‖ = (l : ℝ)⁻¹ := Padic.norm_p
  have hnt : ‖t‖ = ((l : ℝ)⁻¹) ^ e := by rw [h_step_hyp_45322, norm_pow, hnl]
  have matrix_linear_exists_lem_1318 : t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have h_step_hyp_1202 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ val_fld_1682
  have core_arithmetic_eq_lem_1284 : ‖t‖ < 1 := by rw [hnt]; exact pow_lt_one₀ (inv_nonneg.2 h_ne_zero_hyp_608.le) h_step_hyp_1202 he.ne'
  have core_arithmetic_prop_lem_1342 : ‖t‖ ≤ (l : ℝ)⁻¹ := by
    rw [hnt]; exact pow_le_of_le_one (inv_nonneg.2 h_ne_zero_hyp_608.le) h_step_hyp_1202.le he.ne'
  have val_fld_256 : T * ad L ℚ_[l] h = ad L ℚ_[l] h * T := by have := hT.2 h; rwa [h_eq_hyp_1070] at this
  have h_deg_eq_hyp_8 : ∀ a b, w a ≠ w b → (idealDef_250 * T * Q) a b = 0 := by
    intro a b hab
    have e1 := congrArg (fun X => idealDef_250 * X * Q) val_fld_256
    simp only [linear_recurrence_eq_lem_904 hQ, hD] at e1
    have e2 := congrFun (congrFun e1 a) b
    simp only [mul_diagonal, diagonal_mul] at e2
    have h0 : ((w a : ℚ_[l]) - w b) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hab
    have matrix_linear_eq_lem_9940 : ((w a : ℚ_[l]) - w b) * (idealDef_250 * T * Q) a b = 0 := by linear_combination -e2
    exact (mul_eq_zero.1 matrix_linear_eq_lem_9940).resolve_left h0
  have h_mem_hyp_2120 : IsLinearRecurrenceEqZeroPred4 w (idealDef_250 * T * Q) := fun a b hab => h_deg_eq_hyp_8 a b hab.ne
  have h_step_hyp_30090 : matrixDef_294 w (idealDef_250 * T * Q) = idealDef_250 * T * Q := by
    ext a b; simp only [matrixDef_294, of_apply]
    split_ifs with hab
    · rfl
    · exact (h_deg_eq_hyp_8 a b hab).symm
  obtain ⟨polynomialRingsDef_178, hCE, hE⟩ := norm_le_lem_388 (ad L ℚ_[l] Z) (linear_recurrence_eq_zero_lem_58 _ h_le_hyp_1566)
  have h_eq_hyp_6320 := norm_sum_le_lem_22 Q
  have h_eq_hyp_8470 := norm_sum_le_lem_22 idealDef_250
  have h_card_hyp_30 := norm_sum_le_lem_22 T
  set IsZmodLePred10 := ∑ i, ∑ j, ‖Q i j‖
  set h_norm_sum_eq_hyp := ∑ i, ∑ j, ‖idealDef_250 i j‖
  set convexMeasureDef_830 := ∑ i, ∑ j, ‖T i j‖
  have hc1 : 0 ≤ (n : ℝ) * (n * (n * (h_norm_sum_eq_hyp * 1) * convexMeasureDef_830) * 1) :=
    linear_recurrence_le_lem_68 (linear_recurrence_le_lem_68 (linear_recurrence_le_lem_68 h_eq_hyp_8470 zero_le_one) h_card_hyp_30) zero_le_one
  set abelianHeightsDef_244 : ℝ := (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * (h_norm_sum_eq_hyp * 1) * convexMeasureDef_830) * 1) * IsZmodLePred10)
  have h_exp_le_hyp_126 : 0 ≤ abelianHeightsDef_244 := linear_recurrence_le_lem_68 hc1 h_eq_hyp_6320
  set K1 : ℝ := (n : ℝ) * ((n : ℝ) * (IsZmodLePred10 * abelianHeightsDef_244) * h_norm_sum_eq_hyp)
  have hK1 : 0 ≤ K1 := linear_recurrence_le_lem_68 (linear_recurrence_le_lem_68 h_eq_hyp_6320 h_exp_le_hyp_126) h_eq_hyp_8470
  refine ⟨K1 + (n : ℝ) * ((n : ℝ) * (polynomialRingsDef_178 * K1) * polynomialRingsDef_178), ?_⟩
  intro ϑ val_fld_2606 hb1 hb2 h_mem_hyp_1068 h_step_hyp_24430 B s hs
  set R : ℝ := (l : ℝ) ^ B with h_eq_hyp_7114
  have hR : 1 ≤ R := one_le_pow₀ val_fld_1682.le
  set m := 2 * n * B with hm
  set A := ad L ℚ_[l] Z
  have hAn : A ^ n = 0 := linear_recurrence_eq_zero_lem_58 _ h_le_hyp_1566
  have hnil : IsNilpotent (s • A) := ⟨n, by rw [smul_pow, hAn, smul_zero]⟩
  set E := IsNilpotent.exp (s • A)
  set E' := IsNilpotent.exp (-(s • A))
  have h_step_hyp_336 : E * E' = 1 := IsNilpotent.exp_mul_exp_neg_self hnil
  have h_mem_hyp_680 : ArtinGaloisNs2372 (polynomialRingsDef_178 * R ^ n) E := hE R s hR hs
  have h_step_hyp_12756 : ArtinGaloisNs2372 (polynomialRingsDef_178 * R ^ n) E' := by
    show ArtinGaloisNs2372 _ (IsNilpotent.exp (-(s • A)))
    rw [← neg_smul]; exact hE R (-s) hR (by rwa [norm_neg])
  have h_det_hyp : IsUnit ϑ.det := (Matrix.isUnit_iff_isUnit_det ϑ).1 val_fld_2606.1
  have h_step_hyp_1380 : ϑ * ϑ⁻¹ = 1 := Matrix.mul_nonsing_inv ϑ h_det_hyp
  have h_step_hyp_45812 : ϑ⁻¹ * ϑ = 1 := Matrix.nonsing_inv_mul ϑ h_det_hyp
  set d : Fin n → ℚ_[l] := fun b => t ^ (w b) with hd
  have core_arithmetic_exists_lem_828 : ∀ b, d b ≠ 0 := fun b => zpow_ne_zero _ matrix_linear_exists_lem_1318
  have h_step_hyp_52388 : lam = Q * diagonal d * idealDef_250 := by rw [← hL, linear_recurrence_eq_lem_266 hQ]
  have h_step_hyp_57016 : ∀ D1 D2 : Fin n → ℚ_[l], Q * diagonal D1 * idealDef_250 * (Q * diagonal D2 * idealDef_250) = Q * diagonal (D1 * D2) * idealDef_250 := by
    intro D1 D2
    rw [show Q * diagonal D1 * idealDef_250 * (Q * diagonal D2 * idealDef_250) = Q * (diagonal D1 * (idealDef_250 * Q) * diagonal D2) * idealDef_250 by
      simp only [mul_assoc], hQ', mul_one, diagonal_mul_diagonal]
    rfl
  have deriv_coeff_nat_deg_le_lem_6 : lam ^ m = Q * diagonal (fun b => d b ^ m) * idealDef_250 := by
    induction m with
    | zero => simp [hQ]
    | succ k ih =>
      rw [pow_succ, ih, h_step_hyp_52388, h_step_hyp_57016]
      have matrix_linear_eq_lem_662 : ((fun b => d b ^ k) * d) = fun b => d b ^ (k + 1) := by
        funext b; simp only [Pi.mul_apply, pow_succ]
      rw [matrix_linear_eq_lem_662]
  set Λ := Q * diagonal (fun b => (d b ^ m)⁻¹) * idealDef_250
  have h1 : lam ^ m * Λ = 1 := by
    rw [deriv_coeff_nat_deg_le_lem_6, h_step_hyp_57016]
    have matrix_linear_eq_lem_8308 : ((fun b => d b ^ m) * fun b => (d b ^ m)⁻¹) = fun _ => (1 : ℚ_[l]) := by
      funext b; exact mul_inv_cancel₀ (pow_ne_zero _ (core_arithmetic_exists_lem_828 b))
    rw [matrix_linear_eq_lem_8308, diagonal_one, mul_one, hQ]
  have h_le_hyp_8646 : (E * lam ^ m * ϑ)⁻¹ = ϑ⁻¹ * (Λ * E') := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv h1, Matrix.inv_eq_right_inv h_step_hyp_336]
  rw [h_le_hyp_8646]
  set Y := ϑ * T * ϑ⁻¹ with h_step_hyp_54166
  have e1 : E * lam ^ m * ϑ * T * (ϑ⁻¹ * (Λ * E')) = E * (lam ^ m * Y * Λ) * E' := by
    simp only [h_step_hyp_54166, mul_assoc]
  rw [e1]
  have h_step_hyp_8204 : IsLinearRecurrenceEqPred224 L ϑ := val_fld_2606.2
  have h_step_hyp_10076 : IsLinearRecurrenceEqPred224 L ϑ⁻¹ := linear_recurrence_eq_lem_546 L h_step_hyp_8204 h_step_hyp_1380 h_step_hyp_45812
  have h_step_hyp_11848 : IsLinearRecurrenceEqPred224 L Y := linear_recurrence_eq_lem_292 L (linear_recurrence_eq_lem_292 L h_step_hyp_8204 hT.2) h_step_hyp_10076
  have h_step_hyp_57088 : idealDef_250 * Y * Q = (idealDef_250 * ϑ * Q) * (idealDef_250 * T * Q) * (idealDef_250 * ϑ⁻¹ * Q) := by
    simp only [h_step_hyp_54166, linear_recurrence_eq_lem_904 hQ]
  have h_step_hyp_3668 : IsLinearRecurrenceEqZeroPred4 w (idealDef_250 * Y * Q) := by
    rw [h_step_hyp_57088]; exact linear_recurrence_prop_lem_162 (linear_recurrence_prop_lem_162 h_mem_hyp_1068.1 h_mem_hyp_2120) h_step_hyp_24430.1
  set IsPolynomialRingsExistsPred146 := Q * matrixDef_294 w (idealDef_250 * Y * Q) * idealDef_250 with h_step_hyp_9134
  have h_step_hyp_36996 : IsLinearRecurrenceEqPred224 L IsPolynomialRingsExistsPred146 := linear_recurrence_prop_of_norm_lem_2 L hQ hQ' w t matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284 lam hL val_fld_4140 Y h_step_hyp_11848 h_step_hyp_3668
  set z := Q * matrixDef_294 w (idealDef_250 * ϑ * Q) * idealDef_250
  set z' := Q * matrixDef_294 w (idealDef_250 * ϑ⁻¹ * Q) * idealDef_250
  have h_step_hyp_14862 : IsPolynomialRingsExistsPred146 = z * T * z' := by
    have core_arithmetic_eq_lem_18972 : z * T * z' = Q * (matrixDef_294 w (idealDef_250 * ϑ * Q) * (idealDef_250 * T * Q) * matrixDef_294 w (idealDef_250 * ϑ⁻¹ * Q)) * idealDef_250 := by
      simp only [z, z', mul_assoc]
    rw [core_arithmetic_eq_lem_18972, h_step_hyp_9134, h_step_hyp_57088, linear_recurrence_eq_lem_326 (linear_recurrence_prop_lem_162 h_mem_hyp_1068.1 h_mem_hyp_2120) h_step_hyp_24430.1, linear_recurrence_eq_lem_326 h_mem_hyp_1068.1 h_mem_hyp_2120, h_step_hyp_30090]
  have h_eq_hyp_7932 : z * z' = 1 := by
    have h_eq_hyp_5750 : z * z' = Q * (matrixDef_294 w (idealDef_250 * ϑ * Q) * matrixDef_294 w (idealDef_250 * ϑ⁻¹ * Q)) * idealDef_250 := by
      calc z * z' = Q * matrixDef_294 w (idealDef_250 * ϑ * Q) * (idealDef_250 * Q) * matrixDef_294 w (idealDef_250 * ϑ⁻¹ * Q) * idealDef_250 := by
            simp only [z, z', mul_assoc]
        _ = _ := by rw [hQ', mul_one]; simp only [mul_assoc]
    have witt_subspace_eq_lem_2668 := matrix_eq_lem_2574 w (1 : ℚ_[l])
    rw [one_smul] at witt_subspace_eq_lem_2668
    rw [h_eq_hyp_5750, ← linear_recurrence_eq_lem_326 h_mem_hyp_1068.1 h_step_hyp_24430.1, ← linear_recurrence_eq_lem_904 hQ, h_step_hyp_1380, mul_one, hQ', witt_subspace_eq_lem_2668, mul_one, hQ]
  have h_step_hyp_26638 : IsPolynomialRingsExistsPred146 *ᵥ Z = Z := by
    have h_mem_hyp_318 : z' *ᵥ Z ∈ 𝔰 := h_step_hyp_24430.2 Z IsConvexMeasureExistsPred82
    rw [h_step_hyp_14862, ← mulVec_mulVec, ← mulVec_mulVec, hTs _ h_mem_hyp_318, mulVec_mulVec, h_eq_hyp_7932, one_mulVec]
  have hcomm : Commute IsPolynomialRingsExistsPred146 A := by
    show IsPolynomialRingsExistsPred146 * A = A * IsPolynomialRingsExistsPred146
    rw [h_step_hyp_36996 Z, h_step_hyp_26638]
  have h_step_hyp_6182 : Commute IsPolynomialRingsExistsPred146 E := by
    show Commute IsPolynomialRingsExistsPred146 (IsNilpotent.exp (s • A))
    rw [IsNilpotent.exp_eq_sum (k := n) (by rw [smul_pow, hAn, smul_zero])]
    exact Commute.sum_right _ _ _ fun i _ => ((hcomm.smul_right s).pow_right i).smul_right _
  set h_eq_hyp_3142 := lam ^ m * Y * Λ with h_step_hyp_33082
  have hXm : h_eq_hyp_3142 = IsPolynomialRingsExistsPred146 + Q * (idealDef_250 * h_eq_hyp_3142 * Q - matrixDef_294 w (idealDef_250 * Y * Q)) * idealDef_250 := by
    rw [mul_sub, sub_mul, linear_recurrence_eq_lem_266 hQ]; exact (add_sub_cancel _ _).symm
  have hsplit : E * h_eq_hyp_3142 * E' = IsPolynomialRingsExistsPred146 + E * (Q * (idealDef_250 * h_eq_hyp_3142 * Q - matrixDef_294 w (idealDef_250 * Y * Q)) * idealDef_250) * E' := by
    conv_lhs => rw [hXm]
    rw [mul_add, add_mul, ← h_step_hyp_6182.eq, mul_assoc IsPolynomialRingsExistsPred146, h_step_hyp_336, mul_one]
  rw [hsplit]
  have h_step_hyp_11594 : ArtinGaloisNs2372 abelianHeightsDef_244 (idealDef_250 * Y * Q) := by
    rw [show idealDef_250 * Y * Q = idealDef_250 * ϑ * T * ϑ⁻¹ * Q by simp only [h_step_hyp_54166, mul_assoc]]
    exact linear_recurrence_prop_lem_134 hc1 (linear_recurrence_prop_lem_134 (linear_recurrence_le_lem_68 (linear_recurrence_le_lem_68 h_eq_hyp_8470 zero_le_one) h_card_hyp_30)
      (linear_recurrence_prop_lem_134 (linear_recurrence_le_lem_68 h_eq_hyp_8470 zero_le_one) (linear_recurrence_prop_lem_134 h_eq_hyp_8470 (norm_sum_eq_lem_10 idealDef_250) hb1) (norm_sum_eq_lem_10 T)) hb2) (norm_sum_eq_lem_10 Q)
  have h_step_hyp_56258 : ArtinGaloisNs2372 K1 IsPolynomialRingsExistsPred146 :=
    linear_recurrence_prop_lem_134 (linear_recurrence_le_lem_68 h_eq_hyp_6320 h_exp_le_hyp_126) (linear_recurrence_prop_lem_134 h_eq_hyp_6320 (norm_sum_eq_lem_10 Q) (sum_mem_lem_2062 w h_exp_le_hyp_126 h_step_hyp_11594)) (norm_sum_eq_lem_10 idealDef_250)
  have h_lt_hyp_894 : 0 ≤ ‖t‖ ^ m := pow_nonneg (norm_nonneg _) _
  have hpr : idealDef_250 * h_eq_hyp_3142 * Q = diagonal (fun b => d b ^ m) * (idealDef_250 * Y * Q) * diagonal (fun b => (d b ^ m)⁻¹) := by
    rw [h_step_hyp_33082, linear_recurrence_eq_lem_904 hQ, linear_recurrence_eq_lem_904 hQ, deriv_coeff_nat_deg_le_lem_6, linear_recurrence_ne_zero_lem_14 hQ', linear_recurrence_ne_zero_lem_14 hQ']
  have h_step_hyp_52604 : ArtinGaloisNs2372 (‖t‖ ^ m * abelianHeightsDef_244) (idealDef_250 * h_eq_hyp_3142 * Q - matrixDef_294 w (idealDef_250 * Y * Q)) := by
    rw [hpr]; exact norm_eq_lem_402 w t matrix_linear_exists_lem_1318 core_arithmetic_eq_lem_1284.le _ h_step_hyp_3668 abelianHeightsDef_244 h_step_hyp_11594 m
  have h_step_hyp_44912 := linear_recurrence_prop_lem_134 (linear_recurrence_le_lem_68 h_eq_hyp_6320 (mul_nonneg h_lt_hyp_894 h_exp_le_hyp_126)) (linear_recurrence_prop_lem_134 h_eq_hyp_6320 (norm_sum_eq_lem_10 Q) h_step_hyp_52604) (norm_sum_eq_lem_10 idealDef_250)
  have h_prod_ne_zero_hyp_6 : 0 ≤ (n : ℝ) * ((n : ℝ) * (IsZmodLePred10 * (‖t‖ ^ m * abelianHeightsDef_244)) * h_norm_sum_eq_hyp) :=
    linear_recurrence_le_lem_68 (linear_recurrence_le_lem_68 h_eq_hyp_6320 (mul_nonneg h_lt_hyp_894 h_exp_le_hyp_126)) h_eq_hyp_8470
  have h_le_hyp_10780 : 0 ≤ polynomialRingsDef_178 * R ^ n := mul_nonneg hCE (pow_nonneg (zero_le_one.trans hR) _)
  have h_eq_hyp_4840 := linear_recurrence_prop_lem_134 (linear_recurrence_le_lem_68 h_le_hyp_10780 h_prod_ne_zero_hyp_6) (linear_recurrence_prop_lem_134 h_le_hyp_10780 h_mem_hyp_680 h_step_hyp_44912) h_step_hyp_12756
  refine norm_sum_eq_lem_16 (matrix_le_lem_118 h_step_hyp_56258 h_eq_hyp_4840) (add_le_add le_rfl ?_)
  have h_eq_hyp_1778 : R ^ n * R ^ n = (l : ℝ) ^ m := by
    rw [h_eq_hyp_7114, ← pow_mul, ← pow_add, hm]; congr 1; ring
  have hρ : ‖t‖ ^ m * (R ^ n * R ^ n) ≤ 1 := by
    rw [h_eq_hyp_1778]
    calc ‖t‖ ^ m * (l : ℝ) ^ m ≤ ((l : ℝ)⁻¹) ^ m * (l : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) core_arithmetic_prop_lem_1342 m) (pow_nonneg h_ne_zero_hyp_608.le _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ h_ne_zero_hyp_608.ne', one_pow]
  have hfac : 0 ≤ (n : ℝ) * ((n : ℝ) * (polynomialRingsDef_178 * K1) * polynomialRingsDef_178) := linear_recurrence_le_lem_68 (linear_recurrence_le_lem_68 hCE hK1) hCE
  calc (n : ℝ) * ((n : ℝ) * (polynomialRingsDef_178 * R ^ n * ((n : ℝ) * ((n : ℝ) * (IsZmodLePred10 * (‖t‖ ^ m * abelianHeightsDef_244)) * h_norm_sum_eq_hyp))) * (polynomialRingsDef_178 * R ^ n))
      = (n : ℝ) * ((n : ℝ) * (polynomialRingsDef_178 * K1) * polynomialRingsDef_178) * (‖t‖ ^ m * (R ^ n * R ^ n)) := by simp only [K1]; ring
    _ ≤ (n : ℝ) * ((n : ℝ) * (polynomialRingsDef_178 * K1) * polynomialRingsDef_178) * 1 := mul_le_mul_of_nonneg_left hρ hfac
    _ = _ := mul_one _

end

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {K : Type} [Field K] [CharZero K]

theorem linear_recurrence_iff_of_submodule_lem {Q idealDef_250 : CoreArithmeticNs1920 n K} (hQ : Q * idealDef_250 = 1) (hQ' : idealDef_250 * Q = 1) (w : Fin n → ℤ)
    (s : Submodule K (IsPolynomialRingsEqPred490 n K)) (X : CoreArithmeticNs1920 n K) :
    X ∈ submoduleDef_118 hQ hQ' w s ↔ (IsLinearRecurrenceEqZeroPred4 w (idealDef_250 * X * Q) ∧ ∀ v ∈ s, (Q * matrixDef_294 w (idealDef_250 * X * Q) * idealDef_250) *ᵥ v ∈ s) :=
  Iff.rfl

theorem linear_recurrence_mem_of_submodule_lem {Q idealDef_250 : CoreArithmeticNs1920 n K} (hQ : Q * idealDef_250 = 1) (hQ' : idealDef_250 * Q = 1) (w : Fin n → ℤ) (h : IsPolynomialRingsEqPred490 n K)
    (hD : idealDef_250 * ad L K h * Q = diagonal fun b => (w b : K)) (s : Submodule K (IsPolynomialRingsEqPred490 n K)) (x : IsPolynomialRingsEqPred490 n K)
    (hx : ad L K h *ᵥ x = ((0 : ℤ) : K) • x) (hxn : ∀ b ∈ s, ad L K b *ᵥ x ∈ s) :
    ad L K x ∈ submoduleDef_118 hQ hQ' w s := by
  have IsPolyCoeffNatDegLePred6 := linear_recurrence_ne_zero_lem_2 L hQ w h hD 0 x hx
  have hm : matrixDef_294 w (idealDef_250 * ad L K x * Q) = idealDef_250 * ad L K x * Q := by
    ext a b; simp only [matrixDef_294, of_apply]
    split_ifs with hab
    · rfl
    · by_contra coeff_ne_zero_of_val_lem
      exact hab (by have := IsPolyCoeffNatDegLePred6 a b (Ne.symm coeff_ne_zero_of_val_lem); omega)
  rw [linear_recurrence_iff_of_submodule_lem]
  refine ⟨fun a b hab => ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
  · by_contra coeff_ne_zero_of_val_lem
    have := IsPolyCoeffNatDegLePred6 a b coeff_ne_zero_of_val_lem
    omega
  · rw [hm, linear_recurrence_eq_lem_266 hQ, PureShimura.L.matrix_eq_lem_1910]
    exact s.neg_mem (hxn v core_arithmetic_eq_lem_15176)

theorem linear_recurrence_mem_of_submodule_lem_10 {Q idealDef_250 : CoreArithmeticNs1920 n K} (hQ : Q * idealDef_250 = 1) (hQ' : idealDef_250 * Q = 1) (w : Fin n → ℤ) (h : IsPolynomialRingsEqPred490 n K)
    (hD : idealDef_250 * ad L K h * Q = diagonal fun b => (w b : K)) (s : Submodule K (IsPolynomialRingsEqPred490 n K)) (i : ℤ) (hi : 0 < i)
    (x : IsPolynomialRingsEqPred490 n K) (hx : ad L K h *ᵥ x = (i : K) • x) : ad L K x ∈ submoduleDef_118 hQ hQ' w s := by
  have IsPolyCoeffNatDegLePred6 := linear_recurrence_ne_zero_lem_2 L hQ w h hD i x hx
  have hm : matrixDef_294 w (idealDef_250 * ad L K x * Q) = 0 := by
    ext a b; simp only [matrixDef_294, of_apply, Matrix.zero_apply]
    split_ifs with hab
    · by_contra coeff_ne_zero_of_val_lem
      have := IsPolyCoeffNatDegLePred6 a b coeff_ne_zero_of_val_lem
      omega
    · rfl
  rw [linear_recurrence_iff_of_submodule_lem]
  refine ⟨fun a b hab => ?_, fun v _ => ?_⟩
  · by_contra coeff_ne_zero_of_val_lem
    have := IsPolyCoeffNatDegLePred6 a b coeff_ne_zero_of_val_lem
    omega
  · rw [hm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec]
    exact s.zero_mem

end

theorem linear_recurrence_eq_lem_518 : IsDerivNormExistsPred6 := by
  intro n L l _ h Z 𝔰 T lam e he hfx val_fld_4140 hT hTs IsConvexMeasureExistsPred82 h_le_hyp_1566
  obtain ⟨v, w, hw⟩ := linear_recurrence_exists_lem_14 L h hfx
  have core_arithmetic_eq_lem_15176 : ∀ b, ad L ℚ_[l] h *ᵥ v b = (w b : ℚ_[l]) • v b := fun b => Module.End.mem_eigenspace_iff.1 (hw b)
  obtain ⟨Q, idealDef_250, hQ, hQ', hcol⟩ := linear_recurrence_eq_lem_824 v
  have hD : idealDef_250 * ad L ℚ_[l] h * Q = diagonal fun b => (w b : ℚ_[l]) :=
    linear_recurrence_eq_lem_968 hQ' _ _ fun b => by rw [hcol]; exact core_arithmetic_eq_lem_15176 b
  have hlv : ∀ b, lam *ᵥ v b = ((l : ℚ_[l]) ^ e) ^ (w b) • v b := fun b => val_fld_4140 (w b) (v b) (hw b)
  have hL : idealDef_250 * lam * Q = diagonal fun b => ((l : ℚ_[l]) ^ e) ^ (w b) :=
    linear_recurrence_eq_lem_968 hQ' _ _ fun b => by rw [hcol]; exact hlv b
  have h_step_hyp_47180 : IsLinearRecurrenceEqPred224 L lam :=
    linear_recurrence_prop_lem_70 L v w h core_arithmetic_eq_lem_15176 _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) lam hlv
  have h_eq_hyp_1070 : T *ᵥ h = h := hTs h (Set.mem_insert _ _)
  have h_norm_lt_hyp_18 : ∀ a ∈ 𝔰, T *ᵥ a = a := fun a ha => hTs a (Set.mem_insert_of_mem _ ha)
  obtain ⟨C, hC⟩ := linear_recurrence_prop_of_submodule_prime_lem L h Z 𝔰 T lam e he hQ hQ' w hD hL h_step_hyp_47180 hT h_eq_hyp_1070 h_norm_lt_hyp_18 IsConvexMeasureExistsPred82 h_le_hyp_1566
  have hS : (wt L h 0 ⊓ matrix_linear_prop_lem_2132 L 𝔰 ⊔ ⨆ i > 0, wt L h i) ≤
      (Subalgebra.toSubmodule (submoduleDef_118 hQ hQ' w 𝔰)).comap (PureShimura.L.matrixDef_478 L ℚ_[l]) := by
    refine sup_le ?_ (iSup₂_le fun i hi => ?_)
    · intro x hx
      rw [Submodule.mem_inf] at hx
      have hx0 : ad L ℚ_[l] h *ᵥ x = ((0 : ℤ) : ℚ_[l]) • x := Module.End.mem_eigenspace_iff.1 hx.1
      have hxn : ∀ b ∈ 𝔰, ad L ℚ_[l] b *ᵥ x ∈ 𝔰 := by
        intro b hb
        have h2 := hx.2
        simp only [matrix_linear_prop_lem_2132, Submodule.mem_iInf] at h2
        exact h2 b hb
      show PureShimura.L.matrixDef_478 L ℚ_[l] x ∈ submoduleDef_118 hQ hQ' w 𝔰
      rw [← PureShimura.L.matrix_linear_eq_lem_13338]
      exact linear_recurrence_mem_of_submodule_lem L hQ hQ' w h hD 𝔰 x hx0 hxn
    · intro x hx
      have hxi : ad L ℚ_[l] h *ᵥ x = (i : ℚ_[l]) • x := Module.End.mem_eigenspace_iff.1 hx
      show PureShimura.L.matrixDef_478 L ℚ_[l] x ∈ submoduleDef_118 hQ hQ' w 𝔰
      rw [← PureShimura.L.matrix_linear_eq_lem_13338]
      exact linear_recurrence_mem_of_submodule_lem_10 L hQ hQ' w h hD 𝔰 i hi x hxi
  have hsub : Algebra.adjoin ℚ_[l] (ad L ℚ_[l] '' ↑(wt L h 0 ⊓ matrix_linear_prop_lem_2132 L 𝔰 ⊔ ⨆ i > 0, wt L h i)) ≤
      submoduleDef_118 hQ hQ' w 𝔰 := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have h3 := hS hx
    rw [Submodule.mem_comap, ← PureShimura.L.matrix_linear_eq_lem_13338] at h3
    exact h3
  refine ⟨C, fun ϑ hK hadj B s hs => ?_⟩
  exact hC ϑ hK.1 hK.2.1 hK.2.2 (hsub (hadj ϑ (Set.mem_insert _ _)))
    (hsub (hadj ϑ⁻¹ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) B s (by exact_mod_cast hs)

end PureShimura.E7
