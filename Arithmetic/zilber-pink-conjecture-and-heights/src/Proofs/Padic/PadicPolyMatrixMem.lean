import Mathlib
import Proofs.Galois.GaloisNumberFieldMatrix41
import Proofs.Matrix.MatrixDetTraceEq3

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.E7
open Matrix aux_sym_6671.aux_sym_2639
open aux_sym_6671.Lie (AuxNs120 aux_sym_1028)

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K]

theorem mem_of_i_sup_lem (h : aux_sym_3583 n K) (hfx : ⨆ i : ℤ, Module.End.eigenspace (ad L K h).mulVecLin (i : K) = ⊤) :
    ∃ (v : Module.Basis (Fin n) K (aux_sym_3583 n K)) (w : Fin n → ℤ),
      ∀ b, v b ∈ Module.End.eigenspace (ad L K h).mulVecLin (w b : K) := by
  classical
  set S0 : Set (aux_sym_3583 n K) := ⋃ i : ℤ, (Module.End.eigenspace (ad L K h).mulVecLin (i : K) : Set (aux_sym_3583 n K)) with hS0
  obtain ⟨b, h_step_23559, h_step_26873, hli⟩ := exists_linearIndependent K S0
  have htop : Submodule.span K S0 = ⊤ := by
    rw [hS0, ← Submodule.iSup_eq_span]; exact hfx
  have hle : ⊤ ≤ Submodule.span K (Set.range ((↑) : b → aux_sym_3583 n K)) := by
    rw [Subtype.range_coe, h_step_26873, htop]
  let v0 := Module.Basis.mk hli hle
  let v := v0.reindex (v0.indexEquiv (Pi.basisFun K (Fin n)))
  have aux_sym_6589 : ∀ c, v c ∈ S0 := fun c => by
    simp only [v, Module.Basis.reindex_apply, v0, Module.Basis.mk_apply]
    exact h_step_23559 (Subtype.mem _)
  choose w hw using fun c => Set.mem_iUnion.1 (aux_sym_6589 c)
  exact ⟨v, w, hw⟩

theorem aux_eq_lem_14227 (c : K) (x : aux_sym_3583 n K) : ad L K (c • x) = c • ad L K x := by
  rw [aux_sym_6671.L.aux_eq_lem_15803, aux_sym_6671.L.aux_eq_lem_15803, map_smul]

theorem aux_eq_lem_15098 (x y : aux_sym_3583 n K) : ad L K (x + y) = ad L K x + ad L K y := by
  rw [aux_sym_6671.L.aux_eq_lem_15803, aux_sym_6671.L.aux_eq_lem_15803, aux_sym_6671.L.aux_eq_lem_15803, map_add]

theorem aux_eq_lem_6320 {α : Type} {p : Prop} [Decidable p] {x y : α} (h : p) : (if p then x else y) = x := by simp [h]
theorem aux_eq_lem_4530 {α : Type} {p : Prop} [Decidable p] {x y : α} (h : ¬ p) : (if p then x else y) = y := by simp [h]

def auxDef_5934 (w : Fin n → ℤ) (M : aux_sym_5046 n K) : Prop := ∀ a b, w a < w b → M a b = 0

def matrixDef_108 (w : Fin n → ℤ) (M : aux_sym_5046 n K) : aux_sym_5046 n K := Matrix.of fun a b => if w a = w b then M a b else 0

theorem aux_lem_29674 {w : Fin n → ℤ} {M N : aux_sym_5046 n K} (hM : auxDef_5934 w M) (hN : auxDef_5934 w N) :
    auxDef_5934 w (M * N) := by
  intro a b hab
  rw [mul_apply]
  refine Finset.sum_eq_zero fun c _ => ?_
  rcases lt_or_ge (w a) (w c) with h | h
  · rw [hM a c h, zero_mul]
  · rw [hN c b (lt_of_le_of_lt h hab), mul_zero]

theorem aux_eq_lem_5420 {w : Fin n → ℤ} {M N : aux_sym_5046 n K} (hM : auxDef_5934 w M) (hN : auxDef_5934 w N) :
    matrixDef_108 w (M * N) = matrixDef_108 w M * matrixDef_108 w N := by
  ext a b
  simp only [matrixDef_108, of_apply, mul_apply]
  by_cases hab : w a = w b
  · rw [aux_eq_lem_6320 hab]
    refine Finset.sum_congr rfl fun c _ => ?_
    rcases lt_trichotomy (w a) (w c) with h | h | h
    · rw [hM a c h, zero_mul, aux_eq_lem_4530 h.ne, zero_mul]
    · rw [aux_eq_lem_6320 h, aux_eq_lem_6320 (h.symm.trans hab)]
    · rw [hN c b (h.trans_eq hab), mul_zero, aux_eq_lem_4530 (h.trans_eq hab).ne, mul_zero]
  · rw [aux_eq_lem_4530 hab]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases h1 : w a = w c
    · by_cases h2 : w c = w b
      · exact absurd (h1.trans h2) hab
      · rw [aux_eq_lem_4530 h2, mul_zero]
    · rw [aux_eq_lem_4530 h1, zero_mul]

theorem aux_eq_lem_4944 (w : Fin n → ℤ) (M N : aux_sym_5046 n K) : matrixDef_108 w (M + N) = matrixDef_108 w M + matrixDef_108 w N := by
  ext a b; simp only [matrixDef_108, of_apply, Matrix.add_apply]; split_ifs <;> simp

theorem aux_eq_lem_14008 (w : Fin n → ℤ) (c : K) : matrixDef_108 w (c • (1 : aux_sym_5046 n K)) = c • 1 := by
  ext a b; simp only [matrixDef_108, of_apply, Matrix.smul_apply]
  by_cases hab : a = b
  · subst hab; simp
  · simp [hab]

theorem aux_lem_32925 (w : Fin n → ℤ) (c : K) : auxDef_5934 w (c • (1 : aux_sym_5046 n K)) := by
  intro a b hab
  have : a ≠ b := fun e => by subst e; exact lt_irrefl _ hab
  simp [Matrix.smul_apply, one_apply, this]

theorem aux_eq_lem_14893 {Q aux_sym_8813 : aux_sym_5046 n K} (hQ : Q * aux_sym_8813 = 1) (X Y : aux_sym_5046 n K) :
    aux_sym_8813 * (X * Y) * Q = (aux_sym_8813 * X * Q) * (aux_sym_8813 * Y * Q) := by
  calc aux_sym_8813 * (X * Y) * Q = aux_sym_8813 * X * (Q * aux_sym_8813) * Y * Q := by rw [hQ, mul_one]; simp only [mul_assoc]
    _ = _ := by simp only [mul_assoc]

theorem aux_eq_lem_4155 {Q aux_sym_8813 : aux_sym_5046 n K} (hQ : Q * aux_sym_8813 = 1) (X : aux_sym_5046 n K) : Q * (aux_sym_8813 * X * Q) * aux_sym_8813 = X := by
  calc Q * (aux_sym_8813 * X * Q) * aux_sym_8813 = (Q * aux_sym_8813) * X * (Q * aux_sym_8813) := by simp only [mul_assoc]
    _ = X := by rw [hQ, one_mul, mul_one]

def matrixSubmoduleSubalgebraDef {Q aux_sym_8813 : aux_sym_5046 n K} (hQ : Q * aux_sym_8813 = 1) (hQ' : aux_sym_8813 * Q = 1) (w : Fin n → ℤ)
    (s : Submodule K (aux_sym_3583 n K)) : Subalgebra K (aux_sym_5046 n K) where
  carrier := {X | auxDef_5934 w (aux_sym_8813 * X * Q) ∧ ∀ v ∈ s, (Q * matrixDef_108 w (aux_sym_8813 * X * Q) * aux_sym_8813) *ᵥ v ∈ s}
  mul_mem' := by
    intro X Y hX hY
    refine ⟨?_, fun v aux_sym_6589 => ?_⟩
    · rw [aux_eq_lem_14893 hQ]; exact aux_lem_29674 hX.1 hY.1
    · rw [aux_eq_lem_14893 hQ, aux_eq_lem_5420 hX.1 hY.1]
      have e : Q * (matrixDef_108 w (aux_sym_8813 * X * Q) * matrixDef_108 w (aux_sym_8813 * Y * Q)) * aux_sym_8813 =
          (Q * matrixDef_108 w (aux_sym_8813 * X * Q) * aux_sym_8813) * (Q * matrixDef_108 w (aux_sym_8813 * Y * Q) * aux_sym_8813) := by
        calc _ = Q * matrixDef_108 w (aux_sym_8813 * X * Q) * (aux_sym_8813 * Q) * matrixDef_108 w (aux_sym_8813 * Y * Q) * aux_sym_8813 := by
                rw [hQ', mul_one]; simp only [mul_assoc]
          _ = _ := by simp only [mul_assoc]
      rw [e, ← mulVec_mulVec]
      exact hX.2 _ (hY.2 v aux_sym_6589)
  add_mem' := by
    intro X Y hX hY
    have e : aux_sym_8813 * (X + Y) * Q = aux_sym_8813 * X * Q + aux_sym_8813 * Y * Q := by rw [mul_add, add_mul]
    refine ⟨?_, fun v aux_sym_6589 => ?_⟩
    · intro a b hab; rw [e, Matrix.add_apply, hX.1 a b hab, hY.1 a b hab, add_zero]
    · rw [e, aux_eq_lem_4944, mul_add, add_mul, add_mulVec]
      exact s.add_mem (hX.2 v aux_sym_6589) (hY.2 v aux_sym_6589)
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    have e : aux_sym_8813 * (c • (1 : aux_sym_5046 n K)) * Q = c • 1 := by
      rw [mul_smul_comm, mul_one, smul_mul_assoc, hQ']
    refine ⟨?_, fun v aux_sym_6589 => ?_⟩
    · rw [e]; exact aux_lem_32925 w c
    · rw [e, aux_eq_lem_14008, mul_smul_comm, mul_one, smul_mul_assoc, hQ, smul_mulVec, one_mulVec]
      exact s.smul_mem c aux_sym_6589

theorem aux_eq_lem_15895 {Q aux_sym_8813 : aux_sym_5046 n K} (hQ' : aux_sym_8813 * Q = 1) (A : aux_sym_5046 n K) (c : Fin n → K)
    (h : ∀ b, A *ᵥ (fun i => Q i b) = c b • fun i => Q i b) : aux_sym_8813 * A * Q = diagonal c := by
  have e : A * Q = Q * diagonal c := by
    ext i b
    have := congrFun (h b) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [mul_apply, this, mul_diagonal, mul_comm]
  rw [mul_assoc, e, ← mul_assoc, hQ', one_mul]

theorem aux_ne_zero_lem_148 [CharZero K] {Q aux_sym_8813 : aux_sym_5046 n K} (hQ : Q * aux_sym_8813 = 1) (w : Fin n → ℤ) (h : aux_sym_3583 n K)
    (hD : aux_sym_8813 * ad L K h * Q = diagonal fun b => (w b : K)) (i : ℤ) (x : aux_sym_3583 n K)
    (hx : ad L K h *ᵥ x = (i : K) • x) :
    ∀ a b, (aux_sym_8813 * ad L K x * Q) a b ≠ 0 → w a = w b + i := by
  have e := aux_sym_6671.L.aux_eq_lem_5927 (L := L) h x
  rw [hx, aux_eq_lem_14227] at e
  have e' := congrArg (fun X => aux_sym_8813 * X * Q) e
  simp only [mul_sub, sub_mul, aux_eq_lem_14893 hQ, hD, smul_mul_assoc, mul_smul_comm] at e'
  intro a b aux_sym_8036
  by_contra hc
  apply aux_sym_8036
  have := congrFun (congrFun e' a) b
  simp only [Matrix.smul_apply, Matrix.sub_apply, diagonal_mul, mul_diagonal, smul_eq_mul] at this
  have h0 : ((w a - w b - i : ℤ) : K) ≠ 0 := Int.cast_ne_zero.2 (by omega)
  have h1 : ((w a - w b - i : ℤ) : K) * (aux_sym_8813 * ad L K x * Q) a b = 0 := by
    push_cast; linear_combination -this
  exact (mul_eq_zero.1 h1).resolve_left h0

end

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K]

def auxDef_13182 (X : aux_sym_5046 n K) : Prop := ∀ x, X * ad L K x = ad L K (X *ᵥ x) * X

theorem aux_lem_9403 {X Y : aux_sym_5046 n K} (hX : auxDef_13182 L X) (hY : auxDef_13182 L Y) : auxDef_13182 L (X * Y) := by
  intro x
  rw [mul_assoc, hY x, ← mul_assoc, hX, mul_assoc, mulVec_mulVec]

theorem aux_lem_5404 : auxDef_13182 L (1 : aux_sym_5046 n K) := fun x => by rw [one_mul, one_mulVec, mul_one]

theorem aux_lem_6350 {X : aux_sym_5046 n K} (hX : auxDef_13182 L X) (m : ℕ) : auxDef_13182 L (X ^ m) := by
  induction m with
  | zero => rw [pow_zero]; exact aux_lem_5404 L
  | succ m ih => rw [pow_succ]; exact aux_lem_9403 L ih hX

theorem aux_lem_18149 {X Y : aux_sym_5046 n K} (hX : auxDef_13182 L X) (h1 : X * Y = 1) (h2 : Y * X = 1) : auxDef_13182 L Y := by
  intro x
  have e : X *ᵥ (Y *ᵥ x) = x := by rw [mulVec_mulVec, h1, one_mulVec]
  calc Y * ad L K x = Y * (ad L K (X *ᵥ (Y *ᵥ x)) * X) * Y := by
          rw [e]; simp only [mul_assoc, h1, mul_one]
    _ = Y * (X * ad L K (Y *ᵥ x)) * Y := by rw [hX]
    _ = ad L K (Y *ᵥ x) * Y := by rw [← mul_assoc Y X, h2, one_mul]

theorem aux_eq_lem_13470 (v : Module.Basis (Fin n) K (aux_sym_3583 n K)) :
    ∃ Q aux_sym_8813 : aux_sym_5046 n K, Q * aux_sym_8813 = 1 ∧ aux_sym_8813 * Q = 1 ∧ ∀ b, (fun i => Q i b) = v b :=
  ⟨(Pi.basisFun K (Fin n)).toMatrix v, v.toMatrix (Pi.basisFun K (Fin n)),
    Module.Basis.toMatrix_mul_toMatrix_flip _ _, Module.Basis.toMatrix_mul_toMatrix_flip _ _,
    fun b => by ext i; simp [Module.Basis.toMatrix_apply]⟩

theorem aux_eq_lem_6601 {Q aux_sym_8813 : aux_sym_5046 n K} (hQ' : aux_sym_8813 * Q = 1) (D : aux_sym_5046 n K) : aux_sym_8813 * (Q * D * aux_sym_8813) * Q = D := by
  rw [show aux_sym_8813 * (Q * D * aux_sym_8813) * Q = (aux_sym_8813 * Q) * D * (aux_sym_8813 * Q) by simp only [mul_assoc], hQ', one_mul, mul_one]

theorem aux_lem_14841 [CharZero K] (v : Module.Basis (Fin n) K (aux_sym_3583 n K)) (w : Fin n → ℤ) (h : aux_sym_3583 n K)
    (aux_sym_6589 : ∀ b, ad L K h *ᵥ v b = (w b : K) • v b) (t : K) (ht : t ≠ 0) (lm : aux_sym_5046 n K)
    (hlm : ∀ b, lm *ᵥ v b = (t ^ (w b)) • v b) : auxDef_13182 L lm := by
  obtain ⟨Q, aux_sym_8813, hQ, hQ', hcol⟩ := aux_eq_lem_13470 v
  have hD : aux_sym_8813 * ad L K h * Q = diagonal fun b => (w b : K) :=
    aux_eq_lem_15895 hQ' _ _ fun b => by rw [hcol]; exact aux_sym_6589 b
  have hL : aux_sym_8813 * lm * Q = diagonal fun b => t ^ (w b) :=
    aux_eq_lem_15895 hQ' _ _ fun b => by rw [hcol]; exact hlm b
  have key : ∀ c, lm * ad L K (v c) = ad L K (lm *ᵥ v c) * lm := by
    intro c
    rw [hlm c, aux_eq_lem_14227, ← aux_eq_lem_4155 hQ (lm * ad L K (v c)), ← aux_eq_lem_4155 hQ ((t ^ w c • ad L K (v c)) * lm)]
    congr 2
    rw [aux_eq_lem_14893 hQ, aux_eq_lem_14893 hQ, hL]
    simp only [Matrix.mul_smul, Matrix.smul_mul]
    have aux_sym_8921 := aux_ne_zero_lem_148 L hQ w h hD (w c) (v c) (aux_sym_6589 c)
    ext a b
    simp only [diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul]
    by_cases hM : (aux_sym_8813 * ad L K (v c) * Q) a b = 0
    · simp [hM]
    · rw [aux_sym_8921 a b hM, zpow_add₀ ht]; ring
  let f : aux_sym_3583 n K →ₗ[K] aux_sym_5046 n K := LinearMap.mulLeft K lm ∘ₗ aux_sym_6671.L.aux_sym_5248 L K -
    (LinearMap.mulRight K lm ∘ₗ aux_sym_6671.L.aux_sym_5248 L K) ∘ₗ lm.mulVecLin
  have hf : f = 0 := v.ext fun c => by
    simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, ← aux_sym_6671.L.aux_eq_lem_15803, key c, sub_self, LinearMap.zero_apply]
  intro x
  have := LinearMap.congr_fun hf x
  simp only [f, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      Matrix.mulVecLin_apply, ← aux_sym_6671.L.aux_eq_lem_15803, LinearMap.zero_apply] at this
  exact sub_eq_zero.1 this

end

section
open Filter Topology
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [NormedField K]

theorem continuous_lem_163 (x : aux_sym_3583 n K) : Continuous fun M : aux_sym_5046 n K => ad L K (M *ᵥ x) := by
  have e : ∀ v : aux_sym_3583 n K, ad L K v = ∑ i, v i • (L.c i).map (Int.cast : ℤ → K) := fun v => rfl
  simp only [e]
  exact continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp (continuous_id.matrix_mulVec continuous_const)).smul continuous_const

theorem of_norm_lem_30 {Q aux_sym_8813 : aux_sym_5046 n K} (hQ : Q * aux_sym_8813 = 1) (hQ' : aux_sym_8813 * Q = 1) (w : Fin n → ℤ) (t : K) (ht : t ≠ 0)
    (aux_sym_799 : ‖t‖ < 1) (lm : aux_sym_5046 n K) (hL : aux_sym_8813 * lm * Q = diagonal fun b => t ^ (w b)) (hlm : auxDef_13182 L lm)
    (Y : aux_sym_5046 n K) (hY : auxDef_13182 L Y) (aux_sym_10764 : auxDef_5934 w (aux_sym_8813 * Y * Q)) :
    auxDef_13182 L (Q * matrixDef_108 w (aux_sym_8813 * Y * Q) * aux_sym_8813) := by
  set d : Fin n → K := fun b => t ^ (w b) with hd
  have aux_sym_6653 : ∀ b, d b ≠ 0 := fun b => zpow_ne_zero _ ht
  let Λ : ℕ → aux_sym_5046 n K := fun m => Q * diagonal (fun b => (d b ^ m)⁻¹) * aux_sym_8813
  have h_step_46365 : lm = Q * diagonal d * aux_sym_8813 := by rw [← hL, aux_eq_lem_4155 hQ]
  have h_step_50466 : ∀ D1 D2 : Fin n → K, Q * diagonal D1 * aux_sym_8813 * (Q * diagonal D2 * aux_sym_8813) = Q * diagonal (D1 * D2) * aux_sym_8813 := by
    intro D1 D2
    rw [show Q * diagonal D1 * aux_sym_8813 * (Q * diagonal D2 * aux_sym_8813) = Q * (diagonal D1 * (aux_sym_8813 * Q) * diagonal D2) * aux_sym_8813 by
      simp only [mul_assoc], hQ', mul_one, diagonal_mul_diagonal]
    rfl
  have aux_sym_5406 : ∀ m : ℕ, lm ^ m = Q * diagonal (fun b => d b ^ m) * aux_sym_8813 := by
    intro m
    induction m with
    | zero => simp [hQ]
    | succ m ih =>
      rw [pow_succ, ih, h_step_46365, h_step_50466]
      have e : ((fun b => d b ^ m) * d) = fun b => d b ^ (m + 1) := by
        funext b; simp only [Pi.mul_apply, pow_succ]
      rw [e]
  have h1 : ∀ m, lm ^ m * Λ m = 1 := by
    intro m
    rw [aux_sym_5406, h_step_50466]
    have : ((fun b => d b ^ m) * fun b => (d b ^ m)⁻¹) = fun _ => (1 : K) := by
      funext b; exact mul_inv_cancel₀ (pow_ne_zero _ (aux_sym_6653 b))
    rw [this, diagonal_one, mul_one, hQ]
  have h2 : ∀ m, Λ m * lm ^ m = 1 := by
    intro m
    rw [aux_sym_5406, h_step_50466]
    have : ((fun b => (d b ^ m)⁻¹) * fun b => d b ^ m) = fun _ => (1 : K) := by
      funext b; exact inv_mul_cancel₀ (pow_ne_zero _ (aux_sym_6653 b))
    rw [this, diagonal_one, mul_one, hQ]
  have hX : ∀ m, auxDef_13182 L (lm ^ m * Y * Λ m) := fun m =>
    aux_lem_9403 L (aux_lem_9403 L (aux_lem_6350 L hlm m) hY) (aux_lem_18149 L (aux_lem_6350 L hlm m) (h1 m) (h2 m))
  have hpr : ∀ m, aux_sym_8813 * (lm ^ m * Y * Λ m) * Q =
      diagonal (fun b => d b ^ m) * (aux_sym_8813 * Y * Q) * diagonal (fun b => (d b ^ m)⁻¹) := by
    intro m
    rw [aux_eq_lem_14893 hQ, aux_eq_lem_14893 hQ, aux_sym_5406, aux_eq_lem_6601 hQ']
    simp only [Λ]
    rw [aux_eq_lem_6601 hQ']
  have hT : Tendsto (fun m => aux_sym_8813 * (lm ^ m * Y * Λ m) * Q) atTop (𝓝 (matrixDef_108 w (aux_sym_8813 * Y * Q))) := by
    simp only [hpr]
    refine tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => ?_
    simp only [diagonal_mul, mul_diagonal, matrixDef_108, of_apply]
    rcases lt_trichotomy (w a) (w b) with hab | hab | hab
    · rw [aux_eq_lem_4530 hab.ne, aux_sym_10764 a b hab]
      simp only [mul_zero, zero_mul]
      exact tendsto_const_nhds
    · rw [aux_eq_lem_6320 hab]
      have e : ∀ m : ℕ, d a ^ m * (aux_sym_8813 * Y * Q) a b * (d b ^ m)⁻¹ = (aux_sym_8813 * Y * Q) a b := by
        intro m
        have : d a = d b := by simp only [hd, hab]
        rw [this, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (aux_sym_6653 b)), one_mul]
      simp only [e]
      exact tendsto_const_nhds
    · rw [aux_eq_lem_4530 hab.ne']
      obtain ⟨k, hk⟩ : ∃ k : ℕ, w a = w b + ((k + 1 : ℕ) : ℤ) := ⟨(w a - w b - 1).toNat, by omega⟩
      have e : ∀ m : ℕ, d a ^ m * (aux_sym_8813 * Y * Q) a b * (d b ^ m)⁻¹ = (t ^ (k + 1)) ^ m * (aux_sym_8813 * Y * Q) a b := by
        intro m
        have : d a = d b * t ^ (k + 1) := by simp only [hd, hk, zpow_add₀ ht, zpow_natCast]
        rw [this, mul_pow]
        field_simp [pow_ne_zero m (aux_sym_6653 b)]
      simp only [e]
      have := (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (x := t ^ (k + 1))
        (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) aux_sym_799 (Nat.succ_ne_zero k))).mul_const ((aux_sym_8813 * Y * Q) a b)
      simpa using this
  have hc : Continuous fun M : aux_sym_5046 n K => Q * M * aux_sym_8813 :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  have hX' : Tendsto (fun m => lm ^ m * Y * Λ m) atTop (𝓝 (Q * matrixDef_108 w (aux_sym_8813 * Y * Q) * aux_sym_8813)) := by
    have := (hc.tendsto _).comp hT
    simpa only [Function.comp_def, aux_eq_lem_4155 hQ] using this
  intro x
  have hFc : Continuous fun M : aux_sym_5046 n K => M * ad L K x - ad L K (M *ᵥ x) * M :=
    (continuous_id.matrix_mul continuous_const).sub ((continuous_lem_163 L x).matrix_mul continuous_id)
  have h_step_17064 := (hFc.tendsto _).comp hX'
  have h_step_33952 : Tendsto (fun m => (lm ^ m * Y * Λ m) * ad L K x - ad L K ((lm ^ m * Y * Λ m) *ᵥ x) * (lm ^ m * Y * Λ m))
      atTop (𝓝 0) := by
    simp only [fun m => sub_eq_zero.2 (hX m x)]
    exact tendsto_const_nhds
  exact sub_eq_zero.1 (tendsto_nhds_unique h_step_17064 h_step_33952)

end

section
variable {n : ℕ} {K : Type} [NormedField K]

theorem aux_le_lem_5819 {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ (n : ℝ) * (a * b) :=
  mul_nonneg (Nat.cast_nonneg _) (mul_nonneg ha hb)

theorem aux_lem_25013 {a b : ℝ} {X Y : aux_sym_5046 n K} (ha : 0 ≤ a) (hX : aux_sym_8252 a X) (hY : aux_sym_8252 b Y) :
    aux_sym_8252 ((n : ℝ) * (a * b)) (X * Y) := by
  intro i j
  rw [mul_apply]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖X i k * Y k j‖ ≤ ∑ _k : Fin n, a * b := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]; exact mul_le_mul (hX i k) (hY k j) (norm_nonneg _) ha
    _ = (n : ℝ) * (a * b) := by simp

theorem aux_lem_12629 {a b : ℝ} {X Y : aux_sym_5046 n K} (hX : aux_sym_8252 a X) (hY : aux_sym_8252 b Y) : aux_sym_8252 (a + b) (X + Y) := fun i j => by
  rw [Matrix.add_apply]; exact (norm_add_le _ _).trans (add_le_add (hX i j) (hY i j))

theorem aux_lem_18003 {a b : ℝ} {X : aux_sym_5046 n K} (hX : aux_sym_8252 a X) (hab : a ≤ b) : aux_sym_8252 b X := fun i j => (hX i j).trans hab

theorem norm_sum_lem (X : aux_sym_5046 n K) : aux_sym_8252 (∑ i, ∑ j, ‖X i j‖) X := fun i j =>
  (Finset.single_le_sum (f := fun j => ‖X i j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun i => ∑ j, ‖X i j‖) (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_univ i))

theorem norm_sum_le_lem_4 (X : aux_sym_5046 n K) : 0 ≤ ∑ i, ∑ j, ‖X i j‖ :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem aux_lem_31605 (w : Fin n → ℤ) {c : ℝ} {M : aux_sym_5046 n K} (hc : 0 ≤ c) (hM : aux_sym_8252 c M) : aux_sym_8252 c (matrixDef_108 w M) := fun a b => by
  simp only [matrixDef_108, of_apply]
  split_ifs with h
  · exact hM a b
  · simpa using hc

theorem sum_mem_of_finset_lem_3 {ι : Type} (s : Finset ι) (c : ι → ℝ) (X : ι → aux_sym_5046 n K) (h : ∀ i ∈ s, aux_sym_8252 (c i) (X i)) :
    aux_sym_8252 (∑ i ∈ s, c i) (∑ i ∈ s, X i) := fun a b => by
  rw [Matrix.sum_apply]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => h i hi a b)

theorem aux_eq_zero_lem_1418 {F : Type} [Field F] (A : aux_sym_5046 n F) (hA : IsNilpotent A) : A ^ n = 0 := by
  have h1 := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA
  have h2 : A.charpoly = Polynomial.X ^ Fintype.card (Fin n) := sub_eq_zero.1 h1.eq_zero
  have h3 := Matrix.aeval_self_charpoly A
  rw [h2, map_pow, Polynomial.aeval_X, Fintype.card_fin] at h3
  exact h3

theorem norm_exp_le_lem_14 [CharZero K] (A : aux_sym_5046 n K) (hA : A ^ n = 0) : ∃ aux_sym_1549 : ℝ, 0 ≤ aux_sym_1549 ∧ ∀ (R : ℝ) (s : K), 1 ≤ R →
    ‖s‖ ≤ R → aux_sym_8252 (aux_sym_1549 * R ^ n) (IsNilpotent.exp (s • A)) := by
  let c : ℕ → ℝ := fun i => ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * ∑ p, ∑ q, ‖(A ^ i) p q‖
  have hc : ∀ i, 0 ≤ c i := fun i => mul_nonneg (norm_nonneg _) (norm_sum_le_lem_4 _)
  refine ⟨∑ i ∈ Finset.range n, c i, Finset.sum_nonneg fun i _ => hc i, fun R s hR hs => ?_⟩
  have hsn : (s • A) ^ n = 0 := by rw [smul_pow, hA, smul_zero]
  rw [IsNilpotent.exp_eq_sum hsn, Finset.sum_mul]
  refine sum_mem_of_finset_lem_3 _ _ _ fun i hi => ?_
  intro p q
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, Rat.smul_def, smul_eq_mul, norm_mul, norm_mul, norm_pow]
  have hi' : i ≤ n := (Finset.mem_range.1 hi).le
  have h1 : ‖s‖ ^ i ≤ R ^ n :=
    (pow_le_pow_left₀ (norm_nonneg _) hs i).trans (pow_le_pow_right₀ hR hi')
  have h2 : ‖(A ^ i) p q‖ ≤ ∑ p, ∑ q, ‖(A ^ i) p q‖ := norm_sum_lem _ p q
  calc ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * (‖s‖ ^ i * ‖(A ^ i) p q‖)
      ≤ ‖(((i.factorial : ℚ)⁻¹ : ℚ) : K)‖ * (R ^ n * ∑ p, ∑ q, ‖(A ^ i) p q‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (norm_nonneg _) (pow_nonneg (zero_le_one.trans hR) _))
          (norm_nonneg _)
    _ = c i * R ^ n := by simp only [c]; ring

theorem norm_lem_23 (w : Fin n → ℤ) (t : K) (ht : t ≠ 0) (aux_sym_799 : ‖t‖ ≤ 1) (M : aux_sym_5046 n K) (aux_sym_10764 : auxDef_5934 w M) (c : ℝ)
    (hc : aux_sym_8252 c M) (m : ℕ) :
    aux_sym_8252 (‖t‖ ^ m * c) (diagonal (fun b => (t ^ (w b)) ^ m) * M * diagonal (fun b => ((t ^ (w b)) ^ m)⁻¹) -
      matrixDef_108 w M) := by
  intro a b
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc a b)
  have hm0 : 0 ≤ ‖t‖ ^ m * c := mul_nonneg (pow_nonneg (norm_nonneg _) _) hc0
  simp only [Matrix.sub_apply, mul_diagonal, diagonal_mul, matrixDef_108, of_apply]
  rcases lt_trichotomy (w a) (w b) with hab | hab | hab
  · rw [aux_eq_lem_4530 hab.ne, aux_sym_10764 a b hab]; simpa using hm0
  · rw [aux_eq_lem_6320 hab, hab, mul_comm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (zpow_ne_zero _ ht)), one_mul,
      sub_self, norm_zero]
    exact hm0
  · rw [aux_eq_lem_4530 hab.ne']
    obtain ⟨k, hk⟩ : ∃ k : ℕ, w a = w b + ((k + 1 : ℕ) : ℤ) := ⟨(w a - w b - 1).toNat, by omega⟩
    have e : (t ^ w a) ^ m * M a b * ((t ^ w b) ^ m)⁻¹ = (t ^ (k + 1)) ^ m * M a b := by
      rw [hk, zpow_add₀ ht, zpow_natCast, mul_pow]
      field_simp [pow_ne_zero m (zpow_ne_zero (w b) ht)]
    rw [e, sub_zero, norm_mul, norm_pow, norm_pow, ← pow_mul]
    exact mul_le_mul (pow_le_pow_of_le_one (norm_nonneg _) aux_sym_799 (Nat.le_mul_of_pos_left m (Nat.succ_pos k)))
      (hc a b) (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)

end

section
variable {n : ℕ} (L : MatrixSumStruct n)

theorem norm_exp_le_of_submodule_lem {l : ℕ} [Fact l.Prime] (h Z : aux_sym_3583 n ℚ_[l]) (𝔰 : Submodule ℚ_[l] (aux_sym_3583 n ℚ_[l])) (T lam : aux_sym_5046 n ℚ_[l])
    (e : ℕ) (he : 0 < e) {Q aux_sym_8813 : aux_sym_5046 n ℚ_[l]} (hQ : Q * aux_sym_8813 = 1) (hQ' : aux_sym_8813 * Q = 1) (w : Fin n → ℤ)
    (hD : aux_sym_8813 * ad L ℚ_[l] h * Q = diagonal fun b => (w b : ℚ_[l]))
    (hL : aux_sym_8813 * lam * Q = diagonal fun b => ((l : ℚ_[l]) ^ e) ^ (w b)) (aux_sym_6910 : auxDef_13182 L lam)
    (hT : AuxNs120 L T) (h_step_6216 : T *ᵥ h = h) (hTs : ∀ a ∈ 𝔰, T *ᵥ a = a) (aux_sym_5944 : Z ∈ 𝔰)
    (h_step_5775 : IsNilpotent (ad L ℚ_[l] Z)) :
    ∃ C : ℝ, ∀ ϑ : aux_sym_5046 n ℚ_[l], AuxNs120 L ϑ → aux_sym_8252 1 ϑ → aux_sym_8252 1 ϑ⁻¹ → ϑ ∈ matrixSubmoduleSubalgebraDef hQ hQ' w 𝔰 →
      ϑ⁻¹ ∈ matrixSubmoduleSubalgebraDef hQ hQ' w 𝔰 → ∀ (B : ℕ) (s : ℚ_[l]), ‖s‖ ≤ (l : ℝ) ^ B →
      aux_sym_8252 C ((IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ) * T *
        (IsNilpotent.exp (s • ad L ℚ_[l] Z) * lam ^ (2 * n * B) * ϑ)⁻¹) := by
  set t : ℚ_[l] := (l : ℚ_[l]) ^ e with h_step_40009
  have aux_sym_2961 : (1 : ℝ) < l := by exact_mod_cast (Fact.out : l.Prime).one_lt
  have h_step_17229 : (0 : ℝ) < l := zero_lt_one.trans aux_sym_2961
  have hnl : ‖(l : ℚ_[l])‖ = (l : ℝ)⁻¹ := Padic.norm_p
  have hnt : ‖t‖ = ((l : ℝ)⁻¹) ^ e := by rw [h_step_40009, norm_pow, hnl]
  have aux_sym_9449 : t ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)
  have h_step_1022 : (l : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ aux_sym_2961
  have aux_sym_799 : ‖t‖ < 1 := by rw [hnt]; exact pow_lt_one₀ (inv_nonneg.2 h_step_17229.le) h_step_1022 he.ne'
  have aux_sym_3877 : ‖t‖ ≤ (l : ℝ)⁻¹ := by
    rw [hnt]; exact pow_le_of_le_one (inv_nonneg.2 h_step_17229.le) h_step_1022.le he.ne'
  have aux_sym_812 : T * ad L ℚ_[l] h = ad L ℚ_[l] h * T := by have := hT.2 h; rwa [h_step_6216] at this
  have h_step_54371 : ∀ a b, w a ≠ w b → (aux_sym_8813 * T * Q) a b = 0 := by
    intro a b hab
    have e1 := congrArg (fun X => aux_sym_8813 * X * Q) aux_sym_812
    simp only [aux_eq_lem_14893 hQ, hD] at e1
    have e2 := congrFun (congrFun e1 a) b
    simp only [mul_diagonal, diagonal_mul] at e2
    have h0 : ((w a : ℚ_[l]) - w b) ≠ 0 := by rw [sub_ne_zero]; exact_mod_cast hab
    have aux_sym_7858 : ((w a : ℚ_[l]) - w b) * (aux_sym_8813 * T * Q) a b = 0 := by linear_combination -e2
    exact (mul_eq_zero.1 aux_sym_7858).resolve_left h0
  have h_step_27500 : auxDef_5934 w (aux_sym_8813 * T * Q) := fun a b hab => h_step_54371 a b hab.ne
  have h_step_26571 : matrixDef_108 w (aux_sym_8813 * T * Q) = aux_sym_8813 * T * Q := by
    ext a b; simp only [matrixDef_108, of_apply]
    split_ifs with hab
    · rfl
    · exact (h_step_54371 a b hab).symm
  obtain ⟨aux_sym_1549, hCE, hE⟩ := norm_exp_le_lem_14 (ad L ℚ_[l] Z) (aux_eq_zero_lem_1418 _ h_step_5775)
  have h_step_36346 := norm_sum_le_lem_4 Q
  have h_step_48383 := norm_sum_le_lem_4 aux_sym_8813
  have h_step_14040 := norm_sum_le_lem_4 T
  set aux_sym_5078 := ∑ i, ∑ j, ‖Q i j‖
  set h_step_22264 := ∑ i, ∑ j, ‖aux_sym_8813 i j‖
  set aux_sym_10075 := ∑ i, ∑ j, ‖T i j‖
  have hc1 : 0 ≤ (n : ℝ) * (n * (n * (h_step_22264 * 1) * aux_sym_10075) * 1) :=
    aux_le_lem_5819 (aux_le_lem_5819 (aux_le_lem_5819 h_step_48383 zero_le_one) h_step_14040) zero_le_one
  set aux_sym_2906 : ℝ := (n : ℝ) * ((n : ℝ) * ((n : ℝ) * ((n : ℝ) * (h_step_22264 * 1) * aux_sym_10075) * 1) * aux_sym_5078)
  have h_step_44954 : 0 ≤ aux_sym_2906 := aux_le_lem_5819 hc1 h_step_36346
  set K1 : ℝ := (n : ℝ) * ((n : ℝ) * (aux_sym_5078 * aux_sym_2906) * h_step_22264)
  have hK1 : 0 ≤ K1 := aux_le_lem_5819 (aux_le_lem_5819 h_step_36346 h_step_44954) h_step_48383
  refine ⟨K1 + (n : ℝ) * ((n : ℝ) * (aux_sym_1549 * K1) * aux_sym_1549), ?_⟩
  intro ϑ aux_sym_4395 hb1 hb2 h_step_13310 h_step_21644 B s hs
  set R : ℝ := (l : ℝ) ^ B with h_step_40938
  have hR : 1 ≤ R := one_le_pow₀ aux_sym_2961.le
  set m := 2 * n * B with hm
  set A := ad L ℚ_[l] Z
  have hAn : A ^ n = 0 := aux_eq_zero_lem_1418 _ h_step_5775
  have hnil : IsNilpotent (s • A) := ⟨n, by rw [smul_pow, hAn, smul_zero]⟩
  set E := IsNilpotent.exp (s • A)
  set E' := IsNilpotent.exp (-(s • A))
  have h_step_266 : E * E' = 1 := IsNilpotent.exp_mul_exp_neg_self hnil
  have h_step_8288 : aux_sym_8252 (aux_sym_1549 * R ^ n) E := hE R s hR hs
  have h_step_11273 : aux_sym_8252 (aux_sym_1549 * R ^ n) E' := by
    show aux_sym_8252 _ (IsNilpotent.exp (-(s • A)))
    rw [← neg_smul]; exact hE R (-s) hR (by rwa [norm_neg])
  have h_step_2265 : IsUnit ϑ.det := (Matrix.isUnit_iff_isUnit_det ϑ).1 aux_sym_4395.1
  have h_step_1175 : ϑ * ϑ⁻¹ = 1 := Matrix.mul_nonsing_inv ϑ h_step_2265
  have h_step_40459 : ϑ⁻¹ * ϑ = 1 := Matrix.nonsing_inv_mul ϑ h_step_2265
  set d : Fin n → ℚ_[l] := fun b => t ^ (w b) with hd
  have aux_sym_6653 : ∀ b, d b ≠ 0 := fun b => zpow_ne_zero _ aux_sym_9449
  have h_step_46365 : lam = Q * diagonal d * aux_sym_8813 := by rw [← hL, aux_eq_lem_4155 hQ]
  have h_step_50466 : ∀ D1 D2 : Fin n → ℚ_[l], Q * diagonal D1 * aux_sym_8813 * (Q * diagonal D2 * aux_sym_8813) = Q * diagonal (D1 * D2) * aux_sym_8813 := by
    intro D1 D2
    rw [show Q * diagonal D1 * aux_sym_8813 * (Q * diagonal D2 * aux_sym_8813) = Q * (diagonal D1 * (aux_sym_8813 * Q) * diagonal D2) * aux_sym_8813 by
      simp only [mul_assoc], hQ', mul_one, diagonal_mul_diagonal]
    rfl
  have aux_sym_5406 : lam ^ m = Q * diagonal (fun b => d b ^ m) * aux_sym_8813 := by
    induction m with
    | zero => simp [hQ]
    | succ k ih =>
      rw [pow_succ, ih, h_step_46365, h_step_50466]
      have aux_sym_755 : ((fun b => d b ^ k) * d) = fun b => d b ^ (k + 1) := by
        funext b; simp only [Pi.mul_apply, pow_succ]
      rw [aux_sym_755]
  set Λ := Q * diagonal (fun b => (d b ^ m)⁻¹) * aux_sym_8813
  have h1 : lam ^ m * Λ = 1 := by
    rw [aux_sym_5406, h_step_50466]
    have aux_sym_6595 : ((fun b => d b ^ m) * fun b => (d b ^ m)⁻¹) = fun _ => (1 : ℚ_[l]) := by
      funext b; exact mul_inv_cancel₀ (pow_ne_zero _ (aux_sym_6653 b))
    rw [aux_sym_6595, diagonal_one, mul_one, hQ]
  have h_step_30961 : (E * lam ^ m * ϑ)⁻¹ = ϑ⁻¹ * (Λ * E') := by
    rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv h1, Matrix.inv_eq_right_inv h_step_266]
  rw [h_step_30961]
  set Y := ϑ * T * ϑ⁻¹ with h_step_47949
  have e1 : E * lam ^ m * ϑ * T * (ϑ⁻¹ * (Λ * E')) = E * (lam ^ m * Y * Λ) * E' := by
    simp only [h_step_47949, mul_assoc]
  rw [e1]
  have h_step_7207 : auxDef_13182 L ϑ := aux_sym_4395.2
  have h_step_8867 : auxDef_13182 L ϑ⁻¹ := aux_lem_18149 L h_step_7207 h_step_1175 h_step_40459
  have h_step_10434 : auxDef_13182 L Y := aux_lem_9403 L (aux_lem_9403 L h_step_7207 hT.2) h_step_8867
  have h_step_50527 : aux_sym_8813 * Y * Q = (aux_sym_8813 * ϑ * Q) * (aux_sym_8813 * T * Q) * (aux_sym_8813 * ϑ⁻¹ * Q) := by
    simp only [h_step_47949, aux_eq_lem_14893 hQ]
  have h_step_3225 : auxDef_5934 w (aux_sym_8813 * Y * Q) := by
    rw [h_step_50527]; exact aux_lem_29674 (aux_lem_29674 h_step_13310.1 h_step_27500) h_step_21644.1
  set aux_sym_3415 := Q * matrixDef_108 w (aux_sym_8813 * Y * Q) * aux_sym_8813 with h_step_8026
  have h_step_32685 : auxDef_13182 L aux_sym_3415 := of_norm_lem_30 L hQ hQ' w t aux_sym_9449 aux_sym_799 lam hL aux_sym_6910 Y h_step_10434 h_step_3225
  set z := Q * matrixDef_108 w (aux_sym_8813 * ϑ * Q) * aux_sym_8813
  set z' := Q * matrixDef_108 w (aux_sym_8813 * ϑ⁻¹ * Q) * aux_sym_8813
  have h_step_13109 : aux_sym_3415 = z * T * z' := by
    have aux_sym_8197 : z * T * z' = Q * (matrixDef_108 w (aux_sym_8813 * ϑ * Q) * (aux_sym_8813 * T * Q) * matrixDef_108 w (aux_sym_8813 * ϑ⁻¹ * Q)) * aux_sym_8813 := by
      simp only [z, z', mul_assoc]
    rw [aux_sym_8197, h_step_8026, h_step_50527, aux_eq_lem_5420 (aux_lem_29674 h_step_13310.1 h_step_27500) h_step_21644.1, aux_eq_lem_5420 h_step_13310.1 h_step_27500, h_step_26571]
  have h_step_45611 : z * z' = 1 := by
    have h_step_33036 : z * z' = Q * (matrixDef_108 w (aux_sym_8813 * ϑ * Q) * matrixDef_108 w (aux_sym_8813 * ϑ⁻¹ * Q)) * aux_sym_8813 := by
      calc z * z' = Q * matrixDef_108 w (aux_sym_8813 * ϑ * Q) * (aux_sym_8813 * Q) * matrixDef_108 w (aux_sym_8813 * ϑ⁻¹ * Q) * aux_sym_8813 := by
            simp only [z, z', mul_assoc]
        _ = _ := by rw [hQ', mul_one]; simp only [mul_assoc]
    have aux_sym_8291 := aux_eq_lem_14008 w (1 : ℚ_[l])
    rw [one_smul] at aux_sym_8291
    rw [h_step_33036, ← aux_eq_lem_5420 h_step_13310.1 h_step_21644.1, ← aux_eq_lem_14893 hQ, h_step_1175, mul_one, hQ', aux_sym_8291, mul_one, hQ]
  have h_step_23569 : aux_sym_3415 *ᵥ Z = Z := by
    have h_step_3610 : z' *ᵥ Z ∈ 𝔰 := h_step_21644.2 Z aux_sym_5944
    rw [h_step_13109, ← mulVec_mulVec, ← mulVec_mulVec, hTs _ h_step_3610, mulVec_mulVec, h_step_45611, one_mulVec]
  have hcomm : Commute aux_sym_3415 A := by
    show aux_sym_3415 * A = A * aux_sym_3415
    rw [h_step_32685 Z, h_step_23569]
  have h_step_5389 : Commute aux_sym_3415 E := by
    show Commute aux_sym_3415 (IsNilpotent.exp (s • A))
    rw [IsNilpotent.exp_eq_sum (k := n) (by rw [smul_pow, hAn, smul_zero])]
    exact Commute.sum_right _ _ _ fun i _ => ((hcomm.smul_right s).pow_right i).smul_right _
  set h_step_17954 := lam ^ m * Y * Λ with h_step_29151
  have hXm : h_step_17954 = aux_sym_3415 + Q * (aux_sym_8813 * h_step_17954 * Q - matrixDef_108 w (aux_sym_8813 * Y * Q)) * aux_sym_8813 := by
    rw [mul_sub, sub_mul, aux_eq_lem_4155 hQ]; exact (add_sub_cancel _ _).symm
  have hsplit : E * h_step_17954 * E' = aux_sym_3415 + E * (Q * (aux_sym_8813 * h_step_17954 * Q - matrixDef_108 w (aux_sym_8813 * Y * Q)) * aux_sym_8813) * E' := by
    conv_lhs => rw [hXm]
    rw [mul_add, add_mul, ← h_step_5389.eq, mul_assoc aux_sym_3415, h_step_266, mul_one]
  rw [hsplit]
  have h_step_10177 : aux_sym_8252 aux_sym_2906 (aux_sym_8813 * Y * Q) := by
    rw [show aux_sym_8813 * Y * Q = aux_sym_8813 * ϑ * T * ϑ⁻¹ * Q by simp only [h_step_47949, mul_assoc]]
    exact aux_lem_25013 hc1 (aux_lem_25013 (aux_le_lem_5819 (aux_le_lem_5819 h_step_48383 zero_le_one) h_step_14040)
      (aux_lem_25013 (aux_le_lem_5819 h_step_48383 zero_le_one) (aux_lem_25013 h_step_48383 (norm_sum_lem aux_sym_8813) hb1) (norm_sum_lem T)) hb2) (norm_sum_lem Q)
  have h_step_49803 : aux_sym_8252 K1 aux_sym_3415 :=
    aux_lem_25013 (aux_le_lem_5819 h_step_36346 h_step_44954) (aux_lem_25013 h_step_36346 (norm_sum_lem Q) (aux_lem_31605 w h_step_44954 h_step_10177)) (norm_sum_lem aux_sym_8813)
  have h_step_22640 : 0 ≤ ‖t‖ ^ m := pow_nonneg (norm_nonneg _) _
  have hpr : aux_sym_8813 * h_step_17954 * Q = diagonal (fun b => d b ^ m) * (aux_sym_8813 * Y * Q) * diagonal (fun b => (d b ^ m)⁻¹) := by
    rw [h_step_29151, aux_eq_lem_14893 hQ, aux_eq_lem_14893 hQ, aux_sym_5406, aux_eq_lem_6601 hQ', aux_eq_lem_6601 hQ']
  have h_step_46571 : aux_sym_8252 (‖t‖ ^ m * aux_sym_2906) (aux_sym_8813 * h_step_17954 * Q - matrixDef_108 w (aux_sym_8813 * Y * Q)) := by
    rw [hpr]; exact norm_lem_23 w t aux_sym_9449 aux_sym_799.le _ h_step_3225 aux_sym_2906 h_step_10177 m
  have h_step_39649 := aux_lem_25013 (aux_le_lem_5819 h_step_36346 (mul_nonneg h_step_22640 h_step_44954)) (aux_lem_25013 h_step_36346 (norm_sum_lem Q) h_step_46571) (norm_sum_lem aux_sym_8813)
  have h_step_30850 : 0 ≤ (n : ℝ) * ((n : ℝ) * (aux_sym_5078 * (‖t‖ ^ m * aux_sym_2906)) * h_step_22264) :=
    aux_le_lem_5819 (aux_le_lem_5819 h_step_36346 (mul_nonneg h_step_22640 h_step_44954)) h_step_48383
  have h_step_38496 : 0 ≤ aux_sym_1549 * R ^ n := mul_nonneg hCE (pow_nonneg (zero_le_one.trans hR) _)
  have h_step_28118 := aux_lem_25013 (aux_le_lem_5819 h_step_38496 h_step_30850) (aux_lem_25013 h_step_38496 h_step_8288 h_step_39649) h_step_11273
  refine aux_lem_18003 (aux_lem_12629 h_step_49803 h_step_28118) (add_le_add le_rfl ?_)
  have h_step_10213 : R ^ n * R ^ n = (l : ℝ) ^ m := by
    rw [h_step_40938, ← pow_mul, ← pow_add, hm]; congr 1; ring
  have hρ : ‖t‖ ^ m * (R ^ n * R ^ n) ≤ 1 := by
    rw [h_step_10213]
    calc ‖t‖ ^ m * (l : ℝ) ^ m ≤ ((l : ℝ)⁻¹) ^ m * (l : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) aux_sym_3877 m) (pow_nonneg h_step_17229.le _)
      _ = 1 := by rw [← mul_pow, inv_mul_cancel₀ h_step_17229.ne', one_pow]
  have hfac : 0 ≤ (n : ℝ) * ((n : ℝ) * (aux_sym_1549 * K1) * aux_sym_1549) := aux_le_lem_5819 (aux_le_lem_5819 hCE hK1) hCE
  calc (n : ℝ) * ((n : ℝ) * (aux_sym_1549 * R ^ n * ((n : ℝ) * ((n : ℝ) * (aux_sym_5078 * (‖t‖ ^ m * aux_sym_2906)) * h_step_22264))) * (aux_sym_1549 * R ^ n))
      = (n : ℝ) * ((n : ℝ) * (aux_sym_1549 * K1) * aux_sym_1549) * (‖t‖ ^ m * (R ^ n * R ^ n)) := by simp only [K1]; ring
    _ ≤ (n : ℝ) * ((n : ℝ) * (aux_sym_1549 * K1) * aux_sym_1549) * 1 := mul_le_mul_of_nonneg_left hρ hfac
    _ = _ := mul_one _

end

section
variable {n : ℕ} (L : MatrixSumStruct n) {K : Type} [Field K] [CharZero K]

theorem iff_of_submodule_lem_3 {Q aux_sym_8813 : aux_sym_5046 n K} (hQ : Q * aux_sym_8813 = 1) (hQ' : aux_sym_8813 * Q = 1) (w : Fin n → ℤ)
    (s : Submodule K (aux_sym_3583 n K)) (X : aux_sym_5046 n K) :
    X ∈ matrixSubmoduleSubalgebraDef hQ hQ' w s ↔ (auxDef_5934 w (aux_sym_8813 * X * Q) ∧ ∀ v ∈ s, (Q * matrixDef_108 w (aux_sym_8813 * X * Q) * aux_sym_8813) *ᵥ v ∈ s) :=
  Iff.rfl

theorem mem_of_submodule_lem_45 {Q aux_sym_8813 : aux_sym_5046 n K} (hQ : Q * aux_sym_8813 = 1) (hQ' : aux_sym_8813 * Q = 1) (w : Fin n → ℤ) (h : aux_sym_3583 n K)
    (hD : aux_sym_8813 * ad L K h * Q = diagonal fun b => (w b : K)) (s : Submodule K (aux_sym_3583 n K)) (x : aux_sym_3583 n K)
    (hx : ad L K h *ᵥ x = ((0 : ℤ) : K) • x) (hxn : ∀ b ∈ s, ad L K b *ᵥ x ∈ s) :
    ad L K x ∈ matrixSubmoduleSubalgebraDef hQ hQ' w s := by
  have aux_sym_8921 := aux_ne_zero_lem_148 L hQ w h hD 0 x hx
  have hm : matrixDef_108 w (aux_sym_8813 * ad L K x * Q) = aux_sym_8813 * ad L K x * Q := by
    ext a b; simp only [matrixDef_108, of_apply]
    split_ifs with hab
    · rfl
    · by_contra aux_sym_8036
      exact hab (by have := aux_sym_8921 a b (Ne.symm aux_sym_8036); omega)
  rw [iff_of_submodule_lem_3]
  refine ⟨fun a b hab => ?_, fun v aux_sym_6589 => ?_⟩
  · by_contra aux_sym_8036
    have := aux_sym_8921 a b aux_sym_8036
    omega
  · rw [hm, aux_eq_lem_4155 hQ, aux_sym_6671.L.aux_eq_lem_10312]
    exact s.neg_mem (hxn v aux_sym_6589)

theorem mem_of_submodule_lem_121 {Q aux_sym_8813 : aux_sym_5046 n K} (hQ : Q * aux_sym_8813 = 1) (hQ' : aux_sym_8813 * Q = 1) (w : Fin n → ℤ) (h : aux_sym_3583 n K)
    (hD : aux_sym_8813 * ad L K h * Q = diagonal fun b => (w b : K)) (s : Submodule K (aux_sym_3583 n K)) (i : ℤ) (hi : 0 < i)
    (x : aux_sym_3583 n K) (hx : ad L K h *ᵥ x = (i : K) • x) : ad L K x ∈ matrixSubmoduleSubalgebraDef hQ hQ' w s := by
  have aux_sym_8921 := aux_ne_zero_lem_148 L hQ w h hD i x hx
  have hm : matrixDef_108 w (aux_sym_8813 * ad L K x * Q) = 0 := by
    ext a b; simp only [matrixDef_108, of_apply, Matrix.zero_apply]
    split_ifs with hab
    · by_contra aux_sym_8036
      have := aux_sym_8921 a b aux_sym_8036
      omega
    · rfl
  rw [iff_of_submodule_lem_3]
  refine ⟨fun a b hab => ?_, fun v _ => ?_⟩
  · by_contra aux_sym_8036
    have := aux_sym_8921 a b aux_sym_8036
    omega
  · rw [hm, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_mulVec]
    exact s.zero_mem

end

theorem aux_lem_17076 : auxDef_9143 := by
  intro n L l _ h Z 𝔰 T lam e he hfx aux_sym_6910 hT hTs aux_sym_5944 h_step_5775
  obtain ⟨v, w, hw⟩ := mem_of_i_sup_lem L h hfx
  have aux_sym_6589 : ∀ b, ad L ℚ_[l] h *ᵥ v b = (w b : ℚ_[l]) • v b := fun b => Module.End.mem_eigenspace_iff.1 (hw b)
  obtain ⟨Q, aux_sym_8813, hQ, hQ', hcol⟩ := aux_eq_lem_13470 v
  have hD : aux_sym_8813 * ad L ℚ_[l] h * Q = diagonal fun b => (w b : ℚ_[l]) :=
    aux_eq_lem_15895 hQ' _ _ fun b => by rw [hcol]; exact aux_sym_6589 b
  have hlv : ∀ b, lam *ᵥ v b = ((l : ℚ_[l]) ^ e) ^ (w b) • v b := fun b => aux_sym_6910 (w b) (v b) (hw b)
  have hL : aux_sym_8813 * lam * Q = diagonal fun b => ((l : ℚ_[l]) ^ e) ^ (w b) :=
    aux_eq_lem_15895 hQ' _ _ fun b => by rw [hcol]; exact hlv b
  have h_step_41702 : auxDef_13182 L lam :=
    aux_lem_14841 L v w h aux_sym_6589 _ (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : l.Prime).ne_zero)) lam hlv
  have h_step_6216 : T *ᵥ h = h := hTs h (Set.mem_insert _ _)
  have h_step_14472 : ∀ a ∈ 𝔰, T *ᵥ a = a := fun a ha => hTs a (Set.mem_insert_of_mem _ ha)
  obtain ⟨C, hC⟩ := norm_exp_le_of_submodule_lem L h Z 𝔰 T lam e he hQ hQ' w hD hL h_step_41702 hT h_step_6216 h_step_14472 aux_sym_5944 h_step_5775
  have hS : (wt L h 0 ⊓ aux_sym_9307 L 𝔰 ⊔ ⨆ i > 0, wt L h i) ≤
      (Subalgebra.toSubmodule (matrixSubmoduleSubalgebraDef hQ hQ' w 𝔰)).comap (aux_sym_6671.L.aux_sym_5248 L ℚ_[l]) := by
    refine sup_le ?_ (iSup₂_le fun i hi => ?_)
    · intro x hx
      rw [Submodule.mem_inf] at hx
      have hx0 : ad L ℚ_[l] h *ᵥ x = ((0 : ℤ) : ℚ_[l]) • x := Module.End.mem_eigenspace_iff.1 hx.1
      have hxn : ∀ b ∈ 𝔰, ad L ℚ_[l] b *ᵥ x ∈ 𝔰 := by
        intro b hb
        have h2 := hx.2
        simp only [aux_sym_9307, Submodule.mem_iInf] at h2
        exact h2 b hb
      show aux_sym_6671.L.aux_sym_5248 L ℚ_[l] x ∈ matrixSubmoduleSubalgebraDef hQ hQ' w 𝔰
      rw [← aux_sym_6671.L.aux_eq_lem_15803]
      exact mem_of_submodule_lem_45 L hQ hQ' w h hD 𝔰 x hx0 hxn
    · intro x hx
      have hxi : ad L ℚ_[l] h *ᵥ x = (i : ℚ_[l]) • x := Module.End.mem_eigenspace_iff.1 hx
      show aux_sym_6671.L.aux_sym_5248 L ℚ_[l] x ∈ matrixSubmoduleSubalgebraDef hQ hQ' w 𝔰
      rw [← aux_sym_6671.L.aux_eq_lem_15803]
      exact mem_of_submodule_lem_121 L hQ hQ' w h hD 𝔰 i hi x hxi
  have hsub : Algebra.adjoin ℚ_[l] (ad L ℚ_[l] '' ↑(wt L h 0 ⊓ aux_sym_9307 L 𝔰 ⊔ ⨆ i > 0, wt L h i)) ≤
      matrixSubmoduleSubalgebraDef hQ hQ' w 𝔰 := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨x, hx, rfl⟩
    have h3 := hS hx
    rw [Submodule.mem_comap, ← aux_sym_6671.L.aux_eq_lem_15803] at h3
    exact h3
  refine ⟨C, fun ϑ hK hadj B s hs => ?_⟩
  exact hC ϑ hK.1 hK.2.1 hK.2.2 (hsub (hadj ϑ (Set.mem_insert _ _)))
    (hsub (hadj ϑ⁻¹ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))) B s (by exact_mod_cast hs)

end aux_sym_6671.E7
