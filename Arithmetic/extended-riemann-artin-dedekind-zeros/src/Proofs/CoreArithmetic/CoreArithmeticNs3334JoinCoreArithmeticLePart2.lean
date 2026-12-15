module

public import Proofs.MatrixLinear.CoreArithmeticNs3334CoeffLe120
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart6

@[expose] public section

open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
open CoreArithmeticNs170.Sub

theorem core_arithmetic_le_lem_5938 (M : CoreArithmeticNs3730.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.toCoreArithmeticNs170.Sub μ}
    (hX : Z ≤ X ⊔ K) (hY : Z ≤ Y ⊔ K) :
    M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have e : M.rel X K = M.rel X (Z ⊔ K) + M.rel Z K := by
    rw [← M.matrix_linear_eq_lem_12718 X K, show X ⊔ K = X ⊔ (Z ⊔ K) from le_antisymm
      (sup_le_sup_left le_sup_right _) (sup_le le_sup_left (sup_le hX le_sup_right)),
      M.rel_add le_sup_right le_sup_right, M.matrix_linear_eq_lem_12718, M.matrix_linear_eq_lem_12718]
  rw [e, add_right_comm]
  gcongr
  calc _ ≤ _ := M.convex_measure_le_lem_2974 _ (Y ⊔ K) _
    _ = M.rel X (Y ⊔ K) + M.rel Y K := by
      rw [M.matrix_linear_eq_lem_12718, ← M.matrix_linear_eq_lem_12718 (X ⊔ Y), ← M.matrix_linear_eq_lem_12718 X, sup_assoc, ← sup_assoc Y,
        sup_idem]
    _ ≤ _ := by gcongr; exact M.convex_measure_le_lem_3936 _ (sup_le hY le_sup_right)

theorem core_arithmetic_le_of_exp_lem_16 {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) :
    x ≤ y := by
  by_contra hxy
  have hd : 0 < x - y := by linarith
  obtain ⟨v, abs_sum_le_lem_246, core_arithmetic_eq_lem_15176⟩ : ∃ v ≥ (0 : ℝ), v * (x - y) = |c| :=
    ⟨|c| / (x - y), by positivity, div_mul_cancel₀ _ hd.ne'⟩
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) hd.le
  nlinarith [h v abs_sum_le_lem_246, le_abs_self c]

variable {C R C' R' : Type}

def CoreArithmeticJoinNs (r₁ : PolynomialRingsNs2058 C R) (r₂ : PolynomialRingsNs2058 C' R') (r : PolynomialRingsNs2058 (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (m ⊗ₖ m') = r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ]
  [Fintype μ'] [DecidableEq μ] [DecidableEq μ']

def IsMatrixExpCardLePred (r : PolynomialRingsNs2058 C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (Sum.elim (core_arithmetic_eq_of_matrix_lem_476 c a) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ => c₀))
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 a) v + Fintype.card μ

def CoreArithmeticJoinNs2 (r : PolynomialRingsNs2058 C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (core_arithmetic_eq_of_matrix_lem_476 (-c) b) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ => r₀)) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : PolynomialRingsNs2058 C R} {r₂ : PolynomialRingsNs2058 C' R'} {r : PolynomialRingsNs2058 (C × C') (R × R')}

theorem CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (h : CoreArithmeticJoinNs r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ)
    (b' : κ' → R') (a' : ι' → C') (m' : Matrix κ' ι' ℚ) :
    (r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun k : κ × κ' => (b k.1, b' k.2)) (core_arithmetic_eq_of_matrix_lem_476 0 fun i : ι × ι' => (a i.1, a' i.2))
        (m ⊗ₖ m') : ℝ) =
      r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 a) m * r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 b') (core_arithmetic_eq_of_matrix_lem_476 0 a') m' := by
  have e := h (CoreArithmeticNs3334.core_arithmetic_eq_of_matrix_lem_476 0 b) (CoreArithmeticNs3334.core_arithmetic_eq_of_matrix_lem_476 0 a) m (CoreArithmeticNs3334.core_arithmetic_eq_of_matrix_lem_476 0 b')
    (CoreArithmeticNs3334.core_arithmetic_eq_of_matrix_lem_476 0 a') m'
  simp only [Tag.mul, CoreArithmeticNs3334.core_arithmetic_eq_of_matrix_lem_476, add_zero] at e
  exact_mod_cast e

theorem exp_eq_of_matrix_lem_4 {r : PolynomialRingsNs2058 C R} (hs : r.HasHasseSchmidtDerivationKernel) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ)
    (c : ℝ) : (r.N b (core_arithmetic_eq_of_matrix_lem_476 c a) m : ℝ) = Real.exp c * r.N b (core_arithmetic_eq_of_matrix_lem_476 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [core_arithmetic_eq_of_matrix_lem_476, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {h_step_hyp_55408 : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ)
  (v' : Matrix μ' ι' ℚ) (ρ : CoreArithmeticNs1212 r)

omit [DecidableEq μ] in
theorem matrix_le_lem_230 (hb' : ∀ u j, r.MatrixStruct16 (u, a' j) (u, h_step_hyp_55408)) (h : ℝ) (k₀ : Tag (R × R')) :
    det_ne_zero_of_lin_indep_lem (v ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h fun i => (a i.1, a' i.2)) ≤
      det_ne_zero_of_lin_indep_lem (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h fun i => (a i.1, h_step_hyp_55408)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine matrix_linear_le_of_matrix_sum_lem _ _ fun ⟨i₁, i₂⟩ => ⟨fun j => if j.1 = i₁ then v' j.2 i₂ else 0,
    fun m => by simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₁ = i₁ := by by_contra coeff_ne_zero_of_val_lem; simp [coeff_ne_zero_of_val_lem] at hj
    exact matrix_le_lem_68 ρ (hb' _ _) h k₀

omit [DecidableEq μ'] in
theorem matrix_le_lem_210 (hb : ∀ i u', r.MatrixStruct16 (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    det_ne_zero_of_lin_indep_lem (v ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h fun i => (a i.1, a' i.2)) ≤
      det_ne_zero_of_lin_indep_lem ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine matrix_linear_le_of_matrix_sum_lem _ _ fun ⟨i₁, i₂⟩ => ⟨fun j => if j.2 = i₂ then v j.1 i₁ else 0,
    fun m => by
      simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₂ = i₂ := by by_contra coeff_ne_zero_of_val_lem; simp [coeff_ne_zero_of_val_lem] at hj
    exact matrix_le_lem_68 ρ (hb _ _) h k₀

def matrixDef_482 (c₀ : C) (h_step_hyp_55408 : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) :
    (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, h_step_hyp_55408)) fun i => (c₀, a' i.2)

theorem matrix_eq_lem_1970 (h : ℝ) :
    det_ne_zero_of_lin_indep_lem (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h (matrixDef_482 c₀ h_step_hyp_55408 a a' μ μ')) =
      det_ne_zero_of_lin_indep_lem (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h fun i => (a i.1, h_step_hyp_55408)) ⊔
        det_ne_zero_of_lin_indep_lem ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h fun i => (c₀, a' i.2)) := by
  rw [← core_arithmetic_eq_of_matrix_lem_666]
  congr 1
  funext x
  cases x <;> rfl

theorem matrix_le_lem_100 (h : ℝ) :
    det_ne_zero_of_lin_indep_lem (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (core_arithmetic_eq_of_matrix_lem_476 h a) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ => c₀) i.1).mul
          (Sum.elim (core_arithmetic_eq_of_matrix_lem_476 h a') (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ' => h_step_hyp_55408) i.2)) ≤
      (det_ne_zero_of_lin_indep_lem (v ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 (h + h) fun i => (a i.1, a' i.2)) ⊔
        det_ne_zero_of_lin_indep_lem (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h (matrixDef_482 c₀ h_step_hyp_55408 a a' μ μ'))) ⊔
        det_ne_zero_of_lin_indep_lem ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 0 fun _ => (c₀, h_step_hyp_55408)) := by
  refine matrix_linear_le_of_matrix_lem_88 ?_
  rintro ⟨i | u, j | u'⟩
  on_goal 4 => refine le_sup_of_le_right ?_; convert core_arithmetic_le_of_matrix_lem_44 _ _ (u, u') using 2
  on_goal 3 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert core_arithmetic_le_of_matrix_lem_44 _ _ (Sum.inr (u, j)) using 2
  on_goal 2 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert core_arithmetic_le_of_matrix_lem_44 _ _ (Sum.inl (i, u')) using 2
  on_goal 1 =>
    refine le_sup_of_le_left (le_sup_of_le_left ?_); convert core_arithmetic_le_of_matrix_lem_44 _ _ (i, j) using 2
  all_goals try funext m
  all_goals simp [Tag.mul, core_arithmetic_eq_of_matrix_lem_476, matrixDef_482, Matrix.kroneckerMap_apply]

variable {v v'}
theorem matrix_eq_of_card_lem_6 (hs : r.HasHasseSchmidtDerivationKernel) (hm : CoreArithmeticJoinNs r₁ r₂ r) (hp : IsMatrixExpCardLePred r₁ c₀ r₀ a v)
    (hp' : IsMatrixExpCardLePred r₂ h_step_hyp_55408 r₀' a' v')
    (hu : (r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀') (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => h_step_hyp_55408) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ i u', r.MatrixStruct16 (a i, u') (c₀, u')) (hb' : ∀ u j, r.MatrixStruct16 (u, a' j) (u, h_step_hyp_55408)) :
    (r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => (r₀, r₀')) (core_arithmetic_eq_of_matrix_lem_476 0 (matrixDef_482 c₀ h_step_hyp_55408 a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀') (core_arithmetic_eq_of_matrix_lem_476 0 a') v' -
        r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 a) v * r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀') (core_arithmetic_eq_of_matrix_lem_476 0 a') v' := by
  obtain ⟨ρ⟩ := CoreArithmeticNs760.core_arithmetic_eq_lem_7472 r
  have hk : (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ × μ' => (r₀, r₀')) = fun _ => (⟨(r₀, r₀'), 0⟩ : Tag (R × R')) := rfl
  have hP := hm.core_arithmetic_eq_of_matrix_lem_476 (fun _ => r₀) a v (fun _ => r₀') a' v'
  have hD : ∀ c, (r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => (r₀, r₀')) (core_arithmetic_eq_of_matrix_lem_476 c fun i => (a i.1, a' i.2)) (v ⊗ₖ v') : ℝ) =
      Real.exp c *
        (r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 a) v * r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀') (core_arithmetic_eq_of_matrix_lem_476 0 a') v') :=
    fun c => by rw [exp_eq_of_matrix_lem_4 hs, hP]
  have hA := hm.core_arithmetic_eq_of_matrix_lem_476 (fun _ => r₀) a v (fun _ => r₀') (fun _ => h_step_hyp_55408) (1 : Matrix μ' μ' ℚ)
  have hB := hm.core_arithmetic_eq_of_matrix_lem_476 (fun _ => r₀) (fun _ => c₀) (1 : Matrix μ μ ℚ) (fun _ => r₀') a' v'
  have hM := hm.core_arithmetic_eq_of_matrix_lem_476 (fun _ => r₀) (fun _ => c₀) (1 : Matrix μ μ ℚ) (fun _ => r₀') (fun _ => h_step_hyp_55408)
    (1 : Matrix μ' μ' ℚ)
  have matrix_eq_zero_lem_168 := exp_eq_of_matrix_lem_4 hs (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => (r₀, r₀')) (matrixDef_482 c₀ h_step_hyp_55408 a a' μ μ')
    (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
  have h1 := core_arithmetic_le_lem_5938 ρ.M.toCoreArithmeticNs3730 (matrix_le_lem_230 v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
    (matrix_le_lem_210 v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
  rw [← matrix_eq_lem_1970] at h1
  simp only [matrix_linear_eq_of_matrix_lem_948, ← hk] at h1
  norm_cast at h1
  have h_eq_hyp_8490 := NNReal.coe_le_coe.mpr h1
  push_cast at h_eq_hyp_8490
  rw [hu] at hB hM
  rw [hu'] at hA hM
  refine le_antisymm (by rw [hP, hA, hB] at h_eq_hyp_8490; linarith)
    ((fun x y (h : ∀ c ≥ (0 : ℝ), _ ≤ _ + x) => core_arithmetic_le_of_exp_lem_16 (x := x) (y := y) h) _ _
      fun c hc => ?_)
  have hle : ∀ i : ι × ι',
      core_arithmetic_eq_of_matrix_lem_476 c (fun i => (a i.1, a' i.2)) i ≤ core_arithmetic_eq_of_matrix_lem_476 (c + c) (fun i => (a i.1, a' i.2)) i :=
    fun i => ⟨rfl, show c ≤ c + c by linarith⟩
  have h_eq_hyp_4346 : det_ne_zero_of_lin_indep_lem (v ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 c fun i => (a i.1, a' i.2)) ≤
      det_ne_zero_of_lin_indep_lem (v ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 (c + c) fun i => (a i.1, a' i.2)) ⊔
        pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
    le_sup_of_le_left (matrix_linear_le_of_matrix_lem_88 fun i =>
      (abs_le_lem_1920 _ (ρ.mono_fld_14 (hle i))).trans
        (core_arithmetic_le_of_matrix_lem_44 (v ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 (c + c) fun i => (a i.1, a' i.2)) i))
  have h_le_hyp_10358 := (matrix_le_lem_230 v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans (sup_le_sup_right
    (le_sup_left.trans (matrix_eq_lem_1970 (c₀ := c₀) (h_step_hyp_55408 := h_step_hyp_55408) (a := a) (a' := a') v v' ρ c).ge) _)
  have h3 := (ρ.M.convex_measure_le_lem_2076 (matrix_le_lem_100 (c₀ := c₀) (h_step_hyp_55408 := h_step_hyp_55408) (a := a) (a' := a') v v' ρ c)
    (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans
    ((self_le_add_right _ _).trans (core_arithmetic_le_lem_5938 ρ.M.toCoreArithmeticNs3730 (Z := ⊥) bot_le bot_le))
  have comb : ∀ {E S M D X J : ℝ≥0∞}, E ≤ S + M → S + D ≤ X + J → E + D ≤ X + J + M :=
    fun h3 h2 => (add_le_add h3 le_rfl).trans (by rw [add_right_comm]; exact add_le_add h2 le_rfl)
  have h4 := comb h3 (core_arithmetic_le_lem_5938 ρ.M.toCoreArithmeticNs3730 h_eq_hyp_4346 h_le_hyp_10358)
  simp only [matrix_linear_eq_of_matrix_lem_948, ← hk] at h4
  norm_cast at h4
  have h_eq_hyp_1048 := NNReal.coe_le_coe.mpr h4
  push_cast at h_eq_hyp_1048
  have e := hm (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ => r₀) (Sum.elim (core_arithmetic_eq_of_matrix_lem_476 c a) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ => c₀))
    (Matrix.fromCols v 1) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ' => r₀') (Sum.elim (core_arithmetic_eq_of_matrix_lem_476 c a') (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ' => h_step_hyp_55408))
    (Matrix.fromCols v' 1)
  rw [show (fun k : μ × μ' => (core_arithmetic_eq_of_matrix_lem_476 0 (fun _ => r₀) k.1).mul (core_arithmetic_eq_of_matrix_lem_476 0 (fun _ => r₀') k.2)) =
    core_arithmetic_eq_of_matrix_lem_476 0 fun _ => (r₀, r₀') by funext; simp [Tag.mul, core_arithmetic_eq_of_matrix_lem_476]] at e
  rw [e, NNReal.coe_mul, hp c hc, hp' c hc, hD, hD, matrix_eq_zero_lem_168, hM, Real.exp_add] at h_eq_hyp_1048
  nlinarith [h_eq_hyp_1048]
end join

omit [Fintype ι] in
theorem matrix_eq_lem_2432 (h : ℝ) (a : ι → C) : Tag.mvpoly_poly_eq_lem_14 ∘ core_arithmetic_eq_of_matrix_lem_476 h a = core_arithmetic_eq_of_matrix_lem_476 (-h) a := rfl

theorem core_arithmetic_eq_of_matrix_lem_568 (r : PolynomialRingsNs2058 C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.matrix_lt_lem.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 a) m = r.N (core_arithmetic_eq_of_matrix_lem_476 0 a) (core_arithmetic_eq_of_matrix_lem_476 0 b) m.transpose := by
  rw [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642, matrix_eq_lem_2432, matrix_eq_lem_2432, neg_zero]

theorem CoreArithmeticJoinNs.matrix_lt_lem (h : CoreArithmeticJoinNs r₁ r₂ r) : CoreArithmeticJoinNs r₁.matrix_lt_lem r₂.matrix_lt_lem r.matrix_lt_lem := by
  unfold CoreArithmeticJoinNs
  intros
  simp only [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642, ← Matrix.kroneckerMap_transpose]
  rw [← h]
  congr 1 <;> funext x <;> simp [Tag.mvpoly_poly_eq_lem_14, Tag.mul, add_comm]

theorem CoreArithmeticJoinNs2.matrix_lt_lem {r : PolynomialRingsNs2058 C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ}
    (h : CoreArithmeticJoinNs2 r c₀ r₀ b v) : IsMatrixExpCardLePred r.matrix_lt_lem r₀ c₀ b v.transpose := by
  intro c hc
  simpa [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642, Matrix.transpose_fromCols, Sum.comp_elim, matrix_eq_lem_2432] using h c hc

theorem core_arithmetic_eq_lem_5636 {r : PolynomialRingsNs2058 C R} {τ t₀ : R} (h : r.CoreArithmeticNs898 τ t₀) : r.matrix_lt_lem.MatrixStruct16 τ t₀ := by
  intro ι κ _ _ b a m t
  simp only [CoreArithmeticNs760.core_arithmetic_eq_of_matrix_lem_642]
  convert h (Tag.mvpoly_poly_eq_lem_14 ∘ a) (Tag.mvpoly_poly_eq_lem_14 ∘ b) m.transpose (-t) using 2 <;> funext o <;> cases o <;> rfl

theorem core_arithmetic_prop_of_matrix_card_lem {c₀ : C} {r₀ : R} {h_step_hyp_55408 : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'}
    {p : Matrix κ μ ℚ} {p' : Matrix κ' μ' ℚ} (hs : r.HasHasseSchmidtDerivationKernel) (hm : CoreArithmeticJoinNs r₁ r₂ r)
    (hp : CoreArithmeticJoinNs2 r₁ c₀ r₀ b p) (hp' : CoreArithmeticJoinNs2 r₂ h_step_hyp_55408 r₀' b' p')
    (hu : (r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀') (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => h_step_hyp_55408) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ k τ', r.CoreArithmeticNs898 (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.CoreArithmeticNs898 (τ, b' k) (τ, r₀')) :
    (r.N (core_arithmetic_eq_of_matrix_lem_476 0 (matrixDef_482 r₀ r₀' b b' μ μ')) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => (c₀, h_step_hyp_55408))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 b') (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => h_step_hyp_55408) p' -
        r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) p * r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 b') (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => h_step_hyp_55408) p' := by
  have e := matrix_eq_of_card_lem_6 (v := p.transpose) (v' := p'.transpose) hs.matrix_lt_lem hm.matrix_lt_lem hp.matrix_lt_lem hp'.matrix_lt_lem
    (by rw [core_arithmetic_eq_of_matrix_lem_568, Matrix.transpose_one, hu]) (by rw [core_arithmetic_eq_of_matrix_lem_568, Matrix.transpose_one, hu'])
    (core_arithmetic_eq_lem_5636 <| hb · ·) (core_arithmetic_eq_lem_5636 <| hb' · ·)
  simpa [core_arithmetic_eq_of_matrix_lem_568, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose] using e

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
