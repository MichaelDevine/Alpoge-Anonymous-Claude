module

public import Proofs.MatrixLinear.CoreArithmeticNs3334MatrixLinearEq
public import Proofs.CoreArithmetic.LiouvilleMeasureExtractiCoreArithmeticEqPart3

@[expose] public section

open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
open CoreArithmeticNs170.Sub

theorem core_arithmetic_le_lem_5938 (M : CoreArithmeticNs3730.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.toCoreArithmeticNs170.Sub μ} (hX : Z ≤ X ⊔ K)
    (hY : Z ≤ Y ⊔ K) : M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have h₁ : M.rel (X ⊔ Y) K ≤ M.rel (X ⊔ K) (Y ⊔ K) + M.rel Y K := by
    rw [← M.matrix_linear_eq_lem_12718 Y K, ← M.matrix_linear_eq_lem_12718 (X ⊔ K)]
    refine (M.convex_measure_le_lem_2076 (sup_le_sup le_sup_left le_sup_left) K).trans (M.convex_measure_le_lem_2974 _ _ _)
  have h₂ : M.rel X K = M.rel (X ⊔ K) (Z ⊔ K) + M.rel Z K := by
    rw [← M.matrix_linear_eq_lem_12718 X K, ← M.matrix_linear_eq_lem_12718 Z K, M.rel_add le_sup_right (sup_le hX le_sup_right)]
  rw [h₂, add_right_comm]
  exact add_le_add_left (h₁.trans (add_le_add_left (M.convex_measure_le_lem_3936 _ (sup_le hY le_sup_right)) _)) _

theorem core_arithmetic_le_of_exp_lem_16 {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) : x ≤ y := by
  by_contra! hxy
  have h₁ := h (|c| / (x - y)) (div_nonneg (abs_nonneg c) (sub_pos.2 hxy).le)
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (|c| / (x - y))) (sub_pos.2 hxy).le
  rw [add_mul, div_mul_cancel₀ _ (sub_pos.2 hxy).ne'] at h₂
  nlinarith [le_abs_self c]

variable {C R C' R' : Type}

def CoreArithmeticJoinNs (r₁ : PolynomialRingsNs2058 C R) (r₂ : PolynomialRingsNs2058 C' R') (r : PolynomialRingsNs2058 (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (m ⊗ₖ m') =
      r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ] [Fintype μ']
  [DecidableEq μ] [DecidableEq μ']

def IsMatrixExpCardLePred (r : PolynomialRingsNs2058 C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → (r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (Sum.elim (core_arithmetic_eq_of_matrix_lem_476 c a) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ => c₀)) (Matrix.fromCols v 1) : ℝ) =
    (Real.exp c - 1) * r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 a) v + Fintype.card μ

def CoreArithmeticJoinNs2 (r : PolynomialRingsNs2058 C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (core_arithmetic_eq_of_matrix_lem_476 (-c) b) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ => r₀)) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) (Matrix.fromRows v 1) : ℝ) =
    (Real.exp c - 1) * r.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : PolynomialRingsNs2058 C R} {r₂ : PolynomialRingsNs2058 C' R'} {r : PolynomialRingsNs2058 (C × C') (R × R')}

theorem CoreArithmeticJoinNs.core_arithmetic_eq_of_matrix_lem_476 (h : CoreArithmeticJoinNs r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (b' : κ' → R') (a' : ι' → C')
    (m' : Matrix κ' ι' ℚ) :
    (r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun k : κ × κ' => (b k.1, b' k.2)) (core_arithmetic_eq_of_matrix_lem_476 0 fun i : ι × ι' => (a i.1, a' i.2)) (m ⊗ₖ m') : ℝ) =
      r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 a) m * r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 b') (core_arithmetic_eq_of_matrix_lem_476 0 a') m' := by
  rw [← NNReal.coe_mul, ← h]
  simp only [CoreArithmeticNs3334.core_arithmetic_eq_of_matrix_lem_476, Tag.mul, add_zero]
  rfl

theorem exp_eq_of_matrix_lem_4 {r : PolynomialRingsNs2058 C R} (hs : r.HasHasseSchmidtDerivationKernel) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (core_arithmetic_eq_of_matrix_lem_476 c a) m : ℝ) = Real.exp c * r.N b (core_arithmetic_eq_of_matrix_lem_476 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [core_arithmetic_eq_of_matrix_lem_476, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {h_step_hyp_55408 : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ) (v' : Matrix μ' ι' ℚ)
  (ρ : CoreArithmeticNs1212 r)

omit [DecidableEq μ] in
theorem matrix_le_lem_230 (hb' : ∀ u j, r.MatrixStruct16 (u, a' j) (u, h_step_hyp_55408)) (h : ℝ) (k₀ : Tag (R × R')) :
    det_ne_zero_of_lin_indep_lem (v ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h fun i => (a i.1, a' i.2)) ≤
      det_ne_zero_of_lin_indep_lem (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h fun i => (a i.1, h_step_hyp_55408)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine matrix_linear_le_of_matrix_sum_lem _ _ fun i => ⟨fun j => if j.1 = i.1 then v' j.2 i.2 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply]
  · have e : j.1 = i.1 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, core_arithmetic_eq_of_matrix_lem_476, e] using matrix_le_lem_68 ρ (hb' (a i.1) i.2) h k₀

omit [DecidableEq μ'] in
theorem matrix_le_lem_210 (hb : ∀ i u', r.MatrixStruct16 (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    det_ne_zero_of_lin_indep_lem (v ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h fun i => (a i.1, a' i.2)) ≤
      det_ne_zero_of_lin_indep_lem ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine matrix_linear_le_of_matrix_sum_lem _ _ fun i => ⟨fun j => if j.2 = i.2 then v j.1 i.1 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  · have e : j.2 = i.2 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, core_arithmetic_eq_of_matrix_lem_476, e] using matrix_le_lem_68 ρ (hb i.1 (a' i.2)) h k₀

def matrixDef_482 (c₀ : C) (h_step_hyp_55408 : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) : (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, h_step_hyp_55408)) fun i => (c₀, a' i.2)

theorem matrix_eq_lem_1970 (h : ℝ) :
    det_ne_zero_of_lin_indep_lem (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h (matrixDef_482 c₀ h_step_hyp_55408 a a' μ μ')) =
      det_ne_zero_of_lin_indep_lem (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h fun i => (a i.1, h_step_hyp_55408)) ⊔
        det_ne_zero_of_lin_indep_lem ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h fun i => (c₀, a' i.2)) := by
  rw [← core_arithmetic_eq_of_matrix_lem_666]
  congr 1
  funext i
  cases i <;> rfl

theorem matrix_le_lem_100 (h : ℝ) :
    det_ne_zero_of_lin_indep_lem (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (core_arithmetic_eq_of_matrix_lem_476 h a) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ => c₀) i.1).mul (Sum.elim (core_arithmetic_eq_of_matrix_lem_476 h a') (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ' => h_step_hyp_55408) i.2)) ≤
      (det_ne_zero_of_lin_indep_lem (v ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 (h + h) fun i => (a i.1, a' i.2)) ⊔
        det_ne_zero_of_lin_indep_lem (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 h (matrixDef_482 c₀ h_step_hyp_55408 a a' μ μ'))) ⊔
        det_ne_zero_of_lin_indep_lem ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 0 fun _ => (c₀, h_step_hyp_55408)) := by
  rw [matrix_eq_lem_1970]
  refine matrix_linear_le_of_matrix_lem_88 ?_
  rintro ⟨i | i, j | j⟩ <;> simp only [Function.comp, Sum.elim_inl, Sum.elim_inr, core_arithmetic_eq_of_matrix_lem_476, Tag.mul, add_zero, zero_add]
  · refine le_sup_of_le_left (le_sup_of_le_left (le_trans ?_ (core_arithmetic_le_of_matrix_lem_44 _ _ (i, j))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_left (le_trans ?_ (core_arithmetic_le_of_matrix_lem_44 _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_trans ?_ (core_arithmetic_le_of_matrix_lem_44 _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_right (le_trans ?_ (core_arithmetic_le_of_matrix_lem_44 _ _ (i, j)))
    exact le_rfl

variable {v v'}
theorem matrix_eq_of_card_lem_6 (hs : r.HasHasseSchmidtDerivationKernel) (hm : CoreArithmeticJoinNs r₁ r₂ r) (hp : IsMatrixExpCardLePred r₁ c₀ r₀ a v) (hp' : IsMatrixExpCardLePred r₂ h_step_hyp_55408 r₀' a' v')
    (hu : (r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀') (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => h_step_hyp_55408) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ i u', r.MatrixStruct16 (a i, u') (c₀, u')) (hb' : ∀ u j, r.MatrixStruct16 (u, a' j) (u, h_step_hyp_55408)) :
    (r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => (r₀, r₀')) (core_arithmetic_eq_of_matrix_lem_476 0 (matrixDef_482 c₀ h_step_hyp_55408 a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀') (core_arithmetic_eq_of_matrix_lem_476 0 a') v' -
        r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 a) v * r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀') (core_arithmetic_eq_of_matrix_lem_476 0 a') v' := by
  obtain ⟨ρ⟩ := r.core_arithmetic_eq_lem_7472
  have hl : ∀ {ν : Type} [Fintype ν] (t : ν → Tag (C × C')) (q : Matrix (μ × μ') ν ℚ),
      ρ.M.rel (det_ne_zero_of_lin_indep_lem q (ρ.U ∘ t)) (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩)) = r.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => (r₀, r₀')) t q :=
    fun t q => matrix_linear_eq_of_matrix_lem_948 ρ t _ q
  have hD := hm.core_arithmetic_eq_of_matrix_lem_476 (fun _ : μ => r₀) a v (fun _ : μ' => r₀') a' v'
  have hA := hm.core_arithmetic_eq_of_matrix_lem_476 (fun _ : μ => r₀) a v (fun _ : μ' => r₀') (fun _ : μ' => h_step_hyp_55408) 1
  have hB := hm.core_arithmetic_eq_of_matrix_lem_476 (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') a' v'
  have hM := hm.core_arithmetic_eq_of_matrix_lem_476 (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') (fun _ : μ' => h_step_hyp_55408) 1
  rw [hu'] at hA hM
  rw [hu] at hB hM
  refine le_antisymm ?_ ?_
  · have h := core_arithmetic_le_lem_5938 ρ.M.toCoreArithmeticNs3730 (matrix_le_lem_230 v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
      (matrix_le_lem_210 v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
    rw [← matrix_eq_lem_1970, hl, hl, hl, hl, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, hD, hA, hB] at h
    linarith
  · refine core_arithmetic_le_of_exp_lem_16 (c := Fintype.card μ * Fintype.card μ' -
      (Fintype.card μ - r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 a) v) *
        (Fintype.card μ' - r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀') (core_arithmetic_eq_of_matrix_lem_476 0 a') v')) fun c hc => ?_
    have h₁ : det_ne_zero_of_lin_indep_lem (v ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 c fun i => (a i.1, a' i.2)) ≤
        det_ne_zero_of_lin_indep_lem (v ⊗ₖ v') (ρ.U ∘ core_arithmetic_eq_of_matrix_lem_476 (c + c) fun i => (a i.1, a' i.2)) ⊔ pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
      le_sup_of_le_left (Finset.sup_mono_fun fun i _ => matrix_le_lem_6 _ (ρ.mono_fld_14 ⟨rfl, le_add_of_nonneg_right hc⟩))
    have h₂ := (matrix_le_lem_230 (a := a) v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans
      (sup_le_sup_right (le_sup_left.trans (matrix_eq_lem_1970 (c₀ := c₀) (a' := a') v v' ρ c).ge) _)
    have h₃ := core_arithmetic_le_lem_5938 ρ.M.toCoreArithmeticNs3730 h₁ h₂
    have h₄ := (ρ.M.convex_measure_le_lem_2076 (matrix_le_lem_100 (c₀ := c₀) (h_step_hyp_55408 := h_step_hyp_55408) (a := a) (a' := a') v v' ρ c)
      (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans (le_self_add.trans (core_arithmetic_le_lem_5938 ρ.M.toCoreArithmeticNs3730 bot_le bot_le))
    have h := (add_le_add_left h₄ _).trans ((add_right_comm _ _ _).le.trans (add_le_add_left h₃ _))
    have hE := hm (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ => r₀) (Sum.elim (core_arithmetic_eq_of_matrix_lem_476 c a) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ => c₀)) (Matrix.fromCols v 1)
      (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ' => r₀') (Sum.elim (core_arithmetic_eq_of_matrix_lem_476 c a') (core_arithmetic_eq_of_matrix_lem_476 0 fun _ : μ' => h_step_hyp_55408)) (Matrix.fromCols v' 1)
    have e : (fun k : μ × μ' => (core_arithmetic_eq_of_matrix_lem_476 0 (fun _ => r₀) k.1).mul (core_arithmetic_eq_of_matrix_lem_476 0 (fun _ => r₀') k.2)) =
        core_arithmetic_eq_of_matrix_lem_476 0 fun _ => (r₀, r₀') := by funext k; simp [core_arithmetic_eq_of_matrix_lem_476, Tag.mul]
    rw [e] at hE
    rw [hl, hl, hl, hl, hl, hE, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at h
    simp only [NNReal.coe_add, NNReal.coe_mul] at h
    rw [hp c hc, hp' c hc, exp_eq_of_matrix_lem_4 hs _ _ _ c, exp_eq_of_matrix_lem_4 hs _ _ _ (c + c), exp_eq_of_matrix_lem_4 hs _ _ _ c, hD, hM,
      Real.exp_add] at h
    linarith
end join

omit [Fintype ι] in
theorem matrix_eq_lem_2432 (h : ℝ) (a : ι → C) : Tag.mvpoly_poly_eq_lem_14 ∘ core_arithmetic_eq_of_matrix_lem_476 h a = core_arithmetic_eq_of_matrix_lem_476 (-h) a := rfl

theorem core_arithmetic_eq_of_matrix_lem_568 (r : PolynomialRingsNs2058 C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.matrix_lt_lem.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 a) m = r.N (core_arithmetic_eq_of_matrix_lem_476 0 a) (core_arithmetic_eq_of_matrix_lem_476 0 b) m.transpose := by
  rw [r.core_arithmetic_eq_of_matrix_lem_642, matrix_eq_lem_2432, matrix_eq_lem_2432, neg_zero]

theorem CoreArithmeticJoinNs.matrix_lt_lem (h : CoreArithmeticJoinNs r₁ r₂ r) : CoreArithmeticJoinNs r₁.matrix_lt_lem r₂.matrix_lt_lem r.matrix_lt_lem := fun b a m b' a' m' => by
  rw [r.core_arithmetic_eq_of_matrix_lem_642, r₁.core_arithmetic_eq_of_matrix_lem_642, r₂.core_arithmetic_eq_of_matrix_lem_642, ← h, Matrix.kroneckerMap_transpose]
  congr 1 <;> funext i <;> simp [Tag.mvpoly_poly_eq_lem_14, Tag.mul, add_comm]

theorem CoreArithmeticJoinNs2.matrix_lt_lem {r : PolynomialRingsNs2058 C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ} (h : CoreArithmeticJoinNs2 r c₀ r₀ b v) :
    IsMatrixExpCardLePred r.matrix_lt_lem r₀ c₀ b v.transpose := fun c hc => by
  rw [core_arithmetic_eq_of_matrix_lem_568, r.core_arithmetic_eq_of_matrix_lem_642, Sum.comp_elim, matrix_eq_lem_2432, matrix_eq_lem_2432, matrix_eq_lem_2432, neg_zero, Matrix.transpose_fromCols,
    Matrix.transpose_transpose, Matrix.transpose_one, h c hc]

theorem core_arithmetic_eq_lem_5636 {r : PolynomialRingsNs2058 C R} {τ t₀ : R} (h : r.CoreArithmeticNs898 τ t₀) : r.matrix_lt_lem.MatrixStruct16 τ t₀ := fun b a m c => by
  have e : ∀ τ : R, (Tag.mvpoly_poly_eq_lem_14 ∘ fun o : Option _ => o.elim ⟨τ, c⟩ a) = fun o => o.elim ⟨τ, -c⟩ (Tag.mvpoly_poly_eq_lem_14 ∘ a) :=
    fun τ => funext fun o => by cases o <;> rfl
  rw [r.core_arithmetic_eq_of_matrix_lem_642, r.core_arithmetic_eq_of_matrix_lem_642, e, e]
  exact h _ _ _ _

theorem core_arithmetic_prop_of_matrix_card_lem {c₀ : C} {r₀ : R} {h_step_hyp_55408 : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'} {p : Matrix κ μ ℚ}
    {p' : Matrix κ' μ' ℚ} (hs : r.HasHasseSchmidtDerivationKernel) (hm : CoreArithmeticJoinNs r₁ r₂ r) (hp : CoreArithmeticJoinNs2 r₁ c₀ r₀ b p)
    (hp' : CoreArithmeticJoinNs2 r₂ h_step_hyp_55408 r₀' b' p')
    (hu : (r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => r₀') (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => h_step_hyp_55408) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ k τ', r.CoreArithmeticNs898 (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.CoreArithmeticNs898 (τ, b' k) (τ, r₀')) :
    (r.N (core_arithmetic_eq_of_matrix_lem_476 0 (matrixDef_482 r₀ r₀' b b' μ μ')) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => (c₀, h_step_hyp_55408))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 b') (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => h_step_hyp_55408) p' -
        r₁.N (core_arithmetic_eq_of_matrix_lem_476 0 b) (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => c₀) p * r₂.N (core_arithmetic_eq_of_matrix_lem_476 0 b') (core_arithmetic_eq_of_matrix_lem_476 0 fun _ => h_step_hyp_55408) p' := by
  have h := matrix_eq_of_card_lem_6 hs.matrix_lt_lem hm.matrix_lt_lem hp.matrix_lt_lem hp'.matrix_lt_lem (by rw [core_arithmetic_eq_of_matrix_lem_568, Matrix.transpose_one, hu])
    (by rw [core_arithmetic_eq_of_matrix_lem_568, Matrix.transpose_one, hu']) (fun k τ' => core_arithmetic_eq_lem_5636 (hb k τ')) fun τ k => core_arithmetic_eq_lem_5636 (hb' τ k)
  simpa only [core_arithmetic_eq_of_matrix_lem_568, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose,
    Matrix.transpose_one] using h

end PlacedTensorLiouville.LiouvilleMeasureExtraction.CoreArithmeticNs3334
