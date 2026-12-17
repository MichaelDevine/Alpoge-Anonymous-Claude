module

public import Proofs.Matrix.MatrixSubmoduleEnnrealEq3
public import Proofs.Topology.FilterEnnrealNnrealNonempty2

@[expose] public section

open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5675
open AuxStruct26.Sub

theorem aux_le_lem_9351 (M : AuxStruct318.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.toAuxStruct26.Sub μ} (hX : Z ≤ X ⊔ K)
    (hY : Z ≤ Y ⊔ K) : M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have h₁ : M.rel (X ⊔ Y) K ≤ M.rel (X ⊔ K) (Y ⊔ K) + M.rel Y K := by
    rw [← M.aux_eq_lem_15046 Y K, ← M.aux_eq_lem_15046 (X ⊔ K)]
    refine (M.aux_le_lem_5168 (sup_le_sup le_sup_left le_sup_left) K).trans (M.aux_le_lem_7259 _ _ _)
  have h₂ : M.rel X K = M.rel (X ⊔ K) (Z ⊔ K) + M.rel Z K := by
    rw [← M.aux_eq_lem_15046 X K, ← M.aux_eq_lem_15046 Z K, M.rel_add le_sup_right (sup_le hX le_sup_right)]
  rw [h₂, add_right_comm]
  exact add_le_add_left (h₁.trans (add_le_add_left (M.aux_le_lem_9646 _ (sup_le hY le_sup_right)) _)) _

theorem le_of_exp_lem_12 {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) : x ≤ y := by
  by_contra! hxy
  have h₁ := h (|c| / (x - y)) (div_nonneg (abs_nonneg c) (sub_pos.2 hxy).le)
  have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (|c| / (x - y))) (sub_pos.2 hxy).le
  rw [add_mul, div_mul_cancel₀ _ (sub_pos.2 hxy).ne'] at h₂
  nlinarith [le_abs_self c]

variable {C R C' R' : Type}

def AuxNs2455 (r₁ : aux_sym_9784 C R) (r₂ : aux_sym_9784 C' R') (r : aux_sym_9784 (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R) (a : ι → Tag C)
    (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2)) (m ⊗ₖ m') =
      r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ] [Fintype μ']
  [DecidableEq μ] [DecidableEq μ']

def matrixExpCardDef (r : aux_sym_9784 C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c → (r.N (aux_sym_5807 0 fun _ => r₀) (Sum.elim (aux_sym_5807 c a) (aux_sym_5807 0 fun _ : μ => c₀)) (Matrix.fromCols v 1) : ℝ) =
    (Real.exp c - 1) * r.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 a) v + Fintype.card μ

def AuxNs4081 (r : aux_sym_9784 C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (aux_sym_5807 (-c) b) (aux_sym_5807 0 fun _ : μ => r₀)) (aux_sym_5807 0 fun _ => c₀) (Matrix.fromRows v 1) : ℝ) =
    (Real.exp c - 1) * r.N (aux_sym_5807 0 b) (aux_sym_5807 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : aux_sym_9784 C R} {r₂ : aux_sym_9784 C' R'} {r : aux_sym_9784 (C × C') (R × R')}

theorem AuxNs2455.aux_sym_5807 (h : AuxNs2455 r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ) (b' : κ' → R') (a' : ι' → C')
    (m' : Matrix κ' ι' ℚ) :
    (r.N (aux_sym_5807 0 fun k : κ × κ' => (b k.1, b' k.2)) (aux_sym_5807 0 fun i : ι × ι' => (a i.1, a' i.2)) (m ⊗ₖ m') : ℝ) =
      r₁.N (aux_sym_5807 0 b) (aux_sym_5807 0 a) m * r₂.N (aux_sym_5807 0 b') (aux_sym_5807 0 a') m' := by
  rw [← NNReal.coe_mul, ← h]
  simp only [AuxNs5675.aux_sym_5807, Tag.mul, add_zero]
  rfl

theorem exp_eq_of_matrix_lem_2 {r : aux_sym_9784 C R} (hs : r.AuxNs4561) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ) (c : ℝ) :
    (r.N b (aux_sym_5807 c a) m : ℝ) = Real.exp c * r.N b (aux_sym_5807 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [aux_sym_5807, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {h_step_49064 : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ) (v' : Matrix μ' ι' ℚ)
  (ρ : AuxNs2179 r)

omit [DecidableEq μ] in
theorem matrix_le_lem_50 (hb' : ∀ u j, r.matrixOptionDef_3 (u, a' j) (u, h_step_49064)) (h : ℝ) (k₀ : Tag (R × R')) :
    aux_sym_3327 (v ⊗ₖ v') (ρ.U ∘ aux_sym_5807 h fun i => (a i.1, a' i.2)) ≤
      aux_sym_3327 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ aux_sym_5807 h fun i => (a i.1, h_step_49064)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine le_of_matrix_sum_lem _ _ fun i => ⟨fun j => if j.1 = i.1 then v' j.2 i.2 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply]
  · have e : j.1 = i.1 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, aux_sym_5807, e] using aux_le_lem_2602 ρ (hb' (a i.1) i.2) h k₀

omit [DecidableEq μ'] in
theorem matrix_le_lem_45 (hb : ∀ i u', r.matrixOptionDef_3 (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    aux_sym_3327 (v ⊗ₖ v') (ρ.U ∘ aux_sym_5807 h fun i => (a i.1, a' i.2)) ≤
      aux_sym_3327 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ aux_sym_5807 h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine le_of_matrix_sum_lem _ _ fun i => ⟨fun j => if j.2 = i.2 then v j.1 i.1 else 0, fun m => ?_, fun j hj => ?_⟩
  · simp [Fintype.sum_prod_type, Matrix.one_apply, mul_comm]
  · have e : j.2 = i.2 := by by_contra e; exact hj (ite_eq_right e)
    simpa only [Function.comp, aux_sym_5807, e] using aux_le_lem_2602 ρ (hb i.1 (a' i.2)) h k₀

def auxDef_6663 (c₀ : C) (h_step_49064 : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) : (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, h_step_49064)) fun i => (c₀, a' i.2)

theorem matrix_lem_94 (h : ℝ) :
    aux_sym_3327 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ aux_sym_5807 h (auxDef_6663 c₀ h_step_49064 a a' μ μ')) =
      aux_sym_3327 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ aux_sym_5807 h fun i => (a i.1, h_step_49064)) ⊔
        aux_sym_3327 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ aux_sym_5807 h fun i => (c₀, a' i.2)) := by
  rw [← aux_sym_8394]
  congr 1
  funext i
  cases i <;> rfl

theorem matrix_le_lem_21 (h : ℝ) :
    aux_sym_3327 (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (aux_sym_5807 h a) (aux_sym_5807 0 fun _ : μ => c₀) i.1).mul (Sum.elim (aux_sym_5807 h a') (aux_sym_5807 0 fun _ : μ' => h_step_49064) i.2)) ≤
      (aux_sym_3327 (v ⊗ₖ v') (ρ.U ∘ aux_sym_5807 (h + h) fun i => (a i.1, a' i.2)) ⊔
        aux_sym_3327 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ aux_sym_5807 h (auxDef_6663 c₀ h_step_49064 a a' μ μ'))) ⊔
        aux_sym_3327 ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ aux_sym_5807 0 fun _ => (c₀, h_step_49064)) := by
  rw [matrix_lem_94]
  refine le_of_matrix_lem_192 ?_
  rintro ⟨i | i, j | j⟩ <;> simp only [Function.comp, Sum.elim_inl, Sum.elim_inr, aux_sym_5807, Tag.mul, add_zero, zero_add]
  · refine le_sup_of_le_left (le_sup_of_le_left (le_trans ?_ (le_of_matrix_lem_77 _ _ (i, j))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_left (le_trans ?_ (le_of_matrix_lem_77 _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_left (le_sup_of_le_right (le_sup_of_le_right (le_trans ?_ (le_of_matrix_lem_77 _ _ (i, j)))))
    exact le_rfl
  · refine le_sup_of_le_right (le_trans ?_ (le_of_matrix_lem_77 _ _ (i, j)))
    exact le_rfl

variable {v v'}
theorem aux_sym_8333 (hs : r.AuxNs4561) (hm : AuxNs2455 r₁ r₂ r) (hp : matrixExpCardDef r₁ c₀ r₀ a v) (hp' : matrixExpCardDef r₂ h_step_49064 r₀' a' v')
    (hu : (r₁.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (aux_sym_5807 0 fun _ => r₀') (aux_sym_5807 0 fun _ => h_step_49064) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ i u', r.matrixOptionDef_3 (a i, u') (c₀, u')) (hb' : ∀ u j, r.matrixOptionDef_3 (u, a' j) (u, h_step_49064)) :
    (r.N (aux_sym_5807 0 fun _ => (r₀, r₀')) (aux_sym_5807 0 (auxDef_6663 c₀ h_step_49064 a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (aux_sym_5807 0 fun _ => r₀') (aux_sym_5807 0 a') v' -
        r₁.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 a) v * r₂.N (aux_sym_5807 0 fun _ => r₀') (aux_sym_5807 0 a') v' := by
  obtain ⟨ρ⟩ := r.aux_nonempty_lem_31
  have hl : ∀ {ν : Type} [Fintype ν] (t : ν → Tag (C × C')) (q : Matrix (μ × μ') ν ℚ),
      ρ.M.rel (aux_sym_3327 q (ρ.U ∘ t)) (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩)) = r.N (aux_sym_5807 0 fun _ => (r₀, r₀')) t q :=
    fun t q => eq_of_matrix_lem_630 ρ t _ q
  have hD := hm.aux_sym_5807 (fun _ : μ => r₀) a v (fun _ : μ' => r₀') a' v'
  have hA := hm.aux_sym_5807 (fun _ : μ => r₀) a v (fun _ : μ' => r₀') (fun _ : μ' => h_step_49064) 1
  have hB := hm.aux_sym_5807 (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') a' v'
  have hM := hm.aux_sym_5807 (fun _ : μ => r₀) (fun _ : μ => c₀) 1 (fun _ : μ' => r₀') (fun _ : μ' => h_step_49064) 1
  rw [hu'] at hA hM
  rw [hu] at hB hM
  refine le_antisymm ?_ ?_
  · have h := aux_le_lem_9351 ρ.M.toAuxStruct318 (matrix_le_lem_50 v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
      (matrix_le_lem_45 v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
    rw [← matrix_lem_94, hl, hl, hl, hl, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe, NNReal.coe_add, NNReal.coe_add, hD, hA, hB] at h
    linarith
  · refine le_of_exp_lem_12 (c := Fintype.card μ * Fintype.card μ' -
      (Fintype.card μ - r₁.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 a) v) *
        (Fintype.card μ' - r₂.N (aux_sym_5807 0 fun _ => r₀') (aux_sym_5807 0 a') v')) fun c hc => ?_
    have h₁ : aux_sym_3327 (v ⊗ₖ v') (ρ.U ∘ aux_sym_5807 c fun i => (a i.1, a' i.2)) ≤
        aux_sym_3327 (v ⊗ₖ v') (ρ.U ∘ aux_sym_5807 (c + c) fun i => (a i.1, a' i.2)) ⊔ pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
      le_sup_of_le_left (Finset.sup_mono_fun fun i _ => aux_lem_91 _ (ρ.fld_2986 ⟨rfl, le_add_of_nonneg_right hc⟩))
    have h₂ := (matrix_le_lem_50 (a := a) v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans
      (sup_le_sup_right (le_sup_left.trans (matrix_lem_94 (c₀ := c₀) (a' := a') v v' ρ c).ge) _)
    have h₃ := aux_le_lem_9351 ρ.M.toAuxStruct318 h₁ h₂
    have h₄ := (ρ.M.aux_le_lem_5168 (matrix_le_lem_21 (c₀ := c₀) (h_step_49064 := h_step_49064) (a := a) (a' := a') v v' ρ c)
      (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans (le_self_add.trans (aux_le_lem_9351 ρ.M.toAuxStruct318 bot_le bot_le))
    have h := (add_le_add_left h₄ _).trans ((add_right_comm _ _ _).le.trans (add_le_add_left h₃ _))
    have hE := hm (aux_sym_5807 0 fun _ : μ => r₀) (Sum.elim (aux_sym_5807 c a) (aux_sym_5807 0 fun _ : μ => c₀)) (Matrix.fromCols v 1)
      (aux_sym_5807 0 fun _ : μ' => r₀') (Sum.elim (aux_sym_5807 c a') (aux_sym_5807 0 fun _ : μ' => h_step_49064)) (Matrix.fromCols v' 1)
    have e : (fun k : μ × μ' => (aux_sym_5807 0 (fun _ => r₀) k.1).mul (aux_sym_5807 0 (fun _ => r₀') k.2)) =
        aux_sym_5807 0 fun _ => (r₀, r₀') := by funext k; simp [aux_sym_5807, Tag.mul]
    rw [e] at hE
    rw [hl, hl, hl, hl, hl, hE, ← ENNReal.coe_add, ← ENNReal.coe_add, ← ENNReal.coe_add, ENNReal.coe_le_coe,
      ← NNReal.coe_le_coe] at h
    simp only [NNReal.coe_add, NNReal.coe_mul] at h
    rw [hp c hc, hp' c hc, exp_eq_of_matrix_lem_2 hs _ _ _ c, exp_eq_of_matrix_lem_2 hs _ _ _ (c + c), exp_eq_of_matrix_lem_2 hs _ _ _ c, hD, hM,
      Real.exp_add] at h
    linarith
end join

omit [Fintype ι] in
theorem aux_eq_lem_13368 (h : ℝ) (a : ι → C) : Tag.aux_sym_191 ∘ aux_sym_5807 h a = aux_sym_5807 (-h) a := rfl

theorem matrix_eq_lem_215 (r : aux_sym_9784 C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.aux_sym_159.N (aux_sym_5807 0 b) (aux_sym_5807 0 a) m = r.N (aux_sym_5807 0 a) (aux_sym_5807 0 b) m.transpose := by
  rw [r.matrix_eq_lem_252, aux_eq_lem_13368, aux_eq_lem_13368, neg_zero]

theorem AuxNs2455.aux_sym_159 (h : AuxNs2455 r₁ r₂ r) : AuxNs2455 r₁.aux_sym_159 r₂.aux_sym_159 r.aux_sym_159 := fun b a m b' a' m' => by
  rw [r.matrix_eq_lem_252, r₁.matrix_eq_lem_252, r₂.matrix_eq_lem_252, ← h, Matrix.kroneckerMap_transpose]
  congr 1 <;> funext i <;> simp [Tag.aux_sym_191, Tag.mul, add_comm]

theorem AuxNs4081.aux_sym_159 {r : aux_sym_9784 C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ} (h : AuxNs4081 r c₀ r₀ b v) :
    matrixExpCardDef r.aux_sym_159 r₀ c₀ b v.transpose := fun c hc => by
  rw [matrix_eq_lem_215, r.matrix_eq_lem_252, Sum.comp_elim, aux_eq_lem_13368, aux_eq_lem_13368, aux_eq_lem_13368, neg_zero, Matrix.transpose_fromCols,
    Matrix.transpose_transpose, Matrix.transpose_one, h c hc]

theorem aux_lem_7281 {r : aux_sym_9784 C R} {τ t₀ : R} (h : r.AuxNs1667 τ t₀) : r.aux_sym_159.matrixOptionDef_3 τ t₀ := fun b a m c => by
  have e : ∀ τ : R, (Tag.aux_sym_191 ∘ fun o : Option _ => o.elim ⟨τ, c⟩ a) = fun o => o.elim ⟨τ, -c⟩ (Tag.aux_sym_191 ∘ a) :=
    fun τ => funext fun o => by cases o <;> rfl
  rw [r.matrix_eq_lem_252, r.matrix_eq_lem_252, e, e]
  exact h _ _ _ _

theorem matrix_card_lem {c₀ : C} {r₀ : R} {h_step_49064 : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'} {p : Matrix κ μ ℚ}
    {p' : Matrix κ' μ' ℚ} (hs : r.AuxNs4561) (hm : AuxNs2455 r₁ r₂ r) (hp : AuxNs4081 r₁ c₀ r₀ b p)
    (hp' : AuxNs4081 r₂ h_step_49064 r₀' b' p')
    (hu : (r₁.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (aux_sym_5807 0 fun _ => r₀') (aux_sym_5807 0 fun _ => h_step_49064) (1 : Matrix μ' μ' ℚ) : ℝ) = Fintype.card μ')
    (hb : ∀ k τ', r.AuxNs1667 (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.AuxNs1667 (τ, b' k) (τ, r₀')) :
    (r.N (aux_sym_5807 0 (auxDef_6663 r₀ r₀' b b' μ μ')) (aux_sym_5807 0 fun _ => (c₀, h_step_49064))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (aux_sym_5807 0 b) (aux_sym_5807 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (aux_sym_5807 0 b') (aux_sym_5807 0 fun _ => h_step_49064) p' -
        r₁.N (aux_sym_5807 0 b) (aux_sym_5807 0 fun _ => c₀) p * r₂.N (aux_sym_5807 0 b') (aux_sym_5807 0 fun _ => h_step_49064) p' := by
  have h := aux_sym_8333 hs.aux_sym_159 hm.aux_sym_159 hp.aux_sym_159 hp'.aux_sym_159 (by rw [matrix_eq_lem_215, Matrix.transpose_one, hu])
    (by rw [matrix_eq_lem_215, Matrix.transpose_one, hu']) (fun k τ' => aux_lem_7281 (hb k τ')) fun τ k => aux_lem_7281 (hb' τ k)
  simpa only [matrix_eq_lem_215, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose, Matrix.transpose_transpose,
    Matrix.transpose_one] using h

end aux_sym_4249.AuxNs65.AuxNs5675
