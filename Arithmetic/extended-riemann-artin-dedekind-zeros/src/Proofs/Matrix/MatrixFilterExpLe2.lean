module

public import Proofs.Matrix.MatrixSubmoduleEnnrealMem
public import Proofs.Topology.FilterEnnrealNnrealNonempty4

@[expose] public section

open Finset (univ mem_univ)
open Filter Topology
open scoped NNReal ENNReal Kronecker
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs5675
open AuxStruct26.Sub

theorem aux_le_lem_9351 (M : AuxStruct318.{0} ℚ) {μ : Type} [Fintype μ] {X Y Z K : M.toAuxStruct26.Sub μ}
    (hX : Z ≤ X ⊔ K) (hY : Z ≤ Y ⊔ K) :
    M.rel (X ⊔ Y) K + M.rel Z K ≤ M.rel X K + M.rel Y K := by
  have e : M.rel X K = M.rel X (Z ⊔ K) + M.rel Z K := by
    rw [← M.aux_eq_lem_15046 X K, show X ⊔ K = X ⊔ (Z ⊔ K) from le_antisymm
      (sup_le_sup_left le_sup_right _) (sup_le le_sup_left (sup_le hX le_sup_right)),
      M.rel_add le_sup_right le_sup_right, M.aux_eq_lem_15046, M.aux_eq_lem_15046]
  rw [e, add_right_comm]
  gcongr
  calc _ ≤ _ := M.aux_le_lem_7259 _ (Y ⊔ K) _
    _ = M.rel X (Y ⊔ K) + M.rel Y K := by
      rw [M.aux_eq_lem_15046, ← M.aux_eq_lem_15046 (X ⊔ Y), ← M.aux_eq_lem_15046 X, sup_assoc, ← sup_assoc Y,
        sup_idem]
    _ ≤ _ := by gcongr; exact M.aux_le_lem_9646 _ (sup_le hY le_sup_right)

theorem le_of_exp_lem_12 {x y c : ℝ} (h : ∀ v ≥ (0 : ℝ), Real.exp v * x ≤ Real.exp v * y + c) :
    x ≤ y := by
  by_contra hxy
  have hd : 0 < x - y := by linarith
  obtain ⟨v, aux_sym_10642, aux_sym_6589⟩ : ∃ v ≥ (0 : ℝ), v * (x - y) = |c| :=
    ⟨|c| / (x - y), by positivity, div_mul_cancel₀ _ hd.ne'⟩
  have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp v) hd.le
  nlinarith [h v aux_sym_10642, le_abs_self c]

variable {C R C' R' : Type}

def AuxNs2455 (r₁ : aux_sym_9784 C R) (r₂ : aux_sym_9784 C' R') (r : aux_sym_9784 (C × C') (R × R')) : Prop :=
  ∀ {ι κ ι' κ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] (b : κ → Tag R)
    (a : ι → Tag C) (m : Matrix κ ι ℚ) (b' : κ' → Tag R') (a' : ι' → Tag C') (m' : Matrix κ' ι' ℚ),
    r.N (fun k : κ × κ' => (b k.1).mul (b' k.2)) (fun i : ι × ι' => (a i.1).mul (a' i.2))
      (m ⊗ₖ m') = r₁.N b a m * r₂.N b' a' m'

variable {ι κ ι' κ' μ μ' : Type} [Fintype ι] [Fintype κ] [Fintype ι'] [Fintype κ'] [Fintype μ]
  [Fintype μ'] [DecidableEq μ] [DecidableEq μ']

def matrixExpCardDef (r : aux_sym_9784 C R) (c₀ : C) (r₀ : R) (a : ι → C) (v : Matrix μ ι ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (aux_sym_5807 0 fun _ => r₀) (Sum.elim (aux_sym_5807 c a) (aux_sym_5807 0 fun _ : μ => c₀))
        (Matrix.fromCols v 1) : ℝ) =
      (Real.exp c - 1) * r.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 a) v + Fintype.card μ

def AuxNs4081 (r : aux_sym_9784 C R) (c₀ : C) (r₀ : R) (b : κ → R) (v : Matrix κ μ ℚ) : Prop :=
  ∀ c : ℝ, 0 ≤ c →
    (r.N (Sum.elim (aux_sym_5807 (-c) b) (aux_sym_5807 0 fun _ : μ => r₀)) (aux_sym_5807 0 fun _ => c₀)
        (Matrix.fromRows v 1) : ℝ) =
      (Real.exp c - 1) * r.N (aux_sym_5807 0 b) (aux_sym_5807 0 fun _ => c₀) v + Fintype.card μ

variable {r₁ : aux_sym_9784 C R} {r₂ : aux_sym_9784 C' R'} {r : aux_sym_9784 (C × C') (R × R')}

theorem AuxNs2455.aux_sym_5807 (h : AuxNs2455 r₁ r₂ r) (b : κ → R) (a : ι → C) (m : Matrix κ ι ℚ)
    (b' : κ' → R') (a' : ι' → C') (m' : Matrix κ' ι' ℚ) :
    (r.N (aux_sym_5807 0 fun k : κ × κ' => (b k.1, b' k.2)) (aux_sym_5807 0 fun i : ι × ι' => (a i.1, a' i.2))
        (m ⊗ₖ m') : ℝ) =
      r₁.N (aux_sym_5807 0 b) (aux_sym_5807 0 a) m * r₂.N (aux_sym_5807 0 b') (aux_sym_5807 0 a') m' := by
  have e := h (AuxNs5675.aux_sym_5807 0 b) (AuxNs5675.aux_sym_5807 0 a) m (AuxNs5675.aux_sym_5807 0 b')
    (AuxNs5675.aux_sym_5807 0 a') m'
  simp only [Tag.mul, AuxNs5675.aux_sym_5807, add_zero] at e
  exact_mod_cast e

theorem exp_eq_of_matrix_lem_2 {r : aux_sym_9784 C R} (hs : r.AuxNs4561) (b : κ → Tag R) (a : ι → C) (m : Matrix κ ι ℚ)
    (c : ℝ) : (r.N b (aux_sym_5807 c a) m : ℝ) = Real.exp c * r.N b (aux_sym_5807 0 a) m := by
  rw [← hs.col]
  congr 2
  funext i
  simp [aux_sym_5807, Tag.up]

section join
variable {c₀ : C} {r₀ : R} {h_step_49064 : C'} {r₀' : R'} {a : ι → C} {a' : ι' → C'} (v : Matrix μ ι ℚ)
  (v' : Matrix μ' ι' ℚ) (ρ : AuxNs2179 r)

omit [DecidableEq μ] in
theorem matrix_le_lem_50 (hb' : ∀ u j, r.matrixOptionDef_3 (u, a' j) (u, h_step_49064)) (h : ℝ) (k₀ : Tag (R × R')) :
    aux_sym_3327 (v ⊗ₖ v') (ρ.U ∘ aux_sym_5807 h fun i => (a i.1, a' i.2)) ≤
      aux_sym_3327 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ aux_sym_5807 h fun i => (a i.1, h_step_49064)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine le_of_matrix_sum_lem _ _ fun ⟨i₁, i₂⟩ => ⟨fun j => if j.1 = i₁ then v' j.2 i₂ else 0,
    fun m => by simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₁ = i₁ := by by_contra aux_sym_8036; simp [aux_sym_8036] at hj
    exact aux_le_lem_2602 ρ (hb' _ _) h k₀

omit [DecidableEq μ'] in
theorem matrix_le_lem_45 (hb : ∀ i u', r.matrixOptionDef_3 (a i, u') (c₀, u')) (h : ℝ) (k₀ : Tag (R × R')) :
    aux_sym_3327 (v ⊗ₖ v') (ρ.U ∘ aux_sym_5807 h fun i => (a i.1, a' i.2)) ≤
      aux_sym_3327 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ aux_sym_5807 h fun i => (c₀, a' i.2)) ⊔ pow _ (ρ.K k₀) := by
  classical
  refine le_of_matrix_sum_lem _ _ fun ⟨i₁, i₂⟩ => ⟨fun j => if j.2 = i₂ then v j.1 i₁ else 0,
    fun m => by
      simp [Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_comm], ?_⟩
  · rintro ⟨j₁, j₂⟩ hj
    obtain rfl : j₂ = i₂ := by by_contra aux_sym_8036; simp [aux_sym_8036] at hj
    exact aux_le_lem_2602 ρ (hb _ _) h k₀

def auxDef_6663 (c₀ : C) (h_step_49064 : C') (a : ι → C) (a' : ι' → C') (μ μ' : Type) :
    (ι × μ') ⊕ (μ × ι') → C × C' :=
  Sum.elim (fun i => (a i.1, h_step_49064)) fun i => (c₀, a' i.2)

theorem matrix_lem_94 (h : ℝ) :
    aux_sym_3327 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
        (ρ.U ∘ aux_sym_5807 h (auxDef_6663 c₀ h_step_49064 a a' μ μ')) =
      aux_sym_3327 (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ aux_sym_5807 h fun i => (a i.1, h_step_49064)) ⊔
        aux_sym_3327 ((1 : Matrix μ μ ℚ) ⊗ₖ v') (ρ.U ∘ aux_sym_5807 h fun i => (c₀, a' i.2)) := by
  rw [← aux_sym_8394]
  congr 1
  funext x
  cases x <;> rfl

theorem matrix_le_lem_21 (h : ℝ) :
    aux_sym_3327 (Matrix.fromCols v 1 ⊗ₖ Matrix.fromCols v' 1) (ρ.U ∘ fun i =>
        (Sum.elim (aux_sym_5807 h a) (aux_sym_5807 0 fun _ : μ => c₀) i.1).mul
          (Sum.elim (aux_sym_5807 h a') (aux_sym_5807 0 fun _ : μ' => h_step_49064) i.2)) ≤
      (aux_sym_3327 (v ⊗ₖ v') (ρ.U ∘ aux_sym_5807 (h + h) fun i => (a i.1, a' i.2)) ⊔
        aux_sym_3327 (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
          (ρ.U ∘ aux_sym_5807 h (auxDef_6663 c₀ h_step_49064 a a' μ μ'))) ⊔
        aux_sym_3327 ((1 : Matrix μ μ ℚ) ⊗ₖ (1 : Matrix μ' μ' ℚ)) (ρ.U ∘ aux_sym_5807 0 fun _ => (c₀, h_step_49064)) := by
  refine le_of_matrix_lem_192 ?_
  rintro ⟨i | u, j | u'⟩
  on_goal 4 => refine le_sup_of_le_right ?_; convert le_of_matrix_lem_77 _ _ (u, u') using 2
  on_goal 3 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert le_of_matrix_lem_77 _ _ (Sum.inr (u, j)) using 2
  on_goal 2 =>
    refine le_sup_of_le_left (le_sup_of_le_right ?_)
    convert le_of_matrix_lem_77 _ _ (Sum.inl (i, u')) using 2
  on_goal 1 =>
    refine le_sup_of_le_left (le_sup_of_le_left ?_); convert le_of_matrix_lem_77 _ _ (i, j) using 2
  all_goals try funext m
  all_goals simp [Tag.mul, aux_sym_5807, auxDef_6663, Matrix.kroneckerMap_apply]

variable {v v'}
theorem aux_sym_8333 (hs : r.AuxNs4561) (hm : AuxNs2455 r₁ r₂ r) (hp : matrixExpCardDef r₁ c₀ r₀ a v)
    (hp' : matrixExpCardDef r₂ h_step_49064 r₀' a' v')
    (hu : (r₁.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (aux_sym_5807 0 fun _ => r₀') (aux_sym_5807 0 fun _ => h_step_49064) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ i u', r.matrixOptionDef_3 (a i, u') (c₀, u')) (hb' : ∀ u j, r.matrixOptionDef_3 (u, a' j) (u, h_step_49064)) :
    (r.N (aux_sym_5807 0 fun _ => (r₀, r₀')) (aux_sym_5807 0 (auxDef_6663 c₀ h_step_49064 a a' μ μ'))
      (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v')) : ℝ) =
      r₁.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 a) v * Fintype.card μ' +
        Fintype.card μ * r₂.N (aux_sym_5807 0 fun _ => r₀') (aux_sym_5807 0 a') v' -
        r₁.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 a) v * r₂.N (aux_sym_5807 0 fun _ => r₀') (aux_sym_5807 0 a') v' := by
  obtain ⟨ρ⟩ := AuxNs1445.aux_nonempty_lem_31 r
  have hk : (aux_sym_5807 0 fun _ : μ × μ' => (r₀, r₀')) = fun _ => (⟨(r₀, r₀'), 0⟩ : Tag (R × R')) := rfl
  have hP := hm.aux_sym_5807 (fun _ => r₀) a v (fun _ => r₀') a' v'
  have hD : ∀ c, (r.N (aux_sym_5807 0 fun _ => (r₀, r₀')) (aux_sym_5807 c fun i => (a i.1, a' i.2)) (v ⊗ₖ v') : ℝ) =
      Real.exp c *
        (r₁.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 a) v * r₂.N (aux_sym_5807 0 fun _ => r₀') (aux_sym_5807 0 a') v') :=
    fun c => by rw [exp_eq_of_matrix_lem_2 hs, hP]
  have hA := hm.aux_sym_5807 (fun _ => r₀) a v (fun _ => r₀') (fun _ => h_step_49064) (1 : Matrix μ' μ' ℚ)
  have hB := hm.aux_sym_5807 (fun _ => r₀) (fun _ => c₀) (1 : Matrix μ μ ℚ) (fun _ => r₀') a' v'
  have hM := hm.aux_sym_5807 (fun _ => r₀) (fun _ => c₀) (1 : Matrix μ μ ℚ) (fun _ => r₀') (fun _ => h_step_49064)
    (1 : Matrix μ' μ' ℚ)
  have aux_sym_5952 := exp_eq_of_matrix_lem_2 hs (aux_sym_5807 0 fun _ => (r₀, r₀')) (auxDef_6663 c₀ h_step_49064 a a' μ μ')
    (Matrix.fromCols (v ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ v'))
  have h1 := aux_le_lem_9351 ρ.M.toAuxStruct318 (matrix_le_lem_50 v v' ρ hb' 0 ⟨(r₀, r₀'), 0⟩)
    (matrix_le_lem_45 v v' ρ hb 0 ⟨(r₀, r₀'), 0⟩)
  rw [← matrix_lem_94] at h1
  simp only [eq_of_matrix_lem_630, ← hk] at h1
  norm_cast at h1
  have h_step_48525 := NNReal.coe_le_coe.mpr h1
  push_cast at h_step_48525
  rw [hu] at hB hM
  rw [hu'] at hA hM
  refine le_antisymm (by rw [hP, hA, hB] at h_step_48525; linarith)
    ((fun x y (h : ∀ c ≥ (0 : ℝ), _ ≤ _ + x) => le_of_exp_lem_12 (x := x) (y := y) h) _ _
      fun c hc => ?_)
  have hle : ∀ i : ι × ι',
      aux_sym_5807 c (fun i => (a i.1, a' i.2)) i ≤ aux_sym_5807 (c + c) (fun i => (a i.1, a' i.2)) i :=
    fun i => ⟨rfl, show c ≤ c + c by linarith⟩
  have h_step_24688 : aux_sym_3327 (v ⊗ₖ v') (ρ.U ∘ aux_sym_5807 c fun i => (a i.1, a' i.2)) ≤
      aux_sym_3327 (v ⊗ₖ v') (ρ.U ∘ aux_sym_5807 (c + c) fun i => (a i.1, a' i.2)) ⊔
        pow _ (ρ.K ⟨(r₀, r₀'), 0⟩) :=
    le_sup_of_le_left (le_of_matrix_lem_192 fun i =>
      (aux_lem_25864 _ (ρ.fld_2986 (hle i))).trans
        (le_of_matrix_lem_77 (v ⊗ₖ v') (ρ.U ∘ aux_sym_5807 (c + c) fun i => (a i.1, a' i.2)) i))
  have h_step_36932 := (matrix_le_lem_50 v v' ρ hb' c ⟨(r₀, r₀'), 0⟩).trans (sup_le_sup_right
    (le_sup_left.trans (matrix_lem_94 (c₀ := c₀) (h_step_49064 := h_step_49064) (a := a) (a' := a') v v' ρ c).ge) _)
  have h3 := (ρ.M.aux_le_lem_5168 (matrix_le_lem_21 (c₀ := c₀) (h_step_49064 := h_step_49064) (a := a) (a' := a') v v' ρ c)
    (pow _ (ρ.K ⟨(r₀, r₀'), 0⟩))).trans
    ((self_le_add_right _ _).trans (aux_le_lem_9351 ρ.M.toAuxStruct318 (Z := ⊥) bot_le bot_le))
  have comb : ∀ {E S M D X J : ℝ≥0∞}, E ≤ S + M → S + D ≤ X + J → E + D ≤ X + J + M :=
    fun h3 h2 => (add_le_add h3 le_rfl).trans (by rw [add_right_comm]; exact add_le_add h2 le_rfl)
  have h4 := comb h3 (aux_le_lem_9351 ρ.M.toAuxStruct318 h_step_24688 h_step_36932)
  simp only [eq_of_matrix_lem_630, ← hk] at h4
  norm_cast at h4
  have h_step_6129 := NNReal.coe_le_coe.mpr h4
  push_cast at h_step_6129
  have e := hm (aux_sym_5807 0 fun _ : μ => r₀) (Sum.elim (aux_sym_5807 c a) (aux_sym_5807 0 fun _ : μ => c₀))
    (Matrix.fromCols v 1) (aux_sym_5807 0 fun _ : μ' => r₀') (Sum.elim (aux_sym_5807 c a') (aux_sym_5807 0 fun _ : μ' => h_step_49064))
    (Matrix.fromCols v' 1)
  rw [show (fun k : μ × μ' => (aux_sym_5807 0 (fun _ => r₀) k.1).mul (aux_sym_5807 0 (fun _ => r₀') k.2)) =
    aux_sym_5807 0 fun _ => (r₀, r₀') by funext; simp [Tag.mul, aux_sym_5807]] at e
  rw [e, NNReal.coe_mul, hp c hc, hp' c hc, hD, hD, aux_sym_5952, hM, Real.exp_add] at h_step_6129
  nlinarith [h_step_6129]
end join

omit [Fintype ι] in
theorem aux_eq_lem_13368 (h : ℝ) (a : ι → C) : Tag.aux_sym_191 ∘ aux_sym_5807 h a = aux_sym_5807 (-h) a := rfl

theorem matrix_eq_lem_215 (r : aux_sym_9784 C R) (b : κ → C) (a : ι → R) (m : Matrix κ ι ℚ) :
    r.aux_sym_159.N (aux_sym_5807 0 b) (aux_sym_5807 0 a) m = r.N (aux_sym_5807 0 a) (aux_sym_5807 0 b) m.transpose := by
  rw [AuxNs1445.matrix_eq_lem_252, aux_eq_lem_13368, aux_eq_lem_13368, neg_zero]

theorem AuxNs2455.aux_sym_159 (h : AuxNs2455 r₁ r₂ r) : AuxNs2455 r₁.aux_sym_159 r₂.aux_sym_159 r.aux_sym_159 := by
  unfold AuxNs2455
  intros
  simp only [AuxNs1445.matrix_eq_lem_252, ← Matrix.kroneckerMap_transpose]
  rw [← h]
  congr 1 <;> funext x <;> simp [Tag.aux_sym_191, Tag.mul, add_comm]

theorem AuxNs4081.aux_sym_159 {r : aux_sym_9784 C R} {c₀ : C} {r₀ : R} {b : κ → R} {v : Matrix κ μ ℚ}
    (h : AuxNs4081 r c₀ r₀ b v) : matrixExpCardDef r.aux_sym_159 r₀ c₀ b v.transpose := by
  intro c hc
  simpa [AuxNs1445.matrix_eq_lem_252, Matrix.transpose_fromCols, Sum.comp_elim, aux_eq_lem_13368] using h c hc

theorem aux_lem_7281 {r : aux_sym_9784 C R} {τ t₀ : R} (h : r.AuxNs1667 τ t₀) : r.aux_sym_159.matrixOptionDef_3 τ t₀ := by
  intro ι κ _ _ b a m t
  simp only [AuxNs1445.matrix_eq_lem_252]
  convert h (Tag.aux_sym_191 ∘ a) (Tag.aux_sym_191 ∘ b) m.transpose (-t) using 2 <;> funext o <;> cases o <;> rfl

theorem matrix_card_lem {c₀ : C} {r₀ : R} {h_step_49064 : C'} {r₀' : R'} {b : κ → R} {b' : κ' → R'}
    {p : Matrix κ μ ℚ} {p' : Matrix κ' μ' ℚ} (hs : r.AuxNs4561) (hm : AuxNs2455 r₁ r₂ r)
    (hp : AuxNs4081 r₁ c₀ r₀ b p) (hp' : AuxNs4081 r₂ h_step_49064 r₀' b' p')
    (hu : (r₁.N (aux_sym_5807 0 fun _ => r₀) (aux_sym_5807 0 fun _ => c₀) (1 : Matrix μ μ ℚ) : ℝ) = Fintype.card μ)
    (hu' : (r₂.N (aux_sym_5807 0 fun _ => r₀') (aux_sym_5807 0 fun _ => h_step_49064) (1 : Matrix μ' μ' ℚ) : ℝ) =
      Fintype.card μ')
    (hb : ∀ k τ', r.AuxNs1667 (b k, τ') (r₀, τ')) (hb' : ∀ τ k, r.AuxNs1667 (τ, b' k) (τ, r₀')) :
    (r.N (aux_sym_5807 0 (auxDef_6663 r₀ r₀' b b' μ μ')) (aux_sym_5807 0 fun _ => (c₀, h_step_49064))
      (Matrix.fromRows (p ⊗ₖ (1 : Matrix μ' μ' ℚ)) ((1 : Matrix μ μ ℚ) ⊗ₖ p')) : ℝ) =
      r₁.N (aux_sym_5807 0 b) (aux_sym_5807 0 fun _ => c₀) p * Fintype.card μ' +
        Fintype.card μ * r₂.N (aux_sym_5807 0 b') (aux_sym_5807 0 fun _ => h_step_49064) p' -
        r₁.N (aux_sym_5807 0 b) (aux_sym_5807 0 fun _ => c₀) p * r₂.N (aux_sym_5807 0 b') (aux_sym_5807 0 fun _ => h_step_49064) p' := by
  have e := aux_sym_8333 (v := p.transpose) (v' := p'.transpose) hs.aux_sym_159 hm.aux_sym_159 hp.aux_sym_159 hp'.aux_sym_159
    (by rw [matrix_eq_lem_215, Matrix.transpose_one, hu]) (by rw [matrix_eq_lem_215, Matrix.transpose_one, hu'])
    (aux_lem_7281 <| hb · ·) (aux_lem_7281 <| hb' · ·)
  simpa [matrix_eq_lem_215, Matrix.transpose_fromCols, ← Matrix.kroneckerMap_transpose] using e

end aux_sym_4249.AuxNs65.AuxNs5675
