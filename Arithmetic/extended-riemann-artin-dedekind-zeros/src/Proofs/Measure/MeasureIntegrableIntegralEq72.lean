module

public import Proofs.Matrix.MatrixFilterEnnreal2
public import Proofs.Matrix.MatrixEnnrealNnrealLe4
public import Proofs.Measure.MeasureIntegrableIntegralEq65

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4112
open AuxStruct26 AuxStruct26.Sub

variable {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} {I : Finset auxDef_9505} {A : MatrixExpFinsetStruct r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem aux_eq_lem_15105 (x : aux_sym_1917 auxDef_9505) : aux_decl_870 x 0 = aux_sym_1917.aux_sym_256 := by
  simp [aux_decl_870]

private theorem aux_eq_lem_637 y (_ : Bool) : A.pc (aux_decl_870 y 0) = A.pc aux_sym_1917.aux_sym_256 := by
  rw [aux_eq_lem_15105]

private theorem aux_sym_10645 y (_ : Bool) : A.pr (aux_decl_870 y 0) = A.pr aux_sym_1917.aux_sym_256 := by
  rw [aux_eq_lem_15105]

theorem aux_decl_784 (h : AuxNs2687 r) (A : MatrixExpFinsetStruct r I) {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) :
    AuxNs1711 A.r (fun (_ : Bool) y => A.pc (aux_decl_870 x y)) (fun _ y => A.pr (aux_decl_870 x y))
      fun _ _ => aux_sym_1917.aux_sym_4755 I x x :=
  let ⟨q, ξ, r', hF, hg, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.of_finset_lem_24
  ⟨q, ξ, r', hF, hg, fun b a m => by
    rw [← hN]
    exact A.agree (fun k => ⟨aux_decl_870 x (b k).2.1, (b k).2.2⟩) (fun i => ⟨aux_decl_870 x (a i).2.1, (a i).2.2⟩)
      m (fun _ => hx.aux_decl_870 _) fun _ => hx.aux_decl_870 _⟩

abbrev AuxNs187 (ρ : AuxNs2179 A.r) : ρ.Sub Unit := ρ.K ⟨A.pr aux_sym_1917.aux_sym_256, 0⟩
abbrev aux_sym_7338 (ρ : AuxNs2179 A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc aux_sym_1917.aux_sym_256, c⟩
abbrev aux_sym_6716 (ρ : AuxNs2179 A.r) (x : aux_sym_1917 auxDef_9505) (c b : ℝ) : ρ.Sub Unit :=
  ρ.aux_sym_23 ⟨A.pr aux_sym_1917.aux_sym_256, 0⟩ (fun y => A.pc (aux_decl_870 x y)) c b
def auxDef_12695 (A : MatrixExpFinsetStruct r I) (u : A.C) : Prop :=
  u = A.pc aux_sym_1917.aux_sym_256 ∨ ∃ x b, AuxNs2717 I x ∧ 0 < aux_sym_9948 I x ∧ u = A.aux_sym_6786 x b

section cut
variable {C R : Type} {r : aux_sym_9784 C R} (ρ : AuxNs2179 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem aux_lem_20811 : ρ.K k₀ ≤ ρ.aux_sym_23 k₀ γ c b :=
  (ρ.aux_eq_lem_1104 k₀ γ c b).2 fun _ ⟨_, _, e⟩ => e ▸ le_sup_right

theorem aux_sym_10251 {y : ℝ} (hy : 0 ≤ y) : ρ.aux_sym_23 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.aux_eq_lem_1104 k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem aux_le_lem_5982 : ρ.aux_sym_23 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa using aux_sym_10251 ρ k₀ γ c b le_rfl
end cut

theorem aux_sym_3676 (b : ℝ) : auxDef_1027 0 b = if b ≤ 0 then 1 else 0 := by
  unfold auxDef_1027; split_ifs <;> simp [*]

variable (ρ : AuxNs2179 A.r)

theorem aux_le_lem_3339 (x : aux_sym_1917 auxDef_9505) (c b : ℝ) : aux_sym_6716 ρ x c b ≤ aux_sym_7338 ρ c ⊔ AuxNs187 ρ := by
  simpa only [aux_eq_lem_15105] using aux_le_lem_5982 ρ ⟨A.pr aux_sym_1917.aux_sym_256, 0⟩ (fun y => A.pc (aux_decl_870 x y)) c b

theorem aux_sym_3456 (h : AuxNs2687 r) {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) (b : ℝ) :
    (∃ u, auxDef_12695 A u ∧ ∀ c, aux_sym_6716 ρ x c b = ρ.U ⟨u, c⟩ ⊔ AuxNs187 ρ) ∨ ∀ c, aux_sym_6716 ρ x c b = AuxNs187 ρ := by
  have hF := aux_decl_784 h A hx
  rcases lt_or_ge 0 (aux_sym_9948 I x) with hs | hs
  · exact Or.inl ⟨A.aux_sym_6786 x b, Or.inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      (hF.aux_eq_lem_1522 (aux_eq_lem_637 x) (aux_sym_10645 x) ρ A.aux_sym_595 true (Real.sqrt_pos.1 hs) (A.source x b hx hs)
        c).symm⟩
  have h0 : √(aux_sym_1917.aux_sym_4755 I x x) = 0 := le_antisymm hs (Real.sqrt_nonneg _)
  have hrel := fun c => hF.exp_ennreal_lem (aux_eq_lem_637 x) (aux_sym_10645 x) ρ true c b
  by_cases hb : b ≤ 0 <;> simp only [h0, aux_sym_3676, hb, ↓reduceIte] at hrel
  · refine Or.inl ⟨A.pc aux_sym_1917.aux_sym_256, Or.inl rfl, fun c =>
      le_antisymm (aux_le_lem_3339 ρ x c b) (ρ.M.strict ?_)⟩
    have hU : ρ.M.rel (aux_sym_7338 ρ c ⊔ AuxNs187 ρ) (AuxNs187 ρ) = ENNReal.ofReal (Real.exp c) := by
      rw [AuxStruct318.aux_eq_lem_15046, AuxNs2179.aux_lem_32056]
      congr 1
      simpa [aux_eq_lem_15105] using hF.aux_eq_lem_117 (aux_eq_lem_637 x) (aux_sym_10645 x) true le_rfl c 0
    have := ρ.M.rel_add (aux_lem_20811 ρ _ _ c b) (aux_le_lem_3339 ρ x c b)
    rw [hU, hrel c, mul_one] at this
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (by rw [zero_add]; exact this.symm)
  · exact Or.inr fun c => le_antisymm
      (ρ.M.strict (by simp [hrel])) (aux_lem_20811 ρ _ _ c b)

omit [DecidableEq σ] in
theorem aux_lem_20820 (h : AuxNs2687 r) {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) (b : ℝ) (v : σ → ℚ) :
    ∃ u w, auxDef_12695 A u ∧ ∀ c, aux_sym_139 v (aux_sym_6716 ρ x c b) ⊔ pow σ (AuxNs187 ρ) =
      aux_sym_139 w (ρ.U ⟨u, c⟩) ⊔ pow σ (AuxNs187 ρ) := by
  rcases aux_sym_3456 ρ h hx b with ⟨u, hu, he⟩ | he
  · exact ⟨u, v, hu, fun c => by rw [he, aux_eq_lem_1683, sup_assoc, sup_eq_right.2 (aux_le_lem_1026 v _)]⟩
  · exact ⟨A.pc aux_sym_1917.aux_sym_256, fun _ => 0, Or.inl rfl, fun c => by
      rw [he, sup_eq_right.2 (aux_le_lem_1026 v _), aux_lem_28399, bot_sup_eq]⟩

theorem eq_of_matrix_lem_630 {C R : Type} [Preorder C] [Preorder R] {r : AuxNs1445 C R} (ρ : AuxNs2179 r) (k : R)
    (a : ι → C) (w : Matrix σ ι ℚ) :
    ρ.M.rel (aux_sym_3327 w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [AuxStruct318.aux_eq_lem_15046, ← matrix_eq_lem_342]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def aux_decl_189 (ρ : AuxNs2179 A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (aux_sym_7338 ρ c ⊔ AuxNs187 ρ)

def matrixDef_280 (ρ : AuxNs2179 A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  aux_sym_3327 w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (AuxNs187 ρ)

section matrixDef_280
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem exp_ennreal_lem_5 (c : ℝ) : ρ.M.rel (matrixDef_280 ρ u w c) (pow σ (AuxNs187 ρ)) =
    ENNReal.ofReal
      (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr aux_sym_1917.aux_sym_256, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  have := A.aux_sym_595.col (fun _ : σ => (⟨A.pr aux_sym_1917.aux_sym_256, 0⟩ : Tag A.R)) (fun i => ⟨u i, 0⟩) w c
  simp only [Function.comp_def, Tag.up, zero_add] at this
  rw [matrixDef_280, eq_of_matrix_lem_630, ← this, ENNReal.ofReal_coe_nnreal]

theorem exp_ennreal_lem_2 (hu : ∀ i, auxDef_12695 A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (matrixDef_280 ρ u w c ⊔ aux_decl_189 ρ σ c') (pow σ (AuxNs187 ρ)) =
      ENNReal.ofReal ((Real.exp c - Real.exp c') *
        A.r.N (fun _ : σ => ⟨A.pr aux_sym_1917.aux_sym_256, 0⟩) (fun i => ⟨u i, 0⟩) w +
          Real.exp c' * Fintype.card σ) := by
  have e : matrixDef_280 ρ u w c ⊔ aux_decl_189 ρ σ c' = aux_sym_3327 (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc aux_sym_1917.aux_sym_256, c'⟩) ⊔ pow σ (AuxNs187 ρ) := by
    rw [Sum.comp_elim, aux_sym_8394, matrixDef_280, aux_decl_189, aux_eq_lem_14886, sup_sup_sup_comm, sup_idem]
    congr 2
    exact (matrix_eq_lem_307 _).symm
  have hs := A.aux_sym_595.col (fun _ : σ => (⟨A.pr aux_sym_1917.aux_sym_256, 0⟩ : Tag A.R))
    (Sum.elim (fun i => (⟨u i, c - c'⟩ : Tag A.C)) fun _ : σ => ⟨A.pc aux_sym_1917.aux_sym_256, 0⟩)
    (Matrix.fromCols w 1) c'
  rw [A.aux_sym_1332 u w (c - c') (sub_nonneg.2 hc) hu, Sum.comp_elim] at hs
  simp only [Function.comp_def, Tag.up, sub_add_cancel, add_sub_cancel, zero_add, add_zero] at hs
  rw [e, eq_of_matrix_lem_630, ← ENNReal.ofReal_coe_nnreal, hs,
    show Real.exp c = Real.exp (c - c') * Real.exp c' by rw [← Real.exp_add, sub_add_cancel]]
  congr 1
  ring
end matrixDef_280

variable (v : Matrix σ ι ℚ) (x : ι → aux_sym_1917 auxDef_9505) (β₀ : ι → ℝ)

def aux_sym_8131 (β c : ℝ) : ρ.Sub σ := (aux_sym_3327 v fun i => aux_sym_6716 ρ (x i) c (β - β₀ i)) ⊔ pow σ (AuxNs187 ρ)

def auxDef_12157 (β : ℝ) : ℝ := (ρ.M.rel (aux_sym_8131 ρ v x β₀ β 0) (pow σ (AuxNs187 ρ))).toReal

omit [DecidableEq σ] in
theorem aux_lem_876 {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') :
    aux_sym_8131 ρ v x β₀ β c ≤ aux_sym_8131 ρ v x β₀ β' c' :=
  sup_le_sup_right (le_of_matrix_lem_97 v fun _ => ρ.aux_sym_3433 _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem aux_le_lem_3651 (β c : ℝ) : aux_sym_8131 ρ v x β₀ β c ≤ aux_decl_189 ρ σ c :=
  sup_le (le_of_matrix_lem_132 v fun _ => aux_le_lem_3339 ρ _ c _) (aux_lem_22845 le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem matrix_eq_lem_152 (h : AuxNs2687 r) (hx : ∀ i, AuxNs2717 I (x i)) (β : ℝ) :
    ∃ (u : ι → A.C) (w : Matrix σ ι ℚ), (∀ i, auxDef_12695 A (u i)) ∧
      ∀ c, aux_sym_8131 ρ v x β₀ β c = matrixDef_280 ρ u w c := by
  choose u w hu he using fun i => aux_lem_20820 ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, fun m i => w i m, hu, fun c => eq_of_matrix_lem_663 fun i => he i c⟩

theorem aux_sym_5493 (h : AuxNs2687 r) (hx : ∀ i, AuxNs2717 I (x i)) :
    AuxNs568 (pow σ (AuxNs187 ρ)) (aux_sym_8131 ρ v x β₀) (aux_decl_189 ρ σ) (auxDef_12157 ρ v x β₀) := by
  have hrel : ∀ β c, ρ.M.rel (aux_sym_8131 ρ v x β₀ β c) (pow σ (AuxNs187 ρ)) =
      ENNReal.ofReal (Real.exp c * auxDef_12157 ρ v x β₀ β) := fun β c => by
    obtain ⟨u, w, -, he⟩ := matrix_eq_lem_152 ρ v β₀ h hx β
    simp only [auxDef_12157, he, exp_ennreal_lem_5, Real.exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
      ENNReal.coe_toReal]
  refine ⟨fun _ _ => le_sup_right, aux_lem_876 ρ v x β₀, fun c c' hc =>
      aux_lem_22845 (sup_le_sup_right (ρ.fld_2986 (a := ⟨_, c⟩) (b := ⟨_, c'⟩) ⟨rfl, hc⟩) _),
    aux_le_lem_3651 ρ v x β₀, fun a b hab => ENNReal.toReal_mono (by simp [hrel])
      (ρ.M.aux_le_lem_5168 (aux_lem_876 ρ v x β₀ hab le_rfl) _), fun _ => ENNReal.toReal_nonneg,
    hrel, fun β {c c'} hc => ?_⟩
  obtain ⟨u, w, hu, he⟩ := matrix_eq_lem_152 ρ v β₀ h hx β
  have h2 := exp_ennreal_lem_2 ρ u w hu (le_refl c')
  rw [sub_self, zero_mul, zero_add,
    sup_eq_right.2 ((he c').symm.trans_le (aux_le_lem_3651 ρ v x β₀ β c'))] at h2
  have h3 := ρ.M.rel_add (A := matrixDef_280 ρ u w c ⊔ aux_decl_189 ρ σ c') (B := aux_decl_189 ρ σ c')
    (aux_lem_22845 le_sup_right) le_sup_right
  rw [exp_ennreal_lem_2 ρ u w hu hc, AuxStruct318.aux_eq_lem_15046, ← he, h2,
    ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 hc)) (NNReal.coe_nonneg _))
      (by positivity)] at h3
  rw [auxDef_12157, he 0, exp_ennreal_lem_5, Real.exp_zero, one_mul, ENNReal.ofReal_coe_nnreal,
    ENNReal.coe_toReal]
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 h3.symm

def aux_decl_226 (ρ : AuxNs2179 A.r) (v : Matrix σ ι ℚ) (x : ι → aux_sym_1917 auxDef_9505) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  aux_sym_3327 v (ρ.U ∘ fun i => ⟨A.pc (aux_decl_870 (x i) a), a * β₀ i⟩) ⊔ pow σ (AuxNs187 ρ)

omit [DecidableEq σ] in
theorem aux_le_lem_8060 {a : ℝ} (ha : 0 < a) (β : ℝ) :
    aux_sym_8131 ρ v x β₀ β (a * β) ≤ aux_decl_226 ρ v x β₀ a := by
  rw [aux_sym_8131, aux_decl_226]
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have h1 := aux_sym_10251 ρ ⟨A.pr aux_sym_1917.aux_sym_256, 0⟩ (fun y => A.pc (aux_decl_870 (x i) y)) (a * β) (β - β₀ i) ha.le
  rw [mul_sub, sub_sub_cancel] at h1
  have h2 := le_of_matrix_lem_77 v (ρ.U ∘ fun i => (⟨A.pc (aux_decl_870 (x i) a), a * β₀ i⟩ : Tag A.C)) i
  exact (aux_lem_25864 _ h1).trans ((aux_le_lem_2072 _ _ _).trans (sup_le_sup_right h2 _))

omit [DecidableEq σ] in
theorem finset_le_of_ennreal_nnreal_lem_3 (h : AuxNs2687 r) (hx : ∀ i, AuxNs2717 I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (aux_decl_226 ρ v x β₀ a)
      ((B.sup fun β => aux_sym_8131 ρ v x β₀ β (a * β)) ⊔ pow σ (AuxNs187 ρ)) ≤ ε := by
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i =>
    (aux_decl_784 h A (hx i)).finset_le_of_ennreal_nnreal_lem (aux_eq_lem_637 (x i)) (aux_sym_10645 (x i)) ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), (aux_le_lem_7190 _ _ _ _).trans
    (add_le_of_le_of_nonpos ((sum_le_of_matrix_lem_24 _ v _ _ fun i => (aux_le_lem_2072 _ _ _).trans
      (sup_le ?_ le_sup_right)).trans ((sum_le_sum fun i _ => hB i).trans
        ((ENNReal.sum_le_tsum _).trans hsum.le))) (ρ.M.aux_sym_7315 le_sup_right).le)⟩
  refine Finset.sup_induction (p := fun Y => aux_sym_139 (fun m => v m i) Y ≤ _)
    ((aux_le_lem_1026 _ _).trans ((aux_lem_22845 bot_le).trans le_sup_right))
    (fun _ h₁ _ h₂ => (aux_eq_lem_1683 _ _ _).trans_le (sup_le h₁ h₂)) fun b hb => ?_
  have := le_of_matrix_lem_77 v (fun j => aux_sym_6716 ρ (x j) (a * (β₀ i + b)) (β₀ i + b - β₀ j)) i
  simp only [add_sub_cancel_left] at this
  simp only [← mul_add]
  exact this.trans (le_sup_left.trans ((Finset.le_sup (f := fun β => aux_sym_8131 ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ _, mem_image_of_mem _ hb⟩)).trans le_sup_left))

theorem aux_sym_2154 (h : AuxNs2687 r) (hx : ∀ i, AuxNs2717 I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * auxDef_12157 ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr aux_sym_1917.aux_sym_256, 0⟩) (fun i => ⟨A.pc (aux_decl_870 (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * auxDef_12157 ρ v x β₀ β :=
  (aux_sym_5493 ρ v β₀ h hx).aux_eq_lem_14209 ha (aux_le_lem_8060 ρ v β₀ ha) (NNReal.coe_nonneg _)
    (by rw [aux_decl_226, eq_of_matrix_lem_630, ENNReal.ofReal_coe_nnreal]) fun _ => finset_le_of_ennreal_nnreal_lem_3 ρ v β₀ h hx ha

end aux_sym_4249.AuxNs65.AuxNs4112
