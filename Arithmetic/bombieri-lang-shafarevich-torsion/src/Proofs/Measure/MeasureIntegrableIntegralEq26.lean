module

public import Proofs.Matrix.MatrixFilterNorm2
public import Proofs.Matrix.MatrixEnnrealNnrealLe2
public import Proofs.Measure.MeasureIntegrableIntegralEq19

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4112
open AuxStruct26 AuxStruct26.Sub

variable {r : aux_sym_9784 (aux_sym_1917 auxDef_9505) (aux_sym_1917 auxDef_9505)} {I : Finset auxDef_9505} {A : MatrixExpFinsetStruct r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem aux_eq_lem_15105 (x : aux_sym_1917 auxDef_9505) : aux_decl_870 x 0 = aux_sym_1917.aux_sym_256 := ite_eq_left le_rfl

theorem aux_decl_784 (h : AuxNs2687 r) (A : MatrixExpFinsetStruct r I) {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) :
    AuxNs1711 A.r (fun (_ : Bool) y => A.pc (aux_decl_870 x y)) (fun _ y => A.pr (aux_decl_870 x y))
      fun _ _ => aux_sym_1917.aux_sym_4755 I x x := by
  obtain ⟨q, ξ, r', hr', hξ, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.of_finset_lem_24
  refine ⟨q, ξ, r', hr', hξ, fun b a m => (A.agree (fun k => ⟨aux_decl_870 x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨aux_decl_870 x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.aux_decl_870 _) fun _ => hx.aux_decl_870 _).trans (hN b a m)⟩

abbrev AuxNs187 (ρ : AuxNs2179 A.r) : ρ.Sub Unit := ρ.K ⟨A.pr aux_sym_1917.aux_sym_256, 0⟩
abbrev aux_sym_7338 (ρ : AuxNs2179 A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc aux_sym_1917.aux_sym_256, c⟩
abbrev aux_sym_6716 (ρ : AuxNs2179 A.r) (x : aux_sym_1917 auxDef_9505) (c b : ℝ) : ρ.Sub Unit :=
  ρ.aux_sym_23 ⟨A.pr aux_sym_1917.aux_sym_256, 0⟩ (fun y => A.pc (aux_decl_870 x y)) c b
def auxDef_12695 (A : MatrixExpFinsetStruct r I) (u : A.C) : Prop :=
  u = A.pc aux_sym_1917.aux_sym_256 ∨ ∃ x b, AuxNs2717 I x ∧ 0 < aux_sym_9948 I x ∧ u = A.aux_sym_6786 x b

section cut
variable {C R : Type} {r : aux_sym_9784 C R} (ρ : AuxNs2179 r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem aux_lem_20811 : ρ.K k₀ ≤ ρ.aux_sym_23 k₀ γ c b :=
  (ρ.aux_eq_lem_1104 k₀ γ c b).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem aux_sym_10251 {y : ℝ} (hy : 0 ≤ y) : ρ.aux_sym_23 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.aux_eq_lem_1104 k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem aux_le_lem_5982 : ρ.aux_sym_23 k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa only [zero_mul, sub_zero] using aux_sym_10251 ρ k₀ γ c b le_rfl
end cut

theorem aux_sym_3676 (b : ℝ) : auxDef_1027 0 b = if b ≤ 0 then 1 else 0 := by
  rw [auxDef_1027]
  split_ifs with hb <;> simp [hb]

variable (ρ : AuxNs2179 A.r)

theorem aux_le_lem_3339 (x : aux_sym_1917 auxDef_9505) (c b : ℝ) : aux_sym_6716 ρ x c b ≤ aux_sym_7338 ρ c ⊔ AuxNs187 ρ := by
  simpa only [aux_eq_lem_15105] using aux_le_lem_5982 ρ ⟨A.pr aux_sym_1917.aux_sym_256, 0⟩ (fun y => A.pc (aux_decl_870 x y)) c b

theorem aux_sym_3456 (h : AuxNs2687 r) {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) (b : ℝ) :
    (∃ u, auxDef_12695 A u ∧ ∀ c, aux_sym_6716 ρ x c b = ρ.U ⟨u, c⟩ ⊔ AuxNs187 ρ) ∨ ∀ c, aux_sym_6716 ρ x c b = AuxNs187 ρ := by
  have hc : ∀ _ : Bool, A.pc (aux_decl_870 x 0) = A.pc aux_sym_1917.aux_sym_256 := fun _ => by rw [aux_eq_lem_15105]
  have hr : ∀ _ : Bool, A.pr (aux_decl_870 x 0) = A.pr aux_sym_1917.aux_sym_256 := fun _ => by rw [aux_eq_lem_15105]
  rcases (aux_sym_4642 I x).eq_or_lt with h₀ | h₀
  · have len : ∀ c, ρ.M.rel (aux_sym_6716 ρ x c b) (AuxNs187 ρ) = ENNReal.ofReal (Real.exp c * if b ≤ 0 then 1 else 0) :=
      fun c => by rw [(aux_decl_784 h A hx).exp_ennreal_lem hc hr ρ true c b, ← h₀, Real.sqrt_zero, aux_sym_3676]
    by_cases hb : b ≤ 0
    · refine .inl ⟨_, .inl rfl, fun c => le_antisymm (aux_le_lem_3339 ρ x c b) (ρ.M.strict ?_)⟩
      have e := ρ.M.rel_add (aux_lem_20811 ρ _ _ c b) (aux_le_lem_3339 ρ x c b)
      have one := (aux_decl_784 h A hx).aux_eq_lem_117 hc hr true le_rfl c 0
      rw [aux_eq_lem_15105] at one
      rw [ρ.M.aux_eq_lem_15046, ρ.aux_lem_32056, one, len, ite_eq_left hb] at e
      simp only [sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        add_zero] at e
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (zero_add _).symm)
    · refine .inr fun c => le_antisymm (ρ.M.strict ?_) (aux_lem_20811 ρ _ _ c b)
      rw [len, ite_eq_right hb, mul_zero, ENNReal.ofReal_zero]
  · have hs : 0 < aux_sym_9948 I x := Real.sqrt_pos.2 h₀
    exact .inl ⟨_, .inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      ((aux_decl_784 h A hx).aux_eq_lem_1522 hc hr ρ A.aux_sym_595 true h₀ (A.source x b hx hs) c).symm⟩

omit [DecidableEq σ] in
theorem aux_lem_20820 (h : AuxNs2687 r) {x : aux_sym_1917 auxDef_9505} (hx : AuxNs2717 I x) (b : ℝ) (v : σ → ℚ) : ∃ u w, auxDef_12695 A u ∧
    ∀ c, aux_sym_139 v (aux_sym_6716 ρ x c b) ⊔ pow σ (AuxNs187 ρ) = aux_sym_139 w (ρ.U ⟨u, c⟩) ⊔ pow σ (AuxNs187 ρ) := by
  rcases aux_sym_3456 ρ h hx b with ⟨u, hu, e⟩ | e
  · refine ⟨u, v, hu, fun c => ?_⟩
    rw [e, aux_eq_lem_1683, sup_assoc, sup_eq_right.2 (aux_le_lem_1026 _ _)]
  · refine ⟨_, fun _ => 0, .inl rfl, fun c => ?_⟩
    rw [e, aux_lem_28399, bot_sup_eq, sup_eq_right.2 (aux_le_lem_1026 _ _)]

theorem eq_of_matrix_lem_630 {C R : Type} [Preorder C] [Preorder R] {r : AuxNs1445 C R} (ρ : AuxNs2179 r) (k : R) (a : ι → C)
    (w : Matrix σ ι ℚ) : ρ.M.rel (aux_sym_3327 w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [ρ.M.aux_eq_lem_15046, ← matrix_eq_lem_342]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def aux_decl_189 (ρ : AuxNs2179 A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (aux_sym_7338 ρ c ⊔ AuxNs187 ρ)

def matrixDef_280 (ρ : AuxNs2179 A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  aux_sym_3327 w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (AuxNs187 ρ)

section matrixDef_280
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem exp_ennreal_lem_5 (c : ℝ) : ρ.M.rel (matrixDef_280 ρ u w c) (pow σ (AuxNs187 ρ)) =
    ENNReal.ofReal (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr aux_sym_1917.aux_sym_256, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  rw [matrixDef_280, eq_of_matrix_lem_630, ← A.aux_sym_595.col, ENNReal.ofReal_coe_nnreal]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem exp_ennreal_lem_2 (hu : ∀ i, auxDef_12695 A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (matrixDef_280 ρ u w c ⊔ aux_decl_189 ρ σ c') (pow σ (AuxNs187 ρ)) = ENNReal.ofReal ((Real.exp c - Real.exp c') *
      A.r.N (fun _ : σ => ⟨A.pr aux_sym_1917.aux_sym_256, 0⟩) (fun i => ⟨u i, 0⟩) w + Real.exp c' * Fintype.card σ) := by
  have e : matrixDef_280 ρ u w c ⊔ aux_decl_189 ρ σ c' = aux_sym_3327 (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc aux_sym_1917.aux_sym_256, c'⟩) ⊔ pow σ (AuxNs187 ρ) := by
    rw [matrixDef_280, aux_decl_189, aux_eq_lem_14886, Sum.comp_elim, aux_sym_8394, ← sup_sup_distrib_right, ← matrix_eq_lem_307 (aux_sym_7338 ρ c')]
    rfl
  have tags : (Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc aux_sym_1917.aux_sym_256, c'⟩ : ι ⊕ σ → Tag A.C) =
      Tag.up c' ∘ Sum.elim (fun i => ⟨u i, c - c'⟩) fun _ : σ => ⟨A.pc aux_sym_1917.aux_sym_256, 0⟩ := by
    funext i
    cases i <;> simp [Tag.up]
  rw [e, eq_of_matrix_lem_630, ← ENNReal.ofReal_coe_nnreal, tags, A.aux_sym_595.col, A.aux_sym_1332 u w _ (sub_nonneg.2 hc) hu,
    Real.exp_sub]
  congr 1
  field_simp
end matrixDef_280

variable (v : Matrix σ ι ℚ) (x : ι → aux_sym_1917 auxDef_9505) (β₀ : ι → ℝ)

def aux_sym_8131 (β c : ℝ) : ρ.Sub σ := (aux_sym_3327 v fun i => aux_sym_6716 ρ (x i) c (β - β₀ i)) ⊔ pow σ (AuxNs187 ρ)

def auxDef_12157 (β : ℝ) : ℝ := (ρ.M.rel (aux_sym_8131 ρ v x β₀ β 0) (pow σ (AuxNs187 ρ))).toReal

omit [DecidableEq σ] in
theorem aux_lem_876 {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') : aux_sym_8131 ρ v x β₀ β c ≤ aux_sym_8131 ρ v x β₀ β' c' :=
  sup_le_sup_right (le_of_matrix_lem_97 _ fun _ => ρ.aux_sym_3433 _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem aux_le_lem_3651 (β c : ℝ) : aux_sym_8131 ρ v x β₀ β c ≤ aux_decl_189 ρ σ c :=
  sup_le (le_of_matrix_lem_132 _ fun _ => aux_le_lem_3339 ρ _ _ _) (aux_lem_22845 le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem matrix_eq_lem_152 (h : AuxNs2687 r) (hx : ∀ i, AuxNs2717 I (x i)) (β : ℝ) : ∃ (u : ι → A.C) (w : Matrix σ ι ℚ),
    (∀ i, auxDef_12695 A (u i)) ∧ ∀ c, aux_sym_8131 ρ v x β₀ β c = matrixDef_280 ρ u w c := by
  choose u w hu e using fun i => aux_lem_20820 ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, Matrix.of fun m i => w i m, hu, fun c => eq_of_matrix_lem_663 fun i => e i c⟩

theorem aux_sym_5493 (h : AuxNs2687 r) (hx : ∀ i, AuxNs2717 I (x i)) :
    AuxNs568 (pow σ (AuxNs187 ρ)) (aux_sym_8131 ρ v x β₀) (aux_decl_189 ρ σ) (auxDef_12157 ρ v x β₀) := by
  choose u w hu e using matrix_eq_lem_152 ρ v β₀ h hx
  have len : ∀ β, auxDef_12157 ρ v x β₀ β = A.r.N (fun _ : σ => ⟨A.pr aux_sym_1917.aux_sym_256, 0⟩) (fun i => ⟨u β i, 0⟩) (w β) :=
    fun β => by rw [auxDef_12157, e, exp_ennreal_lem_5, Real.exp_zero, one_mul, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
  have rel : ∀ β c, ρ.M.rel (aux_sym_8131 ρ v x β₀ β c) (pow σ (AuxNs187 ρ)) =
      ENNReal.ofReal (Real.exp c * auxDef_12157 ρ v x β₀ β) := fun β c => by rw [len, e, exp_ennreal_lem_5]
  refine ⟨fun _ _ => le_sup_right, aux_lem_876 ρ v x β₀, fun c c' hc => ?_, aux_le_lem_3651 ρ v x β₀, fun β β' hβ => ?_,
    fun _ => ENNReal.toReal_nonneg, rel, fun β c c' hc => ?_⟩
  · exact aux_lem_22845 (sup_le_sup_right (ρ.fld_2986 (show (⟨_, c⟩ : Tag A.C) ≤ ⟨_, c'⟩ from ⟨rfl, hc⟩)) _)
  · exact ENNReal.toReal_mono (rel β 0 ▸ ENNReal.ofReal_ne_top)
      (ρ.M.aux_le_lem_5168 (aux_lem_876 ρ v x β₀ hβ le_rfl) _)
  · have low := exp_ennreal_lem_2 ρ (u β) (w β) (hu β) (le_refl c')
    rw [← e, sup_eq_right.2 (aux_le_lem_3651 ρ v x β₀ β c'), sub_self, zero_mul, zero_add] at low
    have join := exp_ennreal_lem_2 ρ (u β) (w β) (hu β) hc
    have h₁ : 0 ≤ Real.exp c - Real.exp c' := sub_nonneg.2 (Real.exp_le_exp.2 hc)
    rw [← e, ρ.M.rel_add (B := aux_decl_189 ρ σ c') (aux_lem_22845 le_sup_right) le_sup_right, ρ.M.aux_eq_lem_15046, low,
      ENNReal.ofReal_add (by positivity) (by positivity), ← len] at join
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 join

def aux_decl_226 (ρ : AuxNs2179 A.r) (v : Matrix σ ι ℚ) (x : ι → aux_sym_1917 auxDef_9505) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  aux_sym_3327 v (ρ.U ∘ fun i => ⟨A.pc (aux_decl_870 (x i) a), a * β₀ i⟩) ⊔ pow σ (AuxNs187 ρ)

omit [DecidableEq σ] in
theorem aux_le_lem_8060 {a : ℝ} (ha : 0 < a) (β : ℝ) : aux_sym_8131 ρ v x β₀ β (a * β) ≤ aux_decl_226 ρ v x β₀ a := by
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have e : a * β - a * (β - β₀ i) = a * β₀ i := by ring
  refine (aux_lem_25864 _ (aux_sym_10251 ρ _ _ _ _ ha.le)).trans ((aux_le_lem_2072 _ _ _).trans (sup_le_sup_right ?_ _))
  rw [e]
  exact le_of_matrix_lem_77 v (ρ.U ∘ fun i => ⟨A.pc (aux_decl_870 (x i) a), a * β₀ i⟩) i

omit [DecidableEq σ] in
theorem finset_le_of_ennreal_nnreal_lem_3 (h : AuxNs2687 r) (hx : ∀ i, AuxNs2717 I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (aux_decl_226 ρ v x β₀ a)
      ((B.sup fun β => aux_sym_8131 ρ v x β₀ β (a * β)) ⊔ pow σ (AuxNs187 ρ)) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i => (aux_decl_784 h A (hx i)).finset_le_of_ennreal_nnreal_lem (fun _ => by rw [aux_eq_lem_15105]) (fun _ => by rw [aux_eq_lem_15105])
    ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), ?_⟩
  rw [aux_decl_226]
  refine (aux_le_lem_7190 _ _ _ _).trans ?_
  rw [ρ.M.aux_sym_7315 le_sup_right, add_zero]
  refine (sum_le_of_matrix_lem_24 _ v _ _ fun i => ?_).trans
    ((sum_le_sum fun i _ => hB i).trans ((tsum_fintype δ).ge.trans hsum.le))
  refine (aux_le_lem_2072 _ _ _).trans (sup_le_sup_right (iff_of_matrix_lem_2.2 (Finset.sup_le fun b hb => ?_)) _)
  refine iff_of_matrix_lem_2.1 (le_trans ?_ (le_sup (f := fun β => aux_sym_8131 ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ i, mem_image_of_mem _ hb⟩)))
  refine le_sup_of_le_left (le_trans (le_of_eq ?_) (le_of_matrix_lem_77 v _ i))
  rw [add_sub_cancel_left, mul_add]
  rfl

theorem aux_sym_2154 (h : AuxNs2687 r) (hx : ∀ i, AuxNs2717 I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * auxDef_12157 ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr aux_sym_1917.aux_sym_256, 0⟩) (fun i => ⟨A.pc (aux_decl_870 (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * auxDef_12157 ρ v x β₀ β :=
  (aux_sym_5493 ρ v β₀ h hx).aux_eq_lem_14209 ha (aux_le_lem_8060 ρ v β₀ ha) (NNReal.coe_nonneg _)
    ((eq_of_matrix_lem_630 ρ _ _ v).trans ENNReal.ofReal_coe_nnreal.symm) fun _ => finset_le_of_ennreal_nnreal_lem_3 ρ v β₀ h hx ha

end aux_sym_4249.AuxNs65.AuxNs4112
