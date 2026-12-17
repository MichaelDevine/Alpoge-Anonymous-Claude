module

public import Proofs.Matrix.MatrixEnnrealNnrealEq
public import Proofs.Topology.FilterEnnrealNnrealLe

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2007
open AuxStruct26 AuxStruct26.Sub AuxNs2179
variable {C R : Type} {r r' : aux_sym_9784 C R} (ρ : AuxNs2179 r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_le_lem_3379 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a :=
  Finset.le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem aux_sym_7602 (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) :=
  Finset.inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem option_eq_lem_6 (x : Tag C) (a : ι → Tag C) :
    ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a :=
  eq_of_forall_ge_iff fun z => by simp [AuxNs2179.high, Option.forall]

theorem option_eq_lem_27 (x : Tag R) (b : κ → Tag R) :
    ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b :=
  eq_of_forall_le_iff fun z => by simp [AuxNs2179.low, Option.forall]

theorem aux_eq_lem_8634 (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [AuxNs2179.high]
theorem aux_eq_lem_12478 (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [AuxNs2179.low]

theorem aux_le_lem_1341 {u u₀ : C} (h : r.matrixOptionDef_3 u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have e := fun v => aux_eq_lem_669 ρ (fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨u₀, c⟩) b
  simp only [option_eq_lem_6, aux_eq_lem_8634] at e
  have hu0 := e u₀
  rw [sup_idem] at hu0
  have h1 := ρ.M.rel_add (A := ρ.U ⟨u, c⟩ ⊔ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right
    (sup_le_sup_right le_sup_right _)
  rw [ρ.M.aux_eq_lem_15046, ρ.M.aux_eq_lem_15046] at h1
  have h0 : ρ.M.rel (ρ.U ⟨u, c⟩ ⊔ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) (ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) ≤ 0 := by
    have hf : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ⊤ := by rw [hu0]; exact ENNReal.coe_ne_top
    rw [← ENNReal.add_le_add_iff_right hf, zero_add, ← h1, e, hu0]
    exact_mod_cast h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c
  exact le_sup_left.trans (le_sup_left.trans (ρ.M.strict (le_zero_iff.1 h0)))

theorem aux_le_lem_1539 {τ t₀ : R} (h : r.AuxNs1667 τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have e := fun v => aux_eq_lem_669 ρ a fun o : Option Unit => o.elim ⟨v, c⟩ fun _ => ⟨t₀, c⟩
  simp only [option_eq_lem_27, aux_eq_lem_12478] at e
  have ht := e t₀
  rw [inf_idem] at ht
  have h1 := aux_eq_lem_16401 (M := ρ.M.toAuxStruct318) (ρ.high a) (ρ.K ⟨t₀, c⟩) (ρ.K ⟨τ, c⟩)
  rw [inf_comm (ρ.K ⟨t₀, c⟩)] at h1
  have h0 : ρ.M.rel (ρ.high a ⊓ ρ.K ⟨t₀, c⟩) (ρ.K ⟨τ, c⟩) ≤ 0 := by
    have hf : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ⊤ := by rw [ht]; exact ENNReal.coe_ne_top
    rw [← ENNReal.add_le_add_iff_left hf, add_zero, ← h1, e, ht]
    exact_mod_cast h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c
  exact (inf_comm _ _).trans_le (ρ.M.strict (le_zero_iff.1 h0))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

private theorem aux_lem_28127 : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧
        ρ.M.rel (t.inf id) G ≤ ε :=
  ennreal_nnreal_le_lem_9 ρ.M _ (ρ.K k₀) (ρ.U ⟨γ 0, c - 0 * b⟩ ⊔ ρ.K k₀) ⟨0, le_rfl, rfl⟩
    (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)
    (by rw [ρ.M.aux_eq_lem_15046, aux_lem_32056]; exact ENNReal.coe_ne_top)

theorem aux_eq_lem_1104 :
    IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.aux_sym_23 k₀ γ c b) := by
  have h := (aux_lem_28127 ρ k₀ γ c b).imp fun _ h => h.1
  rw [AuxNs2179.aux_sym_23, dite_eq_left h]
  exact h.choose_spec

theorem aux_sym_10251 {y : ℝ} (hy : 0 ≤ y) : ρ.aux_sym_23 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (aux_eq_lem_1104 ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem aux_lem_20811 {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) :
    A ≤ ρ.aux_sym_23 k₀ γ c b :=
  (aux_eq_lem_1104 ρ k₀ γ c b).2 <| by rintro _ ⟨y, hy, rfl⟩; exact h y hy

theorem finset_le_of_ennreal_nnreal_lem_2 {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aux_sym_23 k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, ht⟩ := aux_lem_28127 ρ k₀ γ c b
  obtain ⟨t, aux_sym_1270, hle⟩ := ht ε hε
  rw [hG.unique (aux_eq_lem_1104 ρ k₀ γ c b)] at hle
  simp only [Set.subset_def, mem_coe, Set.mem_ofPred_eq] at aux_sym_1270
  choose! f aux_sym_706 hf using aux_sym_1270
  refine ⟨t.image f, by simpa using aux_sym_706,
    (ρ.M.aux_le_lem_5168 (Finset.le_inf fun A hA => ?_) _).trans hle⟩
  rw [id, hf A hA]
  exact Finset.inf_le (mem_image_of_mem f hA)

theorem aux_sym_3433 {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) :
    ρ.aux_sym_23 k₀ γ c b ≤ ρ.aux_sym_23 k₀ γ c' b' :=
  aux_lem_20811 ρ k₀ γ c' b' fun y hy => (aux_sym_10251 ρ k₀ γ c b hy).trans <|
    sup_le_sup_right (ρ.fld_2986 (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, by nlinarith⟩)) _

theorem exp_ennreal_lem_3 (h : r.AuxNs4561) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) =
      ENNReal.ofReal ((Real.exp δ - 1) * r.aux_sym_62 k₀ x) := by
  have hx : ρ.U x ≤ ρ.U (x.up δ) := ρ.fld_2986 ⟨rfl, le_add_of_nonneg_right hδ⟩
  have hn : (r.N (fun _ : Unit => k₀) (fun _ => x.up δ) 1 : ℝ) = Real.exp δ * r.aux_sym_62 k₀ x :=
    h.col _ (fun _ => x) 1 δ
  have e := ρ.M.rel_add (A := ρ.U (x.up δ) ⊔ ρ.K k₀) le_sup_right (sup_le_sup_right hx _)
  rw [ρ.M.aux_eq_lem_15046, ρ.M.aux_eq_lem_15046, aux_lem_32056, aux_lem_32056] at e
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top e.symm, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), hn, AuxNs1445.aux_sym_62]
  ring_nf

theorem aux_lt_lem_1037 (h : r.AuxNs4561) :
    IsGLB {A | ∃ b' < b, A = ρ.aux_sym_23 k₀ γ c b'} (ρ.aux_sym_23 k₀ γ c b) := by
  refine ⟨by rintro _ ⟨b', hb', rfl⟩; exact aux_sym_3433 ρ k₀ γ le_rfl hb'.le,
    fun G hG => aux_lem_20811 ρ k₀ γ c b fun y hy => ρ.M.strict (le_zero_iff.1 ?_)⟩
  have ht : Tendsto (fun η : ℝ =>
      ENNReal.ofReal ((Real.exp (y * η) - 1) * r.aux_sym_62 k₀ ⟨γ y, c - y * b⟩)) (𝓝[>] 0) (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using ((by fun_prop : Continuous fun η : ℝ =>
      (Real.exp (y * η) - 1) * r.aux_sym_62 k₀ ⟨γ y, c - y * b⟩)).tendsto 0
  refine ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun η (hη : 0 < η) => ?_)
  rw [← exp_ennreal_lem_3 ρ k₀ h _ (mul_nonneg hy hη.le)]
  have e : (⟨γ y, c - y * (b - η)⟩ : Tag C) = Tag.up (y * η) ⟨γ y, c - y * b⟩ :=
    Tag.ext rfl (by simp only [Tag.up]; ring)
  exact ρ.M.aux_le_lem_5168 (e ▸ (hG ⟨b - η, by linarith, rfl⟩).trans (aux_sym_10251 ρ k₀ γ c _ hy)) _

variable (ρ' : AuxNs2179 r')

theorem aux_lem_15518 (x : Tag C) :
    AuxNs504 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  simpa [aux_eq_lem_11911, eq_of_matrix_lem_62, aux_eq_lem_16223, aux_eq_lem_12478] using AuxNs504.basic (ρ := ρ) (ρ' := ρ')
    (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → Tag R)
    (Matrix.of fun (_ : Unit) (_ : Unit) => (1 : ℚ)) 0 (1 : Matrix Unit Unit ℚ)

theorem of_finset_lem_87 {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) :
    AuxNs504 ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton a => simpa using aux_lem_15518 ρ k₀ ρ' (x a)
  | cons a s _ _ ih => simpa using (aux_lem_15518 ρ k₀ ρ' (x a)).inf ih

private theorem tendsto_nhds_of_ennreal_lem_2 {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aux_sym_23 k₀ γ c b) ≤ ε n)
    (h_step_4428 : ∀ n, Y n ⊆ Z n) (aux_sym_5944 : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aux_sym_23 k₀ γ c b) +
      ρ.M.rel (ρ.aux_sym_23 k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le)
    fun n => ?_
  rw [ρ.M.aux_sym_7315 (Finset.le_inf fun y hy => aux_sym_10251 ρ k₀ γ c b (aux_sym_5944 n y hy)), add_zero]
  exact (ρ.M.aux_le_lem_5168 (Finset.inf_mono (h_step_4428 n)) _).trans (hY n)

theorem aux_lem_25097 : AuxNs504 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.aux_sym_23 k₀ γ c b) (ρ'.aux_sym_23 k₀ γ c b) := by
  have hn (n : ℕ) : 0 < ((n : ℝ≥0∞))⁻¹ := ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y h_step_33655 hY using fun n => finset_le_of_ennreal_nnreal_lem_2 ρ k₀ γ c b (hn n)
  choose Y' h_step_33296 hY' using fun n => finset_le_of_ennreal_nnreal_lem_2 ρ' k₀ γ c b (hn n)
  have aux_sym_5944 (n : ℕ) : ∀ y ∈ insert 0 (Y n ∪ Y' n), 0 ≤ y := by
    simp only [mem_insert, mem_union]
    rintro y (rfl | hy | hy); exacts [le_rfl, h_step_33655 n y hy, h_step_33296 n y hy]
  exact AuxNs504.lim (fun n => of_finset_lem_87 ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) _)
    (tendsto_nhds_of_ennreal_lem_2 ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY
      (fun _ => subset_union_left.trans (subset_insert _ _)) aux_sym_5944)
    (tendsto_nhds_of_ennreal_lem_2 ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero hY'
      (fun _ => subset_union_right.trans (subset_insert _ _)) aux_sym_5944)
end cut

end aux_sym_4249.AuxNs65.AuxNs2007
