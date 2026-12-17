module

public import Proofs.Matrix.MatrixEnnrealNnrealEq
public import Proofs.Topology.TendstoNhdsFilterLe7

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs2007
open AuxStruct26 AuxStruct26.Sub AuxNs2179
variable {C R : Type} {r r' : aux_sym_9784 C R} (ρ : AuxNs2179 r) {ι κ : Type} [Fintype ι] [Fintype κ]

theorem aux_le_lem_3379 (a : ι → Tag C) (i : ι) : ρ.U (a i) ≤ ρ.high a := le_sup (f := ρ.U ∘ a) (mem_univ i)
theorem aux_sym_7602 (b : κ → Tag R) (k : κ) : ρ.low b ≤ ρ.K (b k) := inf_le (f := ρ.K ∘ b) (mem_univ k)

theorem option_eq_lem_6 (x : Tag C) (a : ι → Tag C) : ρ.high (fun o : Option ι => o.elim x a) = ρ.U x ⊔ ρ.high a := by
  refine le_antisymm (Finset.sup_le ?_) (sup_le (aux_le_lem_3379 ρ (fun o : Option ι => o.elim x a) none)
    (Finset.sup_le fun i _ => aux_le_lem_3379 ρ (fun o : Option ι => o.elim x a) (some i)))
  rintro (_ | i) -
  exacts [le_sup_left, le_sup_of_le_right (aux_le_lem_3379 ρ a i)]

theorem option_eq_lem_27 (x : Tag R) (b : κ → Tag R) : ρ.low (fun o : Option κ => o.elim x b) = ρ.K x ⊓ ρ.low b := by
  refine le_antisymm (le_inf (aux_sym_7602 ρ (fun o : Option κ => o.elim x b) none)
    (Finset.le_inf fun k _ => aux_sym_7602 ρ (fun o : Option κ => o.elim x b) (some k))) (Finset.le_inf ?_)
  rintro (_ | k) -
  exacts [inf_le_left, inf_le_of_right_le (aux_sym_7602 ρ b k)]

theorem aux_eq_lem_8634 (x : Tag C) : ρ.high (fun _ : Unit => x) = ρ.U x := by simp [high]
theorem aux_eq_lem_12478 (x : Tag R) : ρ.low (fun _ : Unit => x) = ρ.K x := by simp [low]

theorem aux_le_lem_1341 {u u₀ : C} (h : r.matrixOptionDef_3 u u₀) (c : ℝ) (b : κ → Tag R) :
    ρ.U ⟨u, c⟩ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b := by
  have le := ENNReal.coe_le_coe.2 (h b (fun _ : Unit => ⟨u₀, c⟩) (fun _ _ => 1) c)
  rw [← aux_eq_lem_669 ρ, ← aux_eq_lem_669 ρ, option_eq_lem_6, option_eq_lem_6, aux_eq_lem_8634, sup_idem] at le
  have fin : ρ.M.rel (ρ.U ⟨u₀, c⟩) (ρ.low b) ≠ ∞ := by
    rw [← aux_eq_lem_8634, aux_eq_lem_669]; exact ENNReal.coe_ne_top
  rw [← ρ.M.aux_eq_lem_15046, sup_assoc, ρ.M.rel_add (le_sup_right : _ ≤ ρ.U ⟨u₀, c⟩ ⊔ ρ.low b) le_sup_right,
    ρ.M.aux_eq_lem_15046, ρ.M.aux_eq_lem_15046] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_right fin).1 (le.trans_eq (zero_add _).symm)))

theorem aux_le_lem_1539 {τ t₀ : R} (h : r.AuxNs1667 τ t₀) (c : ℝ) (a : ι → Tag C) :
    ρ.K ⟨t₀, c⟩ ⊓ ρ.high a ≤ ρ.K ⟨τ, c⟩ := by
  have le := ENNReal.coe_le_coe.2 (h (fun _ : Unit => ⟨t₀, c⟩) a (fun _ _ => 1) c)
  rw [← aux_eq_lem_669 ρ, ← aux_eq_lem_669 ρ, option_eq_lem_27, option_eq_lem_27, aux_eq_lem_12478, inf_idem] at le
  have fin : ρ.M.rel (ρ.high a) (ρ.K ⟨t₀, c⟩) ≠ ∞ := by
    rw [← aux_eq_lem_12478, aux_eq_lem_669]; exact ENNReal.coe_ne_top
  rw [inf_comm, aux_eq_lem_16401, inf_comm] at le
  exact ρ.M.strict (le_zero_iff.1 ((ENNReal.add_le_add_iff_left fin).1 (le.trans_eq (add_zero _).symm)))

section cut
variable (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem aux_ne_lem_75 (x : Tag C) : ρ.M.rel (ρ.U x ⊔ ρ.K k₀) (ρ.K k₀) ≠ ∞ := by
  rw [ρ.M.aux_eq_lem_15046, aux_lem_32056]; exact ENNReal.coe_ne_top

private theorem aux_lem_28127 : ∃ G, IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} G ∧
    ∀ ε > (0 : ℝ≥0∞), ∃ t : Finset (ρ.Sub Unit),
      (t : Set _) ⊆ {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} ∧ ρ.M.rel (t.inf id) G ≤ ε :=
  ennreal_nnreal_le_lem_9 ρ.M _ (ρ.K k₀) _ ⟨0, le_rfl, rfl⟩ (fun _ ⟨_, _, e⟩ => e ▸ le_sup_right) (aux_ne_lem_75 ρ k₀ _)

theorem aux_eq_lem_1104 : IsGLB {A | ∃ y ≥ (0 : ℝ), A = ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀} (ρ.aux_sym_23 k₀ γ c b) := by
  have h := (aux_lem_28127 ρ k₀ γ c b).imp fun _ => And.left
  rw [aux_sym_23, dite_eq_left h]
  exact h.choose_spec

theorem aux_sym_10251 {y : ℝ} (hy : 0 ≤ y) : ρ.aux_sym_23 k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (aux_eq_lem_1104 ρ k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem aux_lem_20811 {A : ρ.Sub Unit} (h : ∀ y ≥ (0 : ℝ), A ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) : A ≤ ρ.aux_sym_23 k₀ γ c b :=
  (aux_eq_lem_1104 ρ k₀ γ c b).2 fun _ ⟨y, hy, e⟩ => e ▸ h y hy

theorem finset_le_of_ennreal_nnreal_lem_2 {ε : ℝ≥0∞} (hε : 0 < ε) : ∃ Y : Finset ℝ, (∀ y ∈ Y, 0 ≤ y) ∧
    ρ.M.rel (Y.inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aux_sym_23 k₀ γ c b) ≤ ε := by
  obtain ⟨G, hG, aux_sym_3679⟩ := aux_lem_28127 ρ k₀ γ c b
  obtain ⟨t, ht, le⟩ := aux_sym_3679 ε hε
  choose! y hy e using ht
  refine ⟨t.image y, fun _ h => ?_, ?_⟩
  · obtain ⟨A, hA, rfl⟩ := mem_image.1 h
    exact hy hA
  · rw [(aux_eq_lem_1104 ρ k₀ γ c b).unique hG]
    exact (ρ.M.aux_le_lem_5168 (Finset.le_inf fun A hA => (inf_le (mem_image_of_mem y hA)).trans (e hA).ge) G).trans le

theorem aux_sym_3433 {c c' b b' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.aux_sym_23 k₀ γ c b ≤ ρ.aux_sym_23 k₀ γ c' b' :=
  aux_lem_20811 ρ k₀ γ c' b' fun y hy => (aux_sym_10251 ρ k₀ γ c b hy).trans <| sup_le_sup_right
    (ρ.fld_2986 (show (⟨γ y, c - y * b⟩ : Tag C) ≤ ⟨γ y, c' - y * b'⟩ from
      ⟨rfl, sub_le_sub hc (mul_le_mul_of_nonneg_left hb hy)⟩)) _

theorem exp_ennreal_lem_3 (h : r.AuxNs4561) (x : Tag C) {δ : ℝ} (hδ : 0 ≤ δ) :
    ρ.M.rel (ρ.U (x.up δ) ⊔ ρ.K k₀) (ρ.U x ⊔ ρ.K k₀) = ENNReal.ofReal ((Real.exp δ - 1) * r.aux_sym_62 k₀ x) := by
  have le : ρ.U x ≤ ρ.U (x.up δ) := ρ.fld_2986 ⟨rfl, le_add_of_nonneg_right hδ⟩
  have add := ρ.M.rel_add (le_sup_right : ρ.K k₀ ≤ ρ.U x ⊔ ρ.K k₀) (sup_le_sup_right le _)
  rw [ρ.M.aux_eq_lem_15046, ρ.M.aux_eq_lem_15046, aux_lem_32056, aux_lem_32056] at add
  have shift : (r.N (fun _ : Unit => k₀) (fun _ : Unit => x.up δ) 1 : ℝ) = Real.exp δ * r.aux_sym_62 k₀ x :=
    h.col (fun _ : Unit => k₀) (fun _ : Unit => x) 1 δ
  rw [ENNReal.eq_sub_of_add_eq ENNReal.coe_ne_top add.symm, sub_mul, one_mul, ← shift, AuxNs1445.aux_sym_62,
    ENNReal.ofReal_sub _ (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

theorem aux_lt_lem_1037 (h : r.AuxNs4561) : IsGLB {A | ∃ b' < b, A = ρ.aux_sym_23 k₀ γ c b'} (ρ.aux_sym_23 k₀ γ c b) := by
  refine ⟨fun _ ⟨b', hb, e⟩ => e ▸ aux_sym_3433 ρ k₀ γ le_rfl hb.le, fun G hG => aux_lem_20811 ρ k₀ γ c b fun y hy => ?_⟩
  let x : Tag C := ⟨γ y, c - y * b⟩
  have lim : Tendsto (fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.aux_sym_62 k₀ x)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun η : ℝ => ENNReal.ofReal ((Real.exp (y * η) - 1) * r.aux_sym_62 k₀ x) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine ρ.M.strict (le_zero_iff.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall fun η hη => ?_)))
  have hη : 0 < η := hη
  rw [← exp_ennreal_lem_3 ρ k₀ h x (mul_nonneg hy hη.le)]
  refine ρ.M.aux_le_lem_5168 ((hG ⟨b - η, sub_lt_self b hη, rfl⟩).trans ((aux_sym_10251 ρ k₀ γ c _ hy).trans_eq ?_)) _
  rw [show x.up (y * η) = ⟨γ y, c - y * (b - η)⟩ from Tag.ext rfl (by simp only [Tag.up, x]; ring)]

variable (ρ' : AuxNs2179 r')

theorem aux_lem_15518 (x : Tag C) :
    AuxNs504 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.U x ⊔ ρ.K k₀) (ρ'.U x ⊔ ρ'.K k₀) := by
  have h := AuxNs504.basic (ρ := ρ) (ρ' := ρ') (b₀ := fun _ : Unit => k₀) (fun _ : Unit => x) (Empty.elim : Empty → _)
    (Matrix.of fun (_ : Unit) _ => 1) 0 (1 : Matrix Unit Unit ℚ)
  simpa [aux_eq_lem_11911, eq_of_matrix_lem_62, aux_eq_lem_16223, aux_eq_lem_12478] using h

theorem of_finset_lem_87 {Y : Finset ℝ} (hY : Y.Nonempty) (x : ℝ → Tag C) : AuxNs504 ρ ρ' (fun _ : Unit => k₀) Unit
    (Y.inf fun y => ρ.U (x y) ⊔ ρ.K k₀) (Y.inf fun y => ρ'.U (x y) ⊔ ρ'.K k₀) := by
  induction hY using Finset.Nonempty.cons_induction with
  | singleton y => simpa only [inf_singleton] using aux_lem_15518 ρ k₀ ρ' (x y)
  | cons y Y hy _ ih => simpa only [inf_cons] using (aux_lem_15518 ρ k₀ ρ' (x y)).inf ih

private theorem tendsto_nhds_of_ennreal_lem_2 {ε : ℕ → ℝ≥0∞} (hε : Tendsto ε atTop (𝓝 0)) {Y Z : ℕ → Finset ℝ}
    (hY : ∀ n, ρ.M.rel ((Y n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aux_sym_23 k₀ γ c b) ≤ ε n)
    (h_step_4428 : ∀ n, Y n ⊆ Z n) (aux_sym_5944 : ∀ n, ∀ y ∈ Z n, 0 ≤ y) :
    Tendsto (fun n => ρ.M.rel ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀) (ρ.aux_sym_23 k₀ γ c b) +
      ρ.M.rel (ρ.aux_sym_23 k₀ γ c b) ((Z n).inf fun y => ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀)) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hε (fun _ => zero_le) fun n => ?_
  rw [ρ.M.aux_sym_7315 (Finset.le_inf fun y hy => aux_sym_10251 ρ k₀ γ c b (aux_sym_5944 n y hy)), add_zero]
  exact (ρ.M.aux_le_lem_5168 (inf_mono (h_step_4428 n)) _).trans (hY n)

theorem aux_lem_25097 : AuxNs504 ρ ρ' (fun _ : Unit => k₀) Unit (ρ.aux_sym_23 k₀ γ c b) (ρ'.aux_sym_23 k₀ γ c b) := by
  have pos : ∀ n : ℕ, (0 : ℝ≥0∞) < (n : ℝ≥0∞)⁻¹ := fun n => ENNReal.inv_pos.2 (ENNReal.natCast_ne_top n)
  choose Y hY aux_sym_3679 using fun n => finset_le_of_ennreal_nnreal_lem_2 ρ k₀ γ c b (pos n)
  choose Y' hY' aux_sym_827 using fun n => finset_le_of_ennreal_nnreal_lem_2 ρ' k₀ γ c b (pos n)
  have aux_sym_5944 : ∀ n, ∀ y ∈ insert 0 (Y n ∪ Y' n), (0 : ℝ) ≤ y := fun n y hy => by
    rcases mem_insert.1 hy with rfl | hy
    exacts [le_rfl, (mem_union.1 hy).elim (hY n y) (hY' n y)]
  exact .lim (fun n => of_finset_lem_87 ρ k₀ ρ' (insert_nonempty 0 (Y n ∪ Y' n)) fun y => ⟨γ y, c - y * b⟩)
    (tendsto_nhds_of_ennreal_lem_2 ρ k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero aux_sym_3679
      (fun _ => subset_union_left.trans (subset_insert _ _)) aux_sym_5944)
    (tendsto_nhds_of_ennreal_lem_2 ρ' k₀ γ c b ENNReal.tendsto_inv_nat_nhds_zero aux_sym_827
      (fun _ => subset_union_right.trans (subset_insert _ _)) aux_sym_5944)
end cut

end aux_sym_4249.AuxNs65.AuxNs2007
