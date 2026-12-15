module
public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIffPart2

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphSwapNs
open CombinatoricsGraphNs422
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

def combinatoricsGraphDef_134 (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem combinatorics_graph_eq_lem_3170 {n : α} (hn : n ∈ J) : combinatoricsGraphDef_134 J f n = f n := by
  simp only [combinatoricsGraphDef_134, hn, ↓reduceIte]

theorem disjoint_mem_lem_6 {n : α} (hn : n ∉ J ∪ J.image f) : combinatoricsGraphDef_134 J f n = n := by
  simp_all [combinatoricsGraphDef_134]

theorem combinatorics_graph_eq_of_disjoint_lem_50 (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    combinatoricsGraphDef_134 J f (f n) = n := by
  have core_arithmetic_eq_of_has_deriv_lem := Finset.mem_image_of_mem f hn
  simp only [combinatoricsGraphDef_134, Finset.disjoint_left.1 hd core_arithmetic_eq_of_has_deriv_lem, core_arithmetic_eq_of_has_deriv_lem, ↓reduceIte]
  exact hf.leftInvOn_invFunOn hn

theorem combinatorics_graph_prop_of_disjoint_lem_8 (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (combinatoricsGraphDef_134 J f) := by
  intro n
  by_cases h₁ : n ∈ J
  · rw [combinatorics_graph_eq_lem_3170 h₁, combinatorics_graph_eq_of_disjoint_lem_50 hf hd h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [combinatorics_graph_eq_of_disjoint_lem_50 hf hd hm, combinatorics_graph_eq_lem_3170 hm]
  simp [disjoint_mem_lem_6, h₁, h₂]

theorem combinatorics_graph_mem_of_disjoint_lem {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  have hi := combinatorics_graph_prop_of_disjoint_lem_8 hf hd
  refine ⟨hi.toPerm _, fun n => ?_, Equiv.ext fun n => hi n, fun n hn => combinatorics_graph_eq_lem_3170 hn,
    fun n hn => disjoint_mem_lem_6 hn⟩
  show label (combinatoricsGraphDef_134 J f n) = label n
  by_cases h₁ : n ∈ J
  · rw [combinatorics_graph_eq_lem_3170 h₁, hl n h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [combinatorics_graph_eq_of_disjoint_lem_50 hf hd hm, hl m hm]
  simp [disjoint_mem_lem_6, h₁, h₂]

end Swap

section ConvexMeasureNs1594
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {σ : Equiv.Perm N}

theorem combinatorics_graph_eq_lem_916 (hσ : ∀ n, ConvexMeasureTypeclass.size (σ n) = ConvexMeasureTypeclass.size n) (n : N) :
    ConvexMeasureTypeclass.size (σ.symm n) = ConvexMeasureTypeclass.size n :=
  (hσ (σ.symm n)).symm.trans (congrArg ConvexMeasureTypeclass.size (σ.apply_symm_apply n))

theorem combinatorics_graph_eq_lem_1748 (ω : ConvexMeasureStruct2 N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by subst h; rfl

def combinatoricsGraphDef_408 (σ : Equiv.Perm N) (hσ : ∀ n, ConvexMeasureTypeclass.size (σ n) = ConvexMeasureTypeclass.size n) : Equiv.Perm (ConvexMeasureStruct2 N) where
  toFun ω n := (ω (σ.symm n)).cast (combinatorics_graph_eq_lem_916 hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (combinatorics_graph_eq_lem_1748 ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (combinatorics_graph_eq_lem_1748 ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, ConvexMeasureTypeclass.size (σ n) = ConvexMeasureTypeclass.size n)

theorem combinatorics_graph_iff_lem_400 (ω : ConvexMeasureStruct2 N) (n : N) : (combinatoricsGraphDef_408 σ hσ ω (σ n) : ℕ) = ω n :=
  combinatorics_graph_eq_lem_1748 ω (σ.symm_apply_apply n)

theorem combinatorics_graph_iff_lem_518 {a b : ConvexMeasureStruct2 N} {n : N} :
    (combinatoricsGraphDef_408 σ hσ).symm a n = (combinatoricsGraphDef_408 σ hσ).symm b n ↔ a (σ n) = b (σ n) := by
  simp only [Fin.ext_iff]; rfl

theorem combinatorics_graph_mem_lem_152 {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (combinatoricsGraphDef_408 σ hσ) S := by
  refine ⟨fun ω => combinatorics_graph_iff_lem_384.2 fun n hn => Fin.ext (show (ω (σ.symm n) : ℕ) = ω n from
    combinatorics_graph_eq_lem_1748 ω (σ.symm_apply_eq.2 (hS n hn).symm)), fun ω ω' e => combinatorics_graph_iff_lem_488.2 fun n hn => ?_⟩
  have hm : σ.symm n ∈ S := by_contra fun h => h ((by simpa using hS _ h : n = σ.symm n) ▸ hn)
  exact Fin.ext (show (ω (σ.symm n) : ℕ) = ω' (σ.symm n) by rw [combinatorics_graph_iff_lem_488.1 e _ hm])

theorem combinatorics_graph_eq_lem_5960 (I : Finset N) : (coreArithmeticDef_826 I).move (combinatoricsGraphDef_408 σ hσ) = coreArithmeticDef_826 (I.image σ) := by
  ext a b
  rw [combinatorics_graph_iff_lem_436, combinatorics_graph_iff_lem_488, combinatorics_graph_iff_lem_488, Finset.forall_mem_image]
  simp only [combinatorics_graph_iff_lem_518 hσ]

theorem combinatorics_graph_eq_lem_2784 (I : Finset N) : (IsTensorLiouvilleLtPred I).move (combinatoricsGraphDef_408 σ hσ) = IsTensorLiouvilleLtPred (I.image σ) := by
  ext a b
  rw [combinatorics_graph_iff_lem_436, combinatorics_graph_iff_lem_384, combinatorics_graph_iff_lem_384]
  simp only [combinatorics_graph_iff_lem_518 hσ, ← σ.forall_congr_right (q := fun m => m ∉ I.image σ → a m = b m),
    σ.injective.mem_finset_image]

end ConvexMeasureNs1594

instance : Nonempty CombinatoricsGraphNs16 := inferInstanceAs (Nonempty (ℕ × ℕ))

theorem disjoint_eq_lem_2 (J A : Finset CombinatoricsGraphNs16) : ∃ σ : Equiv.Perm CombinatoricsGraphNs16, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, ∀ y ∈ A ∪ J, (y : ℕ × ℕ).2 ≤ S :=
    ⟨_, fun y hy => Finset.le_sup (f := fun n : CombinatoricsGraphNs16 => (n : ℕ × ℕ).2) hy⟩
  let f : CombinatoricsGraphNs16 → CombinatoricsGraphNs16 := fun n => ((n : ℕ × ℕ).1, (n : ℕ × ℕ).2 + S + 1)
  have hd : Disjoint (J.image f) (A ∪ J) := Finset.disjoint_left.2 fun z hz h_step_hyp_35344 => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    simpa [f] using hS _ h_step_hyp_35344
  obtain ⟨σ, hl, h_step_hyp_29738, matrix_eq_zero_lem_168, hout⟩ := combinatorics_graph_mem_of_disjoint_lem (fun n : CombinatoricsGraphNs16 => (n : ℕ × ℕ).1)
    fun x _ y _ h => by
      have := Prod.ext_iff.1 h
      exact Prod.ext this.1 (by simp only [f] at this; omega)
    (hd.mono_right Finset.subset_union_right) fun _ _ => rfl
  have h_step_hyp_6472 : J.image σ = J.image f := Finset.image_congr fun n hn => matrix_eq_zero_lem_168 n hn
  exact ⟨σ, hl, h_step_hyp_29738, h_step_hyp_6472 ▸ hd, h_step_hyp_6472 ▸ hout⟩

theorem combinatorics_graph_exists_lem_80 (I : Finset CombinatoricsGraphNs16) (f : CombinatoricsGraphNs16 → CombinatoricsGraphNs16) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm CombinatoricsGraphNs16) (S : Finset CombinatoricsGraphNs16), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨τ, h_step_hyp_40974, h_mem_hyp_2746, h_step_hyp_3828, h_ne_hyp_172⟩ := disjoint_eq_lem_2 I (I ∪ I.image f)
  have hτ : ∀ n, τ (τ n) = n := DFunLike.congr_fun h_mem_hyp_2746
  have hg : Set.InjOn (fun n => f (τ n)) (I.image τ) := by
    simp only [Finset.coe_image, Set.InjOn, Set.forall_mem_image, hτ]
    exact fun a ha b hb h => congrArg τ (hf ha hb h)
  have core_arithmetic_eq_of_has_deriv_lem : (I.image τ).image (fun n => f (τ n)) = I.image f := by
    simp [Finset.image_image, Function.comp_def, hτ]
  have hgd := core_arithmetic_eq_of_has_deriv_lem ▸ (h_step_hyp_3828.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)).symm
  have hgl : ∀ n ∈ I.image τ, (f (τ n)).1 = n.1 := by
    simpa [Finset.forall_mem_image, hτ, h_step_hyp_40974] using hl
  obtain ⟨ρ, h_le_hyp_9478, -, h_le_hyp_4602, h_step_hyp_23720⟩ := combinatorics_graph_mem_of_disjoint_lem (fun n : CombinatoricsGraphNs16 => (n : ℕ × ℕ).1) hg hgd hgl
  refine ⟨ρ * τ, I ∪ I.image τ ∪ I.image f, fun n => (h_le_hyp_9478 (τ n)).trans (h_step_hyp_40974 n), fun n hn => ?_,
    fun n hn => ?_⟩
  · simp [h_le_hyp_4602 _ (Finset.mem_image_of_mem τ hn), hτ]
  simp only [Finset.mem_union, not_or] at hn
  rw [Equiv.Perm.mul_apply, h_ne_hyp_172 n (by simp [hn]), h_step_hyp_23720 n (by simp [core_arithmetic_eq_of_has_deriv_lem, hn])]

end PlacedTensorLiouville.CombinatoricsGraphSwapNs
