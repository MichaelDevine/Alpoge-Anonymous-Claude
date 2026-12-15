module

public import Proofs.CombinatoricsGraph.PlacedTensorLiouvilleCombinatoricsGraphIff

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphSwapNs
open CombinatoricsGraphNs422
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

def combinatoricsGraphDef_134 (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem combinatorics_graph_eq_lem_3170 {n : α} (hn : n ∈ J) : combinatoricsGraphDef_134 J f n = f n := ite_eq_left hn

theorem disjoint_mem_lem_6 {n : α} (hn : n ∉ J ∪ J.image f) : combinatoricsGraphDef_134 J f n = n := by
  rw [Finset.notMem_union] at hn
  rw [combinatoricsGraphDef_134, ite_eq_right hn.1, ite_eq_right hn.2]

theorem combinatorics_graph_eq_of_disjoint_lem_50 (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    combinatoricsGraphDef_134 J f (f n) = n := by
  have mem := Finset.mem_image_of_mem f hn
  rw [combinatoricsGraphDef_134, ite_eq_right (Finset.disjoint_left.1 hd mem), ite_eq_left mem]
  exact hf.leftInvOn_invFunOn hn

theorem combinatorics_graph_prop_of_disjoint_lem_8 (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (combinatoricsGraphDef_134 J f) := by
  intro n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [combinatorics_graph_eq_lem_3170 hn, combinatorics_graph_eq_of_disjoint_lem_50 hf hd hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [combinatorics_graph_eq_of_disjoint_lem_50 hf hd hm, combinatorics_graph_eq_lem_3170 hm]
  · rw [disjoint_mem_lem_6 hn, disjoint_mem_lem_6 hn]

theorem combinatorics_graph_mem_of_disjoint_lem {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  refine ⟨(combinatorics_graph_prop_of_disjoint_lem_8 hf hd).toPerm, fun n => ?_, Equiv.ext (combinatorics_graph_prop_of_disjoint_lem_8 hf hd),
    fun n hn => combinatorics_graph_eq_lem_3170 hn, fun n hn => disjoint_mem_lem_6 hn⟩
  change label (combinatoricsGraphDef_134 J f n) = label n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [combinatorics_graph_eq_lem_3170 hn, hl n hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [combinatorics_graph_eq_of_disjoint_lem_50 hf hd hm, hl m hm]
  · rw [disjoint_mem_lem_6 hn]

end Swap

section ConvexMeasureNs1594
variable {N : Type} [ConvexMeasureTypeclass N] [DecidableEq N] {σ : Equiv.Perm N}

theorem combinatorics_graph_eq_lem_916 (hσ : ∀ n, ConvexMeasureTypeclass.size (σ n) = ConvexMeasureTypeclass.size n) (n : N) :
    ConvexMeasureTypeclass.size (σ.symm n) = ConvexMeasureTypeclass.size n := by
  rw [← hσ, σ.apply_symm_apply]

theorem combinatorics_graph_eq_lem_1748 (ω : ConvexMeasureStruct2 N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by rw [h]

def combinatoricsGraphDef_408 (σ : Equiv.Perm N) (hσ : ∀ n, ConvexMeasureTypeclass.size (σ n) = ConvexMeasureTypeclass.size n) : Equiv.Perm (ConvexMeasureStruct2 N) where
  toFun ω n := (ω (σ.symm n)).cast (combinatorics_graph_eq_lem_916 hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (combinatorics_graph_eq_lem_1748 ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (combinatorics_graph_eq_lem_1748 ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, ConvexMeasureTypeclass.size (σ n) = ConvexMeasureTypeclass.size n)

theorem combinatorics_graph_iff_lem_400 (ω : ConvexMeasureStruct2 N) (n : N) : (combinatoricsGraphDef_408 σ hσ ω (σ n) : ℕ) = ω n :=
  combinatorics_graph_eq_lem_1748 ω (σ.symm_apply_apply n)

theorem combinatorics_graph_iff_lem_518 {a b : ConvexMeasureStruct2 N} {n : N} :
    (combinatoricsGraphDef_408 σ hσ).symm a n = (combinatoricsGraphDef_408 σ hσ).symm b n ↔ a (σ n) = b (σ n) :=
  (Fin.cast_injective (hσ n)).eq_iff

theorem combinatorics_graph_mem_lem_152 {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (combinatoricsGraphDef_408 σ hσ) S := by
  refine ⟨fun ω => combinatorics_graph_iff_lem_384.2 fun n hn => Fin.ext ?_, fun ω ω' e => combinatorics_graph_iff_lem_488.2 fun n hn => ?_⟩
  · exact combinatorics_graph_eq_lem_1748 ω (σ.symm_apply_eq.2 (hS n hn).symm)
  · have mem : σ.symm n ∈ S := by
      by_contra out
      have := hS _ out
      rw [σ.apply_symm_apply] at this
      exact out (this ▸ hn)
    exact congrArg (Fin.cast (combinatorics_graph_eq_lem_916 hσ n)) (combinatorics_graph_iff_lem_488.1 e _ mem)

theorem combinatorics_graph_eq_lem_5960 (I : Finset N) : (coreArithmeticDef_826 I).move (combinatoricsGraphDef_408 σ hσ) = coreArithmeticDef_826 (I.image σ) := by
  ext a b
  simp only [combinatorics_graph_iff_lem_436, combinatorics_graph_iff_lem_488, combinatorics_graph_iff_lem_518, Finset.forall_mem_image]

theorem combinatorics_graph_eq_lem_2784 (I : Finset N) : (IsTensorLiouvilleLtPred I).move (combinatoricsGraphDef_408 σ hσ) = IsTensorLiouvilleLtPred (I.image σ) := by
  ext a b
  simp only [combinatorics_graph_iff_lem_436, combinatorics_graph_iff_lem_384, combinatorics_graph_iff_lem_518]
  rw [σ.surjective.forall (p := fun n => n ∉ I.image σ → a n = b n)]
  simp only [σ.injective.mem_finset_image]

end ConvexMeasureNs1594

instance : Nonempty CombinatoricsGraphNs16 := ⟨(0, 0)⟩

theorem disjoint_eq_lem_2 (J A : Finset CombinatoricsGraphNs16) : ∃ σ : Equiv.Perm CombinatoricsGraphNs16, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  let B := (A ∪ J).sup (fun n => n.2) + 1
  let f : CombinatoricsGraphNs16 → CombinatoricsGraphNs16 := fun n => (n.1, n.2 + B)
  have core_arithmetic_eq_lem_5888 : Disjoint (J.image f) (A ∪ J) := by
    refine Finset.disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    have : m.2 + B ≤ (A ∪ J).sup fun n => n.2 := Finset.le_sup (f := fun n : CombinatoricsGraphNs16 => n.2) hn'
    omega
  have inj : Set.InjOn f J := fun m _ n _ e =>
    Prod.ext (congrArg Prod.fst e :) (Nat.add_right_cancel (congrArg Prod.snd e :))
  obtain ⟨σ, keep, core_arithmetic_eq_lem_6448, convexMeasureDef_602, fix⟩ := combinatorics_graph_mem_of_disjoint_lem (fun n : CombinatoricsGraphNs16 => n.1) inj
    (core_arithmetic_eq_lem_5888.mono_right Finset.subset_union_right) fun _ _ => rfl
  have image : J.image σ = J.image f := Finset.image_congr convexMeasureDef_602
  exact ⟨σ, keep, core_arithmetic_eq_lem_6448, image ▸ core_arithmetic_eq_lem_5888, image ▸ fix⟩

theorem combinatorics_graph_exists_lem_80 (I : Finset CombinatoricsGraphNs16) (f : CombinatoricsGraphNs16 → CombinatoricsGraphNs16) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm CombinatoricsGraphNs16) (S : Finset CombinatoricsGraphNs16), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, keep, core_arithmetic_eq_lem_6448, core_arithmetic_eq_lem_5888, fix⟩ := disjoint_eq_lem_2 I (I.image f)
  have back (n) : σ (σ n) = n := congrArg (fun e : Equiv.Perm CombinatoricsGraphNs16 => e n) core_arithmetic_eq_lem_6448
  have image : (I.image σ).image (f ∘ σ) = I.image f := by
    rw [Finset.image_image]
    exact Finset.image_congr fun n _ => congrArg f (back n)
  have inj : Set.InjOn (f ∘ σ) (I.image σ : Finset CombinatoricsGraphNs16) := by
    intro m hm n hn e
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
    simp only [Function.comp_apply, back] at e
    rw [hf hm' hn' e]
  obtain ⟨τ, h_step_hyp_62730, -, convexMeasureDef_602, fix'⟩ := combinatorics_graph_mem_of_disjoint_lem (fun n : CombinatoricsGraphNs16 => n.1) inj
    (image ▸ (core_arithmetic_eq_lem_5888.mono_right Finset.subset_union_left).symm) fun n hn => by
      obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
      rw [Function.comp_apply, back, hl n hn', keep]
  refine ⟨τ * σ, (I ∪ I.image σ) ∪ (I.image σ ∪ (I.image σ).image (f ∘ σ)), fun n => ?_, fun n hn => ?_,
    fun n hn => ?_⟩
  · exact (h_step_hyp_62730 _).trans (keep n)
  · rw [Equiv.Perm.mul_apply, convexMeasureDef_602 _ (Finset.mem_image_of_mem σ hn), Function.comp_apply, back]
  · rw [Finset.notMem_union] at hn
    rw [Equiv.Perm.mul_apply, fix n hn.1, fix' n hn.2]

end PlacedTensorLiouville.CombinatoricsGraphSwapNs
