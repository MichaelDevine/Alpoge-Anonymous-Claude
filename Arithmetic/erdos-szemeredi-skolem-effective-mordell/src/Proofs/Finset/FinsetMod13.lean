module

public import Proofs.Finset.FinsetIff

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs1985
open AuxNs2836
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

def finsetDef_58 (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem aux_eq_lem_8578 {n : α} (hn : n ∈ J) : finsetDef_58 J f n = f n := ite_eq_left hn

theorem aux_eq_lem_12367 {n : α} (hn : n ∉ J ∪ J.image f) : finsetDef_58 J f n = n := by
  rw [Finset.notMem_union] at hn
  rw [finsetDef_58, ite_eq_right hn.1, ite_eq_right hn.2]

theorem aux_eq_lem_16656 (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    finsetDef_58 J f (f n) = n := by
  have mem := Finset.mem_image_of_mem f hn
  rw [finsetDef_58, ite_eq_right (Finset.disjoint_left.1 hd mem), ite_eq_left mem]
  exact hf.leftInvOn_invFunOn hn

theorem aux_lem_9044 (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (finsetDef_58 J f) := by
  intro n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [aux_eq_lem_8578 hn, aux_eq_lem_16656 hf hd hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [aux_eq_lem_16656 hf hd hm, aux_eq_lem_8578 hm]
  · rw [aux_eq_lem_12367 hn, aux_eq_lem_12367 hn]

theorem aux_eq_lem_704 {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  refine ⟨(aux_lem_9044 hf hd).toPerm, fun n => ?_, Equiv.ext (aux_lem_9044 hf hd),
    fun n hn => aux_eq_lem_8578 hn, fun n hn => aux_eq_lem_12367 hn⟩
  change label (finsetDef_58 J f n) = label n
  by_cases hn : n ∈ J ∪ J.image f
  · rcases Finset.mem_union.1 hn with hn | hn
    · rw [aux_eq_lem_8578 hn, hl n hn]
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
      rw [aux_eq_lem_16656 hf hd hm, hl m hm]
  · rw [aux_eq_lem_12367 hn]

end Swap

section AuxStruct247
variable {N : Type} [AuxClass N] [DecidableEq N] {σ : Equiv.Perm N}

theorem aux_eq_lem_2874 (hσ : ∀ n, AuxClass.size (σ n) = AuxClass.size n) (n : N) :
    AuxClass.size (σ.symm n) = AuxClass.size n := by
  rw [← hσ, σ.apply_symm_apply]

theorem aux_eq_lem_4963 (ω : auxDef_77 N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by rw [h]

def auxDef_7825 (σ : Equiv.Perm N) (hσ : ∀ n, AuxClass.size (σ n) = AuxClass.size n) : Equiv.Perm (auxDef_77 N) where
  toFun ω n := (ω (σ.symm n)).cast (aux_eq_lem_2874 hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (aux_eq_lem_4963 ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (aux_eq_lem_4963 ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, AuxClass.size (σ n) = AuxClass.size n)

theorem aux_eq_lem_13134 (ω : auxDef_77 N) (n : N) : (auxDef_7825 σ hσ ω (σ n) : ℕ) = ω n :=
  aux_eq_lem_4963 ω (σ.symm_apply_apply n)

theorem aux_iff_lem_2081 {a b : auxDef_77 N} {n : N} :
    (auxDef_7825 σ hσ).symm a n = (auxDef_7825 σ hσ).symm b n ↔ a (σ n) = b (σ n) :=
  (Fin.cast_injective (hσ n)).eq_iff

theorem of_finset_lem_139 {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (auxDef_7825 σ hσ) S := by
  refine ⟨fun ω => aux_sym_8342.2 fun n hn => Fin.ext ?_, fun ω ω' e => aux_iff_lem_2007.2 fun n hn => ?_⟩
  · exact aux_eq_lem_4963 ω (σ.symm_apply_eq.2 (hS n hn).symm)
  · have mem : σ.symm n ∈ S := by
      by_contra out
      have := hS _ out
      rw [σ.apply_symm_apply] at this
      exact out (this ▸ hn)
    exact congrArg (Fin.cast (aux_eq_lem_2874 hσ n)) (aux_iff_lem_2007.1 e _ mem)

theorem eq_of_finset_lem_416 (I : Finset N) : (aux_sym_3124 I).move (auxDef_7825 σ hσ) = aux_sym_3124 (I.image σ) := by
  ext a b
  simp only [aux_iff_lem_1832, aux_iff_lem_2007, aux_iff_lem_2081, Finset.forall_mem_image]

theorem eq_of_finset_lem_197 (I : Finset N) : (aux_sym_90 I).move (auxDef_7825 σ hσ) = aux_sym_90 (I.image σ) := by
  ext a b
  simp only [aux_iff_lem_1832, aux_sym_8342, aux_iff_lem_2081]
  rw [σ.surjective.forall (p := fun n => n ∉ I.image σ → a n = b n)]
  simp only [σ.injective.mem_finset_image]

end AuxStruct247

instance : Nonempty aux_sym_247 := ⟨(0, 0)⟩

theorem aux_eq_lem_272 (J A : Finset aux_sym_247) : ∃ σ : Equiv.Perm aux_sym_247, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  let B := (A ∪ J).sup (fun n => n.2) + 1
  let f : aux_sym_247 → aux_sym_247 := fun n => (n.1, n.2 + B)
  have aux_sym_2695 : Disjoint (J.image f) (A ∪ J) := by
    refine Finset.disjoint_left.2 fun n hn hn' => ?_
    obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
    have : m.2 + B ≤ (A ∪ J).sup fun n => n.2 := Finset.le_sup (f := fun n : aux_sym_247 => n.2) hn'
    omega
  have inj : Set.InjOn f J := fun m _ n _ e =>
    Prod.ext (congrArg Prod.fst e :) (Nat.add_right_cancel (congrArg Prod.snd e :))
  obtain ⟨σ, keep, aux_sym_2919, aux_sym_7309, fix⟩ := aux_eq_lem_704 (fun n : aux_sym_247 => n.1) inj
    (aux_sym_2695.mono_right Finset.subset_union_right) fun _ _ => rfl
  have image : J.image σ = J.image f := Finset.image_congr aux_sym_7309
  exact ⟨σ, keep, aux_sym_2919, image ▸ aux_sym_2695, image ▸ fix⟩

theorem finset_eq_lem_33 (I : Finset aux_sym_247) (f : aux_sym_247 → aux_sym_247) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm aux_sym_247) (S : Finset aux_sym_247), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨σ, keep, aux_sym_2919, aux_sym_2695, fix⟩ := aux_eq_lem_272 I (I.image f)
  have back (n) : σ (σ n) = n := congrArg (fun e : Equiv.Perm aux_sym_247 => e n) aux_sym_2919
  have image : (I.image σ).image (f ∘ σ) = I.image f := by
    rw [Finset.image_image]
    exact Finset.image_congr fun n _ => congrArg f (back n)
  have inj : Set.InjOn (f ∘ σ) (I.image σ : Finset aux_sym_247) := by
    intro m hm n hn e
    obtain ⟨m, hm', rfl⟩ := Finset.mem_image.1 hm
    obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
    simp only [Function.comp_apply, back] at e
    rw [hf hm' hn' e]
  obtain ⟨τ, h_step_55530, -, aux_sym_7309, fix'⟩ := aux_eq_lem_704 (fun n : aux_sym_247 => n.1) inj
    (image ▸ (aux_sym_2695.mono_right Finset.subset_union_left).symm) fun n hn => by
      obtain ⟨n, hn', rfl⟩ := Finset.mem_image.1 hn
      rw [Function.comp_apply, back, hl n hn', keep]
  refine ⟨τ * σ, (I ∪ I.image σ) ∪ (I.image σ ∪ (I.image σ).image (f ∘ σ)), fun n => ?_, fun n hn => ?_,
    fun n hn => ?_⟩
  · exact (h_step_55530 _).trans (keep n)
  · rw [Equiv.Perm.mul_apply, aux_sym_7309 _ (Finset.mem_image_of_mem σ hn), Function.comp_apply, back]
  · rw [Finset.notMem_union] at hn
    rw [Equiv.Perm.mul_apply, fix n hn.1, fix' n hn.2]

end aux_sym_4249.AuxNs1985
