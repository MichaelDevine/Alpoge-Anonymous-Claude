module
public import Proofs.Finset.FinsetIff3

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs1985
open AuxNs2836
set_option linter.unusedSectionVars false

section Swap
variable {α : Type} [DecidableEq α] [Nonempty α] {J : Finset α} {f : α → α}

def finsetDef_58 (J : Finset α) (f : α → α) (n : α) : α :=
  if n ∈ J then f n else if n ∈ J.image f then Function.invFunOn f J n else n

theorem aux_eq_lem_8578 {n : α} (hn : n ∈ J) : finsetDef_58 J f n = f n := by
  simp only [finsetDef_58, hn, ↓reduceIte]

theorem aux_eq_lem_12367 {n : α} (hn : n ∉ J ∪ J.image f) : finsetDef_58 J f n = n := by
  simp_all [finsetDef_58]

theorem aux_eq_lem_16656 (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) {n : α} (hn : n ∈ J) :
    finsetDef_58 J f (f n) = n := by
  have aux_sym_6739 := Finset.mem_image_of_mem f hn
  simp only [finsetDef_58, Finset.disjoint_left.1 hd aux_sym_6739, aux_sym_6739, ↓reduceIte]
  exact hf.leftInvOn_invFunOn hn

theorem aux_lem_9044 (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J) :
    Function.Involutive (finsetDef_58 J f) := by
  intro n
  by_cases h₁ : n ∈ J
  · rw [aux_eq_lem_8578 h₁, aux_eq_lem_16656 hf hd h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [aux_eq_lem_16656 hf hd hm, aux_eq_lem_8578 hm]
  simp [aux_eq_lem_12367, h₁, h₂]

theorem aux_eq_lem_704 {β : Type} (label : α → β) (hf : Set.InjOn f J) (hd : Disjoint (J.image f) J)
    (hl : ∀ n ∈ J, label (f n) = label n) : ∃ σ : Equiv.Perm α, (∀ n, label (σ n) = label n) ∧ σ * σ = 1 ∧
      (∀ n ∈ J, σ n = f n) ∧ ∀ n ∉ J ∪ J.image f, σ n = n := by
  have hi := aux_lem_9044 hf hd
  refine ⟨hi.toPerm _, fun n => ?_, Equiv.ext fun n => hi n, fun n hn => aux_eq_lem_8578 hn,
    fun n hn => aux_eq_lem_12367 hn⟩
  show label (finsetDef_58 J f n) = label n
  by_cases h₁ : n ∈ J
  · rw [aux_eq_lem_8578 h₁, hl n h₁]
  by_cases h₂ : n ∈ J.image f
  · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 h₂
    rw [aux_eq_lem_16656 hf hd hm, hl m hm]
  simp [aux_eq_lem_12367, h₁, h₂]

end Swap

section AuxStruct247
variable {N : Type} [AuxClass N] [DecidableEq N] {σ : Equiv.Perm N}

theorem aux_eq_lem_2874 (hσ : ∀ n, AuxClass.size (σ n) = AuxClass.size n) (n : N) :
    AuxClass.size (σ.symm n) = AuxClass.size n :=
  (hσ (σ.symm n)).symm.trans (congrArg AuxClass.size (σ.apply_symm_apply n))

theorem aux_eq_lem_4963 (ω : auxDef_77 N) {m n : N} (h : m = n) : (ω m : ℕ) = ω n := by subst h; rfl

def auxDef_7825 (σ : Equiv.Perm N) (hσ : ∀ n, AuxClass.size (σ n) = AuxClass.size n) : Equiv.Perm (auxDef_77 N) where
  toFun ω n := (ω (σ.symm n)).cast (aux_eq_lem_2874 hσ n)
  invFun ω n := (ω (σ n)).cast (hσ n)
  left_inv ω := funext fun n => Fin.ext (aux_eq_lem_4963 ω (σ.symm_apply_apply n))
  right_inv ω := funext fun n => Fin.ext (aux_eq_lem_4963 ω (σ.apply_symm_apply n))

variable (hσ : ∀ n, AuxClass.size (σ n) = AuxClass.size n)

theorem aux_eq_lem_13134 (ω : auxDef_77 N) (n : N) : (auxDef_7825 σ hσ ω (σ n) : ℕ) = ω n :=
  aux_eq_lem_4963 ω (σ.symm_apply_apply n)

theorem aux_iff_lem_2081 {a b : auxDef_77 N} {n : N} :
    (auxDef_7825 σ hσ).symm a n = (auxDef_7825 σ hσ).symm b n ↔ a (σ n) = b (σ n) := by
  simp only [Fin.ext_iff]; rfl

theorem of_finset_lem_139 {S : Finset N} (hS : ∀ n ∉ S, σ n = n) : Renaming (auxDef_7825 σ hσ) S := by
  refine ⟨fun ω => aux_sym_8342.2 fun n hn => Fin.ext (show (ω (σ.symm n) : ℕ) = ω n from
    aux_eq_lem_4963 ω (σ.symm_apply_eq.2 (hS n hn).symm)), fun ω ω' e => aux_iff_lem_2007.2 fun n hn => ?_⟩
  have hm : σ.symm n ∈ S := by_contra fun h => h ((by simpa using hS _ h : n = σ.symm n) ▸ hn)
  exact Fin.ext (show (ω (σ.symm n) : ℕ) = ω' (σ.symm n) by rw [aux_iff_lem_2007.1 e _ hm])

theorem eq_of_finset_lem_416 (I : Finset N) : (aux_sym_3124 I).move (auxDef_7825 σ hσ) = aux_sym_3124 (I.image σ) := by
  ext a b
  rw [aux_iff_lem_1832, aux_iff_lem_2007, aux_iff_lem_2007, Finset.forall_mem_image]
  simp only [aux_iff_lem_2081 hσ]

theorem eq_of_finset_lem_197 (I : Finset N) : (aux_sym_90 I).move (auxDef_7825 σ hσ) = aux_sym_90 (I.image σ) := by
  ext a b
  rw [aux_iff_lem_1832, aux_sym_8342, aux_sym_8342]
  simp only [aux_iff_lem_2081 hσ, ← σ.forall_congr_right (q := fun m => m ∉ I.image σ → a m = b m),
    σ.injective.mem_finset_image]

end AuxStruct247

instance : Nonempty aux_sym_247 := inferInstanceAs (Nonempty (ℕ × ℕ))

theorem aux_eq_lem_272 (J A : Finset aux_sym_247) : ∃ σ : Equiv.Perm aux_sym_247, (∀ n, (σ n).1 = n.1) ∧ σ * σ = 1 ∧
    Disjoint (J.image σ) (A ∪ J) ∧ ∀ n, n ∉ J ∪ J.image σ → σ n = n := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, ∀ y ∈ A ∪ J, (y : ℕ × ℕ).2 ≤ S :=
    ⟨_, fun y hy => Finset.le_sup (f := fun n : aux_sym_247 => (n : ℕ × ℕ).2) hy⟩
  let f : aux_sym_247 → aux_sym_247 := fun n => ((n : ℕ × ℕ).1, (n : ℕ × ℕ).2 + S + 1)
  have hd : Disjoint (J.image f) (A ∪ J) := Finset.disjoint_left.2 fun z hz h_step_31160 => by
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hz
    simpa [f] using hS _ h_step_31160
  obtain ⟨σ, hl, h_step_26281, aux_sym_5952, hout⟩ := aux_eq_lem_704 (fun n : aux_sym_247 => (n : ℕ × ℕ).1)
    fun x _ y _ h => by
      have := Prod.ext_iff.1 h
      exact Prod.ext this.1 (by simp only [f] at this; omega)
    (hd.mono_right Finset.subset_union_right) fun _ _ => rfl
  have h_step_5657 : J.image σ = J.image f := Finset.image_congr fun n hn => aux_sym_5952 n hn
  exact ⟨σ, hl, h_step_26281, h_step_5657 ▸ hd, h_step_5657 ▸ hout⟩

theorem finset_eq_lem_33 (I : Finset aux_sym_247) (f : aux_sym_247 → aux_sym_247) (hf : Set.InjOn f I)
    (hl : ∀ n ∈ I, (f n).1 = n.1) : ∃ (σ : Equiv.Perm aux_sym_247) (S : Finset aux_sym_247), (∀ n, (σ n).1 = n.1) ∧
      (∀ n ∈ I, σ n = f n) ∧ ∀ n ∉ S, σ n = n := by
  obtain ⟨τ, h_step_36194, h_step_35642, h_step_3369, h_step_21148⟩ := aux_eq_lem_272 I (I ∪ I.image f)
  have hτ : ∀ n, τ (τ n) = n := DFunLike.congr_fun h_step_35642
  have hg : Set.InjOn (fun n => f (τ n)) (I.image τ) := by
    simp only [Finset.coe_image, Set.InjOn, Set.forall_mem_image, hτ]
    exact fun a ha b hb h => congrArg τ (hf ha hb h)
  have aux_sym_6739 : (I.image τ).image (fun n => f (τ n)) = I.image f := by
    simp [Finset.image_image, Function.comp_def, hτ]
  have hgd := aux_sym_6739 ▸ (h_step_3369.mono_right (Finset.subset_union_right.trans Finset.subset_union_left)).symm
  have hgl : ∀ n ∈ I.image τ, (f (τ n)).1 = n.1 := by
    simpa [Finset.forall_mem_image, hτ, h_step_36194] using hl
  obtain ⟨ρ, h_step_33735, -, h_step_16697, h_step_21009⟩ := aux_eq_lem_704 (fun n : aux_sym_247 => (n : ℕ × ℕ).1) hg hgd hgl
  refine ⟨ρ * τ, I ∪ I.image τ ∪ I.image f, fun n => (h_step_33735 (τ n)).trans (h_step_36194 n), fun n hn => ?_,
    fun n hn => ?_⟩
  · simp [h_step_16697 _ (Finset.mem_image_of_mem τ hn), hτ]
  simp only [Finset.mem_union, not_or] at hn
  rw [Equiv.Perm.mul_apply, h_step_21148 n (by simp [hn]), h_step_21009 n (by simp [aux_sym_6739, hn])]

end aux_sym_4249.AuxNs1985
