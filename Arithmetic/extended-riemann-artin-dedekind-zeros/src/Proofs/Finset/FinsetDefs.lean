module
public import Proofs.Finset.FinsetMod36

@[expose] public section

noncomputable section
namespace aux_sym_10207.AuxNs207.AuxNs1194
open aux_sym_4249 aux_sym_4249.aux_sym_1256

structure AuxNs3957 (g : auxDef_4947) (I I' : Finset aux_sym_247) : Prop where
  aux_sym_9758 : Renaming g.1 (I ∪ I')
  keep : ∀ ω, ∀ n ∈ I, g.1 ω n = ω n

variable {g : auxDef_4947} {I I' : Finset aux_sym_247}

theorem AuxNs3957.aux_eq_lem_11337 (h : AuxNs3957 g I I') (ω : aux_sym_1797) : ∀ n ∈ I, g.1.symm ω n = ω n := by
  intro n hn
  have e := h.keep (g.1.symm ω) n hn
  rw [Equiv.apply_symm_apply] at e
  exact e.symm

theorem AuxNs3957.aux_eq_lem_14564 (h : AuxNs3957 g I I') (ω : aux_sym_1797) {n : aux_sym_247} (hn : n ∉ I ∪ I') : g.1 ω n = ω n :=
  aux_sym_8342.1 (h.aux_sym_9758.1 ω) n hn

theorem AuxNs3957.congr (h : AuxNs3957 g I I') {ω ω' : aux_sym_1797} (hω : ∀ n ∈ I ∪ I', ω n = ω' n) :
    ∀ n ∈ I ∪ I', g.1 ω n = g.1 ω' n :=
  aux_iff_lem_2007.1 (h.aux_sym_9758.2 ω ω' (aux_iff_lem_2007.2 hω))

theorem AuxNs3957.aux_lem_413 (h : AuxNs3957 g I I') {ω ω' : aux_sym_1797} (hω : ∀ n ∈ I ∪ I', ω n = ω' n) :
    ∀ n ∈ I ∪ I', g.1.symm ω n = g.1.symm ω' n :=
  aux_iff_lem_2007.1 (h.aux_sym_9758.aux_decl_130.2 ω ω' (aux_iff_lem_2007.2 hω))

def aux_sym_5108 (h : AuxNs3957 g I I') (ω : aux_sym_1797) : Equiv.Perm (finsetDef_96 I') where
  toFun x := aux_sym_9859 I' (g.1 (aux_sym_229 I' ω x))
  invFun x := aux_sym_9859 I' (g.1.symm (aux_sym_229 I' ω x))
  left_inv x := by
    have e : ∀ n ∈ I ∪ I', aux_sym_229 I' ω (aux_sym_9859 I' (g.1 (aux_sym_229 I' ω x))) n = g.1 (aux_sym_229 I' ω x) n := by
      intro n hn
      by_cases h' : n ∈ I'
      · rw [eq_of_finset_lem_138 _ _ h']
        rfl
      · have hI : n ∈ I := (Finset.mem_union.1 hn).resolve_right h'
        rw [eq_of_finset_lem_209 _ _ h', h.keep _ n hI, eq_of_finset_lem_209 _ _ h']
    funext m
    have e' := h.aux_lem_413 e m.1 (Finset.mem_union_right _ m.2)
    show g.1.symm (aux_sym_229 I' ω (aux_sym_9859 I' (g.1 (aux_sym_229 I' ω x)))) m.1 = x m
    rw [e', Equiv.symm_apply_apply, eq_of_finset_lem_138 _ _ m.2]
  right_inv x := by
    have e : ∀ n ∈ I ∪ I', aux_sym_229 I' ω (aux_sym_9859 I' (g.1.symm (aux_sym_229 I' ω x))) n = g.1.symm (aux_sym_229 I' ω x) n := by
      intro n hn
      by_cases h' : n ∈ I'
      · rw [eq_of_finset_lem_138 _ _ h']
        rfl
      · have hI : n ∈ I := (Finset.mem_union.1 hn).resolve_right h'
        rw [eq_of_finset_lem_209 _ _ h', h.aux_eq_lem_11337 _ n hI, eq_of_finset_lem_209 _ _ h']
    funext m
    have e' := h.congr e m.1 (Finset.mem_union_right _ m.2)
    show g.1 (aux_sym_229 I' ω (aux_sym_9859 I' (g.1.symm (aux_sym_229 I' ω x)))) m.1 = x m
    rw [e', Equiv.apply_symm_apply, eq_of_finset_lem_138 _ _ m.2]

theorem AuxNs3957.aux_eq_lem_9348 (h : AuxNs3957 g I I') (ω : aux_sym_1797) : aux_sym_9859 I' (g.1 ω) = aux_sym_5108 h ω (aux_sym_9859 I' ω) := by
  show aux_sym_9859 I' (g.1 ω) = aux_sym_9859 I' (g.1 (aux_sym_229 I' ω (aux_sym_9859 I' ω)))
  rw [eq_of_finset_lem_255]

theorem AuxNs3957.aux_eq_lem_8920 (h : AuxNs3957 g I I') {ω ω' : aux_sym_1797} (hω : ∀ n ∈ I, ω n = ω' n) : aux_sym_5108 h ω = aux_sym_5108 h ω' := by
  ext x m
  have e : ∀ n ∈ I ∪ I', aux_sym_229 I' ω x n = aux_sym_229 I' ω' x n := by
    intro n hn
    by_cases h' : n ∈ I'
    · rw [eq_of_finset_lem_138 _ _ h', eq_of_finset_lem_138 _ _ h']
    · rw [eq_of_finset_lem_209 _ _ h', eq_of_finset_lem_209 _ _ h']
      exact hω n ((Finset.mem_union.1 hn).resolve_right h')
  exact congrArg Fin.val (h.congr e m.1 (Finset.mem_union_right _ m.2))

theorem AuxNs3957.aux_eq_lem_14396 (h : AuxNs3957 g I I') (ω : aux_sym_1797) : g.1 ω = aux_sym_229 I' ω (aux_sym_5108 h ω (aux_sym_9859 I' ω)) := by
  funext n
  by_cases h' : n ∈ I'
  · rw [eq_of_finset_lem_138 _ _ h', ← h.aux_eq_lem_9348]
    rfl
  · rw [eq_of_finset_lem_209 _ _ h']
    by_cases hI : n ∈ I
    · exact h.keep ω n hI
    · exact h.aux_eq_lem_14564 ω (by simp [hI, h'])

theorem finset_exists_lem_8 {Γ : Type} {T : aux_sym_1797 → Γ} (hT : (aux_sym_788.aux_decl_51 I).Is T) (hg : aux_decl_574 g T = T) :
    ∃ I' : Finset aux_sym_247, Disjoint I I' ∧ AuxNs3957 g I I' := by
  obtain ⟨S, hS⟩ := (show AuxNs4763 g.1 from g.2)
  refine ⟨S \ I, Finset.disjoint_sdiff, ⟨hS.mono fun n hn => ?_, ?_⟩⟩
  · by_cases h : n ∈ I <;> simp [h, hn]
  · intro ω n hn
    have hk : Setoid.ker T = aux_sym_3124 I := aux_sym_1069.iff_of_finset_lem_31.1 hT
    have e : T (g.1 ω) = T ω := by
      have := congrFun hg (g.1 ω)
      simp only [Function.comp_apply, Equiv.symm_apply_apply] at this
      exact this.symm
    have hf : (aux_sym_3124 I) (g.1 ω) ω := by
      rw [← hk]
      exact e
    exact aux_iff_lem_2007.1 hf n hn

theorem AuxNs3957.conj (hg : AuxNs3957 g I I') (hI : Disjoint I I') {e : auxDef_4947} {I₂ : Finset aux_sym_247} (he : AuxNs4454 e I' I₂)
    (hd : Disjoint I₂ (I ∪ I')) : AuxNs3957 (e * g * e) I I₂ := by
  obtain ⟨τ, hτ, hinv, h_step_5657, hfix⟩ := he
  have heR := (show AuxNs4454 e I' I₂ from ⟨τ, hτ, hinv, h_step_5657, hfix⟩).renaming
  have hE : ∀ (ω : aux_sym_1797) (n : aux_sym_247), e.1 ω n = ω (auxDef_1269 τ n) := fun ω n => by
    rw [hτ, ← aux_sym_1069.aux_eq_lem_7160 hinv, aux_sym_1069.aux_eq_lem_13566]
  have hee : ∀ (ω : aux_sym_1797) (n : aux_sym_247), e.1 ω (auxDef_1269 τ n) = ω n := fun ω n => by
    rw [← hE (e.1 ω) n]
    exact congrArg (fun f : auxDef_4947 => f.1 ω n) heR.2
  have hoff : ∀ (ω : aux_sym_1797) (n : aux_sym_247), n ∉ I' ∪ I₂ → e.1 ω n = ω n := fun ω n hn => aux_sym_8342.1 (heR.1.1 ω) n hn
  have hI₂ : ∀ n ∈ I', auxDef_1269 τ n ∈ I₂ := fun n hn => h_step_5657 ▸ Finset.mem_image_of_mem _ hn
  have hI₁ : ∀ n ∈ I₂, auxDef_1269 τ n ∈ I' := fun n hn => by
    rw [← h_step_5657] at hn
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hn
    rw [hinv]
    exact hk
  have hnI : ∀ n ∈ I, n ∉ I' ∪ I₂ := fun n hn h => by
    rcases Finset.mem_union.1 h with h | h
    · exact Finset.disjoint_left.1 hI hn h
    · exact Finset.disjoint_left.1 hd h (Finset.mem_union_left _ hn)
  have hmul : ∀ ω : aux_sym_1797, (e * g * e).1 ω = e.1 (g.1 (e.1 ω)) := fun ω => rfl
  refine ⟨of_finset_lem_75 (fun ω n hn => ?_) (fun ω ω' h n hn => ?_), fun ω n hn => ?_⟩
  · rw [hmul]
    have hn₂ : n ∉ I₂ := fun h => hn (Finset.mem_union_right _ h)
    have h_step_50172 : n ∉ I := fun h => hn (Finset.mem_union_left _ h)
    by_cases h₁ : n ∈ I'
    · have hm : auxDef_1269 τ n ∉ I ∪ I' := Finset.disjoint_left.1 hd (hI₂ n h₁)
      rw [hE, hg.aux_eq_lem_14564 _ hm, hee]
    · have hn' : n ∉ I' ∪ I₂ := by simp [h₁, hn₂]
      rw [hoff _ n hn', hg.aux_eq_lem_14564  _ (by simp [h_step_50172, h₁]), hoff _ n hn']
  · have h1 : ∀ k ∈ I ∪ I', e.1 ω k = e.1 ω' k := by
      intro k hk
      rcases Finset.mem_union.1 hk with hk | hk
      · rw [hoff _ k (hnI k hk), hoff _ k (hnI k hk)]
        exact h k (Finset.mem_union_left _ hk)
      · rw [hE, hE]
        exact h _ (Finset.mem_union_right _ (hI₂ k hk))
    have h2 := hg.congr h1
    rw [hmul, hmul]
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [hoff _ n (hnI n hn), hoff _ n (hnI n hn)]
      exact h2 n (Finset.mem_union_left _ hn)
    · rw [hE, hE]
      exact h2 _ (Finset.mem_union_right _ (hI₁ n hn))
  · rw [hmul, hoff _ n (hnI n hn), hg.keep _ n hn, hoff _ n (hnI n hn)]

end aux_sym_10207.AuxNs207.AuxNs1194
