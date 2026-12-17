module
public import Proofs.General.AuxModule28

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4106

structure aux_sym_9908 (g : Equiv.Perm (auxDef_77 aux_sym_247)) (I B : Finset aux_sym_247) : Prop where
  aux_sym_8187 : (aux_sym_3124 I).move g = aux_sym_3124 B
  fld_771 : (aux_sym_90 I).move g = aux_sym_90 B

private theorem aux_iff_lem_2007 {I : Finset aux_sym_247} {ω ω' : auxDef_77 aux_sym_247} : aux_sym_3124 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

private theorem aux_sym_8342 {I : Finset aux_sym_247} {ω ω' : auxDef_77 aux_sym_247} : aux_sym_90 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

namespace aux_sym_9908
variable {g g' : Equiv.Perm (auxDef_77 aux_sym_247)} {I B B' : Finset aux_sym_247}

theorem mul (h' : aux_sym_9908 g' B B') (h : aux_sym_9908 g I B) : aux_sym_9908 (g' * g) I B' :=
  ⟨by rw [aux_sym_384.move_mul, h.aux_sym_8187, h'.aux_sym_8187], by rw [aux_sym_384.move_mul, h.fld_771, h'.fld_771]⟩

theorem aux_decl_130 (h : aux_sym_9908 g I B) : aux_sym_9908 g⁻¹ B I :=
  ⟨by rw [← h.aux_sym_8187, ← aux_sym_384.move_mul, inv_mul_cancel, aux_sym_384.aux_eq_lem_3549],
    by rw [← h.fld_771, ← aux_sym_384.move_mul, inv_mul_cancel, aux_sym_384.aux_eq_lem_3549]⟩

theorem aux_lem_12663 (h : aux_sym_9908 g I B) {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 I) : (x.move g).AuxNs6217 B :=
  hx.move h.aux_sym_8187 h.fld_771

theorem aux_iff_lem_2008 (h : aux_sym_9908 g I B) {ω ω' : auxDef_77 aux_sym_247} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← aux_iff_lem_2007, ← aux_iff_lem_2007, ← h.aux_sym_8187]
  show aux_sym_3124 I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
end aux_sym_9908

private theorem eq_of_finset_lem_12 {B : Finset aux_sym_247} {g g' : Equiv.Perm (auxDef_77 aux_sym_247)}
    (h₁ : ∀ ω, aux_sym_3124 B (g.symm ω) (g'.symm ω)) (h₂ : (aux_sym_90 B).move g = (aux_sym_90 B).move g')
    {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 B) : x.move g = x.move g' := by
  have key : ∀ Y : aux_sym_384 aux_sym_247, aux_sym_3124 B ≤ Y → Y.move g = Y.move g' := fun Y hY => by
    ext a b
    show Y (g.symm a) (g.symm b) ↔ Y (g'.symm a) (g'.symm b)
    exact ⟨fun e => Y.trans (Y.symm (hY (h₁ a))) (Y.trans e (hY (h₁ b))),
      fun e => Y.trans (hY (h₁ a)) (Y.trans e (Y.symm (hY (h₁ b))))⟩
  funext t
  show aux_sym_384.move g (x t) = aux_sym_384.move g' (x t)
  by_cases ht : t ≤ 0
  · rw [hx.neg t ht, aux_sym_384.aux_eq_lem_387, aux_sym_384.aux_eq_lem_387, h₂, key (x.aux_decl_158 B t) le_sup_right]
  · exact key _ (hx.pos t (not_le.1 ht))

section Swap
variable {u : Equiv.Perm (auxDef_77 aux_sym_247)} {B B' : Finset aux_sym_247}

private def finsetDef_58 (u : Equiv.Perm (auxDef_77 aux_sym_247)) (B B' : Finset aux_sym_247) (ω : auxDef_77 aux_sym_247) : auxDef_77 aux_sym_247 :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem aux_eq_lem_3589 {n : aux_sym_247} (hn : n ∈ B') (ω : auxDef_77 aux_sym_247) :
    finsetDef_58 u B B' ω n = u ω n := by simp [finsetDef_58, hn]

private theorem aux_eq_lem_3389 (hd : Disjoint B B') {n : aux_sym_247} (hn : n ∈ B) (ω : auxDef_77 aux_sym_247) :
    finsetDef_58 u B B' ω n = u⁻¹ ω n := by simp [finsetDef_58, hn, Finset.disjoint_left.1 hd hn]

private theorem aux_eq_lem_4397 {n : aux_sym_247} (hn : n ∉ B) (hn' : n ∉ B') (ω : auxDef_77 aux_sym_247) :
    finsetDef_58 u B B' ω n = ω n := by simp [finsetDef_58, hn, hn']

private theorem aux_lem_9044 (hu : aux_sym_9908 u B B') (hd : Disjoint B B') :
    Function.Involutive (finsetDef_58 u B B') := by
  intro ω
  funext n
  by_cases h' : n ∈ B'
  · rw [aux_eq_lem_3589 h', hu.aux_iff_lem_2008.2 (fun m hm => aux_eq_lem_3389 hd hm ω) n h',
      ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  · by_cases h : n ∈ B
    · rw [aux_eq_lem_3389 hd h, hu.aux_decl_130.aux_iff_lem_2008.2 (fun m hm => aux_eq_lem_3589 hm ω) n h,
        ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · rw [aux_eq_lem_4397 h h', aux_eq_lem_4397 h h']

theorem aux_sym_9908.aux_eq_lem_11958 (hu : aux_sym_9908 u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 B → x.move h = x.move u := by
  have hi := aux_lem_9044 hu hd
  refine ⟨⟨finsetDef_58 u B B', finsetDef_58 u B B', hi, hi⟩, ⟨fun ω => ?_, fun ω ω' hω => ?_⟩,
    fun x hx => eq_of_finset_lem_12 (fun ω => ?_) ?_ hx⟩
  · show aux_sym_90 (B ∪ B') (finsetDef_58 u B B' ω) ω
    refine aux_sym_8342.2 fun n hn => ?_
    rw [Finset.mem_union, not_or] at hn
    exact aux_eq_lem_4397 hn.1 hn.2 ω
  · show aux_sym_3124 (B ∪ B') (finsetDef_58 u B B' ω) (finsetDef_58 u B B' ω')
    have h_step_22505 := aux_iff_lem_2007.1 hω
    refine aux_iff_lem_2007.2 fun n hn => ?_
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [aux_eq_lem_3389 hd hn, aux_eq_lem_3389 hd hn]
      exact hu.aux_decl_130.aux_iff_lem_2008.2 (fun m hm => h_step_22505 m (Finset.mem_union_right _ hm)) n hn
    · rw [aux_eq_lem_3589 hn, aux_eq_lem_3589 hn]
      exact hu.aux_iff_lem_2008.2 (fun m hm => h_step_22505 m (Finset.mem_union_left _ hm)) n hn
  · exact aux_iff_lem_2007.2 fun n hn => aux_eq_lem_3389 hd hn ω
  · rw [hu.fld_771]
    ext a b
    show aux_sym_90 B (finsetDef_58 u B B' a) (finsetDef_58 u B B' b) ↔ aux_sym_90 B' a b
    rw [aux_sym_8342, aux_sym_8342]
    constructor
    · intro h n hn
      by_cases hB : n ∈ B
      · refine hu.aux_iff_lem_2008.1 (fun m hm => ?_) n hB
        rw [← aux_eq_lem_3589 hm, ← aux_eq_lem_3589 hm]
        exact h m (Finset.disjoint_right.1 hd hm)
      · simpa only [aux_eq_lem_4397 hB hn] using h n hB
    · intro h n hn
      by_cases hB' : n ∈ B'
      · rw [aux_eq_lem_3589 hB', aux_eq_lem_3589 hB']
        exact hu.aux_iff_lem_2008.2 (fun m hm => h m (Finset.disjoint_left.1 hd hm)) n hB'
      · rw [aux_eq_lem_4397 hn hB', aux_eq_lem_4397 hn hB']
        exact h n hB'
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (auxDef_77 aux_sym_247)} {B B' : A → Finset aux_sym_247}

private theorem i_union_eq_lem_2 (hu : ∀ a ∈ s, aux_sym_9908 (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.aux_sym_62 _, by simp⟩
  | insert b s hb ih =>
    obtain ⟨h₁, hr₁, hm₁⟩ := ih (fun a ha => hu a (Finset.mem_insert_of_mem ha))
      (fun a ha => hd a (Finset.mem_insert_of_mem ha)) (hs.subset (by simp))
    obtain ⟨h₀, hr₀, hm₀⟩ := (hu b (Finset.mem_insert_self b s)).aux_eq_lem_11958
      (hd b (Finset.mem_insert_self b s))
    have hdis : Disjoint (B b ∪ B' b) (s.biUnion fun a => B a ∪ B' a) := by
      refine (Finset.disjoint_biUnion_right _ _ _).2 fun a ha =>
        hs (by simp) (by simp [ha]) fun e => hb (e ▸ ha)
    refine ⟨h₁ * h₀, ?_, fun a ha x hx => ?_⟩
    · rw [Finset.biUnion_insert]
      exact (hr₁.mono Finset.subset_union_right).mul (hr₀.mono Finset.subset_union_left)
    rw [aux_sym_1917.move_mul]
    obtain rfl | ha := Finset.mem_insert.1 ha
    · rw [hm₀ x hx]
      exact ((hu a (Finset.mem_insert_self a s)).aux_lem_12663 hx).aux_eq_lem_4608 hr₁
        (hdis.symm.mono_right Finset.subset_union_right)
    · rw [hx.aux_eq_lem_4608 hr₀ (hdis.mono_right
        (Finset.subset_union_left.trans (Finset.subset_biUnion_of_mem (fun a => B a ∪ B' a) ha))), hm₁ a ha x hx]

theorem aux_eq_lem_6149 (hu : ∀ a ∈ s, aux_sym_9908 (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, AuxNs4763 h ∧ ∀ a ∈ s, ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 (B a) → x.move h = x.move (u a) := by
  classical
  obtain ⟨σ, hσ, -, h_step_13620, hfix⟩ := aux_sym_4249.aux_eq_lem_272 (s.biUnion B) (s.biUnion B')
  obtain ⟨w, hw, -, h_step_31256⟩ := finset_eq_lem_144 σ (fun n => congrArg (· + 2) (hσ n)) _ hfix
  have hC : ∀ a ∈ s, (B a).image σ ⊆ (s.biUnion B).image σ := fun a ha =>
    Finset.image_subset_image (Finset.subset_biUnion_of_mem B ha)
  have hwc : ∀ a, aux_sym_9908 w (B a) ((B a).image σ) := fun a => ⟨(h_step_31256 _).1, (h_step_31256 _).2⟩
  have aux_sym_2695 : ∀ a ∈ s, ∀ b ∈ s, Disjoint ((B a).image σ) (B' b) := fun a ha b hb =>
    (h_step_13620.mono (hC a ha) Finset.subset_union_left).mono_right (Finset.subset_biUnion_of_mem B' hb)
  obtain ⟨h₂, hr₂, hm₂⟩ := i_union_eq_lem_2 (u := fun a => u a * w⁻¹)
    (B := fun a => (B a).image σ) (B' := B') (fun a ha => (hu a ha).mul (hwc a).aux_decl_130)
    (fun a ha => aux_sym_2695 a ha a ha) (fun a ha b hb hab => by
      refine Finset.disjoint_union_left.2 ⟨Finset.disjoint_union_right.2 ⟨?_, aux_sym_2695 a ha b hb⟩,
        Finset.disjoint_union_right.2 ⟨(aux_sym_2695 b hb a ha).symm, hB' ha hb hab⟩⟩
      exact (Finset.disjoint_image σ.injective).2 (hB ha hb hab))
  refine ⟨h₂ * w, AuxNs4763.mul ⟨_, hr₂⟩ ⟨_, hw⟩, fun a ha x hx => ?_⟩
  rw [aux_sym_1917.move_mul, hm₂ a ha _ ((hwc a).aux_lem_12663 hx), ← aux_sym_1917.move_mul, inv_mul_cancel_right]

def AuxNs2137 (φ : aux_sym_1917 aux_sym_247 → aux_sym_1917 aux_sym_247) (I B : Finset aux_sym_247) : Prop :=
  ∃ g, AuxNs4763 g ∧ aux_sym_9908 g I B ∧ ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 I → φ x = x.move g

namespace AuxNs2137
variable {φ φ' : aux_sym_1917 aux_sym_247 → aux_sym_1917 aux_sym_247} {I B B' : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247}

theorem aux_lem_12663 (h : AuxNs2137 φ I B) (hx : x.AuxNs6217 I) : (φ x).AuxNs6217 B :=
  let ⟨_, _, hc, hφ⟩ := h
  hφ x hx ▸ hc.aux_lem_12663 hx

theorem norm (h : AuxNs2137 φ I B) (hx : x.AuxNs6217 I) : (φ x).norm = x.norm :=
  let ⟨_, hg, _, hφ⟩ := h
  hφ x hx ▸ aux_sym_1917.AuxNs392.norm_eq_lem_67 ⟨I, hx⟩ hg

theorem comp (h' : AuxNs2137 φ' B B') (h : AuxNs2137 φ I B) : AuxNs2137 (fun x => φ' (φ x)) I B' := by
  obtain ⟨g, hg, hc, hφ⟩ := h
  obtain ⟨g', hg', hc', hφ'⟩ := h'
  refine ⟨g' * g, hg'.mul hg, hc'.mul hc, fun x hx => ?_⟩
  show φ' (φ x) = _
  rw [hφ x hx, hφ' _ (hc.aux_lem_12663 hx), aux_sym_1917.move_mul]
end AuxNs2137

theorem of_finset_lem_113 (c : ℕ) (I : Finset aux_sym_247) : AuxNs2137 (aux_sym_1917.aux_decl_2 c) I (I.image (aux_sym_247.aux_sym_240 c)) := by
  obtain ⟨g, h₁, h₂, h₃⟩ := eq_of_finset_lem_372 c I
  exact ⟨g.1, g.2, ⟨h₁, h₂⟩, h₃⟩

theorem aux_lem_21204 {m : ℕ} (c : AuxNs6246 m) (j : Fin m) (k : Fin (c.q j)) :
    AuxNs2137 (aux_sym_1917.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.aux_sym_8187 j k, c.fld_771 j k⟩, fun _ _ => rfl⟩

theorem eq_of_finset_lem_206 {I : A → Finset aux_sym_247} {φ φ' : A → aux_sym_1917 aux_sym_247 → aux_sym_1917 aux_sym_247}
    (h : ∀ a ∈ s, AuxNs2137 (φ a) (I a) (B a)) (h' : ∀ a ∈ s, AuxNs2137 (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, AuxNs4763 g ∧ ∀ a ∈ s, ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 (I a) → (φ a x).move g = φ' a x := by
  simp only [AuxNs2137] at h h'
  choose! g hg using h
  choose! g' hg' using h'
  obtain ⟨k, hk, aux_sym_9143⟩ := aux_eq_lem_6149 (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (hg' a ha).2.1.mul (hg a ha).2.1.aux_decl_130) hB hB'
  refine ⟨k, hk, fun a ha x hx => ?_⟩
  rw [(hg a ha).2.2 x hx, aux_sym_9143 a ha _ ((hg a ha).2.1.aux_lem_12663 hx), ← aux_sym_1917.move_mul, inv_mul_cancel_right, (hg' a ha).2.2 x hx]

end aux_sym_4249.AuxNs4106
