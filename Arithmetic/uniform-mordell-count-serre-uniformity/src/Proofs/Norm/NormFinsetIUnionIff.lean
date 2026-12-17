module

public import Proofs.General.AuxModule28

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs4106

private theorem aux_iff_lem_2007 {I : Finset aux_sym_247} {ω ω' : auxDef_77 aux_sym_247} : aux_sym_3124 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

private theorem aux_sym_8342 {I : Finset aux_sym_247} {ω ω' : auxDef_77 aux_sym_247} : aux_sym_90 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

structure aux_sym_9908 (g : Equiv.Perm (auxDef_77 aux_sym_247)) (I B : Finset aux_sym_247) : Prop where
  aux_sym_8187 : (aux_sym_3124 I).move g = aux_sym_3124 B
  fld_771 : (aux_sym_90 I).move g = aux_sym_90 B

namespace aux_sym_9908
variable {g g' : Equiv.Perm (auxDef_77 aux_sym_247)} {I B B' : Finset aux_sym_247}

theorem mul (h' : aux_sym_9908 g' B B') (h : aux_sym_9908 g I B) : aux_sym_9908 (g' * g) I B' :=
  ⟨by rw [aux_sym_384.move_mul, h.aux_sym_8187, h'.aux_sym_8187], by rw [aux_sym_384.move_mul, h.fld_771, h'.fld_771]⟩

theorem aux_decl_130 (h : aux_sym_9908 g I B) : aux_sym_9908 g⁻¹ B I :=
  ⟨by rw [← h.aux_sym_8187, ← aux_sym_384.move_mul, inv_mul_cancel, aux_sym_384.aux_eq_lem_3549],
    by rw [← h.fld_771, ← aux_sym_384.move_mul, inv_mul_cancel, aux_sym_384.aux_eq_lem_3549]⟩

theorem aux_lem_12663 (h : aux_sym_9908 g I B) {x : aux_sym_1917 aux_sym_247} (hx : x.AuxNs6217 I) : (x.move g).AuxNs6217 B := hx.move h.aux_sym_8187 h.fld_771

theorem aux_iff_lem_2008 (h : aux_sym_9908 g I B) {ω ω' : auxDef_77 aux_sym_247} :
    (∀ n ∈ B, g ω n = g ω' n) ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [← aux_iff_lem_2007, ← aux_iff_lem_2007, ← h.aux_sym_8187]
  change aux_sym_3124 I (g.symm (g ω)) (g.symm (g ω')) ↔ _
  rw [g.symm_apply_apply, g.symm_apply_apply]
end aux_sym_9908

section Swap
variable {u : Equiv.Perm (auxDef_77 aux_sym_247)} {B B' : Finset aux_sym_247}

private def finsetDef_58 (u : Equiv.Perm (auxDef_77 aux_sym_247)) (B B' : Finset aux_sym_247) (ω : auxDef_77 aux_sym_247) : auxDef_77 aux_sym_247 :=
  fun n => if n ∈ B' then u ω n else if n ∈ B then u⁻¹ ω n else ω n

private theorem aux_eq_lem_3589 {n : aux_sym_247} (hn : n ∈ B') (ω : auxDef_77 aux_sym_247) : finsetDef_58 u B B' ω n = u ω n :=
  ite_eq_left hn

private theorem aux_eq_lem_3389 (hd : Disjoint B B') {n : aux_sym_247} (hn : n ∈ B) (ω : auxDef_77 aux_sym_247) :
    finsetDef_58 u B B' ω n = u⁻¹ ω n := by
  rw [finsetDef_58, ite_eq_right (Finset.disjoint_left.1 hd hn), ite_eq_left hn]

private theorem aux_eq_lem_4397 {n : aux_sym_247} (hn : n ∉ B) (hn' : n ∉ B') (ω : auxDef_77 aux_sym_247) :
    finsetDef_58 u B B' ω n = ω n := by
  rw [finsetDef_58, ite_eq_right hn', ite_eq_right hn]

private theorem aux_lem_9044 (hu : aux_sym_9908 u B B') (hd : Disjoint B B') :
    Function.Involutive (finsetDef_58 u B B') := fun ω => funext fun n => by
  by_cases hn' : n ∈ B'
  · rw [aux_eq_lem_3589 hn', hu.aux_iff_lem_2008.2 (fun m hm => aux_eq_lem_3389 hd hm ω) n hn']
    simp
  by_cases hn : n ∈ B
  · rw [aux_eq_lem_3389 hd hn, hu.aux_decl_130.aux_iff_lem_2008.2 (fun m hm => aux_eq_lem_3589 hm ω) n hn]
    simp
  · rw [aux_eq_lem_4397 hn hn', aux_eq_lem_4397 hn hn']

theorem aux_sym_9908.aux_eq_lem_11958 (hu : aux_sym_9908 u B B') (hd : Disjoint B B') :
    ∃ h, Renaming h (B ∪ B') ∧ ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 B → x.move h = x.move u := by
  have inv := aux_lem_9044 hu hd
  have on : ∀ Y : aux_sym_384 aux_sym_247, Y.aux_sym_7508 B → Y.move inv.toPerm = Y.move u := fun Y hY => by
    have aux_sym_3679 : ∀ ω, Y (finsetDef_58 u B B' ω) (u⁻¹ ω) := fun ω => hY (aux_iff_lem_2007.2 fun n hn => aux_eq_lem_3389 hd hn ω)
    ext ω ω'
    exact ⟨fun e => Y.trans' (Y.symm' (aux_sym_3679 ω)) (Y.trans' e (aux_sym_3679 ω')),
      fun e => Y.trans' (aux_sym_3679 ω) (Y.trans' e (Y.symm' (aux_sym_3679 ω')))⟩
  have away : (aux_sym_90 B).move inv.toPerm = aux_sym_90 B' := by
    ext ω ω'
    change aux_sym_90 B (finsetDef_58 u B B' ω) (finsetDef_58 u B B' ω') ↔ _
    rw [aux_sym_8342, aux_sym_8342]
    refine ⟨fun e n hn' => ?_, fun e n hn => ?_⟩
    · by_cases hn : n ∈ B
      · refine hu.aux_iff_lem_2008.1 (fun m hm => ?_) n hn
        simpa only [aux_eq_lem_3589 hm] using e m (Finset.disjoint_right.1 hd hm)
      · simpa only [aux_eq_lem_4397 hn hn'] using e n hn
    · by_cases hn' : n ∈ B'
      · rw [aux_eq_lem_3589 hn', aux_eq_lem_3589 hn']
        exact hu.aux_iff_lem_2008.2 (fun m hm => e m (Finset.disjoint_left.1 hd hm)) n hn'
      · rw [aux_eq_lem_4397 hn hn', aux_eq_lem_4397 hn hn', e n hn']
  refine ⟨inv.toPerm, ⟨fun ω => aux_sym_8342.2 fun n hn => ?_, fun ω ω' e => aux_iff_lem_2007.2 fun n hn => ?_⟩, fun x hx => ?_⟩
  · rw [Finset.notMem_union] at hn
    exact aux_eq_lem_4397 hn.1 hn.2 ω
  · rw [aux_iff_lem_2007] at e
    change finsetDef_58 u B B' ω n = finsetDef_58 u B B' ω' n
    rcases Finset.mem_union.1 hn with hn | hn
    · rw [aux_eq_lem_3389 hd hn, aux_eq_lem_3389 hd hn]
      exact hu.aux_decl_130.aux_iff_lem_2008.2 (fun m hm => e m (Finset.mem_union_right _ hm)) n hn
    · rw [aux_eq_lem_3589 hn, aux_eq_lem_3589 hn]
      exact hu.aux_iff_lem_2008.2 (fun m hm => e m (Finset.mem_union_left _ hm)) n hn
  · funext t
    rcases le_or_gt t 0 with ht | ht
    · rw [aux_sym_1917.move, aux_sym_1917.move, hx.neg t ht, aux_sym_384.aux_eq_lem_387, aux_sym_384.aux_eq_lem_387, away, hu.fld_771,
        on (x.aux_decl_158 B t) le_sup_right]
    · exact on _ (hx.pos t ht)
end Swap

variable {A : Type} {s : Finset A} {u : A → Equiv.Perm (auxDef_77 aux_sym_247)} {B B' : A → Finset aux_sym_247}

private theorem i_union_eq_lem_3 (hu : ∀ a ∈ s, aux_sym_9908 (u a) (B a) (B' a))
    (hd : ∀ a ∈ s, Disjoint (B a) (B' a)) (hs : (s : Set A).PairwiseDisjoint fun a => B a ∪ B' a) :
    ∃ h, Renaming h (s.biUnion fun a => B a ∪ B' a) ∧
      ∀ a ∈ s, ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 (B a) → x.move h = x.move (u a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Renaming.aux_sym_62 _, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, aux_sym_9758, e⟩ := ih (fun b hb => hu b (Finset.mem_insert_of_mem hb))
      (fun b hb => hd b (Finset.mem_insert_of_mem hb)) (hs.subset (by simp))
    obtain ⟨h₀, h_step_31305, e₀⟩ := (hu a (Finset.mem_insert_self _ _)).aux_eq_lem_11958 (hd a (Finset.mem_insert_self _ _))
    have aux_sym_6434 : ∀ b ∈ s, Disjoint (B a ∪ B' a) (B b ∪ B' b) := fun b hb =>
      hs (by simp) (by simp [hb]) fun eq => ha (eq ▸ hb)
    rw [Finset.biUnion_insert]
    refine ⟨h₀ * h, (h_step_31305.mono Finset.subset_union_left).mul (aux_sym_9758.mono Finset.subset_union_right), fun b hb x hx => ?_⟩
    rw [aux_sym_1917.move_mul]
    rcases Finset.mem_insert.1 hb with rfl | hb'
    · rw [hx.aux_eq_lem_4608 aux_sym_9758, e₀ x hx]
      exact (Finset.disjoint_biUnion_left _ _ _).2 fun c hc => (aux_sym_6434 c hc).symm.mono_right Finset.subset_union_left
    · rw [e b hb' x hx]
      exact ((hu b hb).aux_lem_12663 hx).aux_eq_lem_4608 h_step_31305 ((aux_sym_6434 b hb').mono_right Finset.subset_union_right)

theorem aux_eq_lem_6149 (hu : ∀ a ∈ s, aux_sym_9908 (u a) (B a) (B' a)) (hB : (s : Set A).PairwiseDisjoint B)
    (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ h, AuxNs4763 h ∧ ∀ a ∈ s, ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 (B a) → x.move h = x.move (u a) := by
  obtain ⟨σ, size, -, aux_sym_2695, fix⟩ := aux_eq_lem_272 (s.biUnion B') (s.biUnion B)
  obtain ⟨τ, aux_sym_9758, -, carry⟩ := finset_eq_lem_144 σ (fun n => congrArg (· + 2) (size n)) _ fix
  have aux_sym_6434 : ∀ a ∈ s, ∀ b ∈ s, Disjoint (B a) ((B' b).image σ) := fun a ha b hb =>
    aux_sym_2695.symm.mono ((Finset.subset_biUnion_of_mem B ha).trans Finset.subset_union_left)
      (Finset.image_subset_image (Finset.subset_biUnion_of_mem B' hb))
  obtain ⟨h, h_step_40199, e⟩ := i_union_eq_lem_3 (u := fun a => τ * u a) (B' := fun a => (B' a).image σ)
    (fun a ha => aux_sym_9908.mul ⟨(carry _).1, (carry _).2⟩ (hu a ha)) (fun a ha => aux_sym_6434 a ha a ha)
    fun a ha b hb ne => Finset.disjoint_union_left.2
      ⟨Finset.disjoint_union_right.2 ⟨hB ha hb ne, aux_sym_6434 a ha b hb⟩, Finset.disjoint_union_right.2
        ⟨(aux_sym_6434 b hb a ha).symm, (Finset.disjoint_image σ.injective).2 (hB' ha hb ne)⟩⟩
  refine ⟨τ⁻¹ * h, AuxNs4763.mul ⟨_, aux_sym_9758.aux_decl_130⟩ ⟨_, h_step_40199⟩, fun a ha x hx => ?_⟩
  rw [aux_sym_1917.move_mul, e a ha x hx, ← aux_sym_1917.move_mul, inv_mul_cancel_left]

def AuxNs2137 (φ : aux_sym_1917 aux_sym_247 → aux_sym_1917 aux_sym_247) (I B : Finset aux_sym_247) : Prop :=
  ∃ g, AuxNs4763 g ∧ aux_sym_9908 g I B ∧ ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 I → φ x = x.move g

namespace AuxNs2137
variable {φ φ' : aux_sym_1917 aux_sym_247 → aux_sym_1917 aux_sym_247} {I B B' : Finset aux_sym_247} {x : aux_sym_1917 aux_sym_247}

theorem aux_lem_12663 (h : AuxNs2137 φ I B) (hx : x.AuxNs6217 I) : (φ x).AuxNs6217 B :=
  let ⟨_, _, carry, e⟩ := h
  e x hx ▸ carry.aux_lem_12663 hx

theorem norm (h : AuxNs2137 φ I B) (hx : x.AuxNs6217 I) : (φ x).norm = x.norm :=
  let ⟨_, aux_sym_9758, _, e⟩ := h
  e x hx ▸ aux_sym_1917.AuxNs392.norm_eq_lem_67 ⟨I, hx⟩ aux_sym_9758

theorem comp (h' : AuxNs2137 φ' B B') (h : AuxNs2137 φ I B) : AuxNs2137 (fun x => φ' (φ x)) I B' :=
  let ⟨g, aux_sym_9758, carry, e⟩ := h
  let ⟨g', aux_sym_429, h_step_26822, e'⟩ := h'
  ⟨g' * g, aux_sym_429.mul aux_sym_9758, h_step_26822.mul carry, fun x hx => by
    rw [aux_sym_1917.move_mul, ← e x hx, ← e' _ (h.aux_lem_12663 hx)]⟩
end AuxNs2137

theorem of_finset_lem_113 (c : ℕ) (I : Finset aux_sym_247) : AuxNs2137 (aux_sym_1917.aux_decl_2 c) I (I.image (aux_sym_247.aux_sym_240 c)) :=
  let ⟨g, aux_sym_3124, off, e⟩ := eq_of_finset_lem_372 c I
  ⟨g.1, g.2, ⟨aux_sym_3124, off⟩, e⟩

theorem aux_lem_21204 {m : ℕ} (c : AuxNs6246 m) (j : Fin m) (k : Fin (c.q j)) :
    AuxNs2137 (aux_sym_1917.move (c.g j k).1) (c.I j) (c.I' j k) :=
  ⟨_, (c.g j k).2, ⟨c.aux_sym_8187 j k, c.fld_771 j k⟩, fun _ _ => rfl⟩

theorem eq_of_finset_lem_206 {I : A → Finset aux_sym_247} {φ φ' : A → aux_sym_1917 aux_sym_247 → aux_sym_1917 aux_sym_247}
    (h : ∀ a ∈ s, AuxNs2137 (φ a) (I a) (B a)) (h' : ∀ a ∈ s, AuxNs2137 (φ' a) (I a) (B' a))
    (hB : (s : Set A).PairwiseDisjoint B) (hB' : (s : Set A).PairwiseDisjoint B') :
    ∃ g, AuxNs4763 g ∧ ∀ a ∈ s, ∀ x : aux_sym_1917 aux_sym_247, x.AuxNs6217 (I a) → (φ a x).move g = φ' a x := by
  choose! g _ carry e using h
  choose! g' _ h_step_26822 e' using h'
  obtain ⟨r, aux_sym_9758, hr⟩ := aux_eq_lem_6149 (u := fun a => g' a * (g a)⁻¹)
    (fun a ha => (h_step_26822 a ha).mul (carry a ha).aux_decl_130) hB hB'
  refine ⟨r, aux_sym_9758, fun a ha x hx => ?_⟩
  rw [e a ha x hx, hr a ha _ ((carry a ha).aux_lem_12663 hx), ← aux_sym_1917.move_mul, inv_mul_cancel_right, e' a ha x hx]

end aux_sym_4249.AuxNs4106
