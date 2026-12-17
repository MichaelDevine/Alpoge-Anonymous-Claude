module

public import Proofs.Measure.MeasureIntegralMatrix4

@[expose] public section

noncomputable section
namespace aux_sym_4249
namespace AuxNs2836
variable {N : Type} [AuxClass N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem aux_iff_lem_2007 {ω ω' : auxDef_77 N} : aux_sym_3124 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem aux_sym_8342 {ω ω' : auxDef_77 N} : aux_sym_90 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem aux_le_lem_6321 (h : I ⊆ I') : aux_sym_3124 I' ≤ aux_sym_3124 I :=
  fun _ _ e => aux_iff_lem_2007.2 fun n hn => aux_iff_lem_2007.1 e n (h hn)

omit [DecidableEq N] in
theorem aux_le_lem_2711 (h : I ⊆ I') : aux_sym_90 I ≤ aux_sym_90 I' :=
  fun _ _ e => aux_sym_8342.2 fun n hn => aux_sym_8342.1 e n fun hn' => hn (h hn')

theorem aux_le_lem_240 : aux_sym_90 I ≤ aux_sym_3124 (I' \ I) :=
  fun _ _ e => aux_iff_lem_2007.2 fun n hn => aux_sym_8342.1 e n (Finset.mem_sdiff.1 hn).2

theorem aux_le_lem_9217 : aux_sym_3124 (I' \ I) ⊓ aux_sym_90 I' ≤ aux_sym_90 I := by
  intro ω ω' e
  refine aux_sym_8342.2 fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact aux_iff_lem_2007.1 e.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
  · exact aux_sym_8342.1 e.2 n hn'

theorem aux_lem_14577 {x : aux_sym_1917 N} (hx : x.AuxNs6217 I) (h : I ⊆ I') : x.AuxNs6217 I' where
  mono := hx.mono
  finite := hx.finite
  left := hx.left
  low := hx.low
  high := hx.high
  pos t ht := (aux_le_lem_6321 h).trans (hx.pos t ht)
  neg t ht := by
    have hoff : x t ≤ aux_sym_90 I := (hx.neg t ht).le.trans inf_le_right
    refine le_antisymm (le_inf le_sup_left (hoff.trans (aux_le_lem_2711 h))) ?_
    have h₁ : x.aux_decl_158 I' t ≤ x.aux_decl_158 I t := sup_le_sup_left (aux_le_lem_6321 h) _
    have h₂ : x.aux_decl_158 I' t ≤ aux_sym_3124 (I' \ I) :=
      sup_le (hoff.trans aux_le_lem_240) (aux_le_lem_6321 Finset.sdiff_subset)
    refine le_trans ?_ (hx.neg t ht).ge
    exact le_inf (inf_le_left.trans h₁) ((inf_le_inf_right _ h₂).trans aux_le_lem_9217)

omit [DecidableEq N] in
theorem aux_lem_29551 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (h : I ⊆ I') : Renaming g I' := by
  refine ⟨fun ω => aux_le_lem_2711 h (hg.1 ω), fun ω ω' e => aux_iff_lem_2007.2 fun n hn => ?_⟩
  by_cases hn' : n ∈ I
  · exact aux_iff_lem_2007.1 (hg.2 ω ω' (aux_le_lem_6321 h e)) n hn'
  · rw [aux_sym_8342.1 (hg.1 ω) n hn', aux_sym_8342.1 (hg.1 ω') n hn', aux_iff_lem_2007.1 e n hn]

omit [DecidableEq N] in
theorem aux_iff_lem_1832 {g : Equiv.Perm (auxDef_77 N)} {Y : aux_sym_384 N} {a b : auxDef_77 N} :
    aux_sym_384.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem aux_eq_lem_13466 (g : Equiv.Perm (auxDef_77 N)) (Y : aux_sym_384 N) : aux_sym_384.move g.symm (aux_sym_384.move g Y) = Y := by
  ext a b
  rw [aux_iff_lem_1832, aux_iff_lem_1832, Equiv.symm_symm, g.symm_apply_apply, g.symm_apply_apply]

omit [DecidableEq N] in
theorem aux_mono_lem_44 (g : Equiv.Perm (auxDef_77 N)) : Monotone (aux_sym_384.move g) := fun _ _ h _ _ e => h e

def auxDef_9082 (g : Equiv.Perm (auxDef_77 N)) : aux_sym_384 N ≃o aux_sym_384 N :=
  Equiv.toOrderIso ⟨aux_sym_384.move g, aux_sym_384.move g.symm, aux_eq_lem_13466 g, aux_eq_lem_13466 g.symm⟩
    (aux_mono_lem_44 g) (aux_mono_lem_44 g.symm)

omit [DecidableEq N] in
theorem aux_eq_lem_5796 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    auxDef_9082 g (aux_sym_3124 I) = aux_sym_3124 I := by
  ext a b
  exact ⟨fun e => by simpa using hg.2 _ _ e, fun e => hg'.2 a b e⟩

omit [DecidableEq N] in
theorem aux_eq_lem_12130 {g : Equiv.Perm (auxDef_77 N)} (hg' : Renaming g.symm I) : auxDef_9082 g (aux_sym_90 I) = aux_sym_90 I := by
  ext a b
  exact ⟨fun e => (aux_sym_90 I).trans ((aux_sym_90 I).symm (hg'.1 a)) ((aux_sym_90 I).trans e (hg'.1 b)),
    fun e => (aux_sym_90 I).trans (hg'.1 a) ((aux_sym_90 I).trans e ((aux_sym_90 I).symm (hg'.1 b)))⟩

omit [DecidableEq N] in
theorem aux_lem_29760 {x : aux_sym_1917 N} (hx : x.AuxNs6217 I) {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).AuxNs6217 I where
  mono := (auxDef_9082 g).monotone.comp hx.mono
  finite := by
    have := hx.finite.image (auxDef_9082 g)
    rwa [← Set.range_comp] at this
  left t := by
    obtain ⟨ε, hε, h⟩ := hx.left t
    exact ⟨ε, hε, fun s hs => congrArg (aux_sym_384.move g) (h s hs)⟩
  low := hx.low.imp fun _ h => (congrArg (auxDef_9082 g) h).trans (auxDef_9082 g).map_bot
  high := hx.high.imp fun _ h => (congrArg (auxDef_9082 g) h).trans (auxDef_9082 g).map_top
  pos t ht := (aux_eq_lem_5796 hg hg').ge.trans ((auxDef_9082 g).monotone (hx.pos t ht))
  neg t ht := by
    have := congrArg (auxDef_9082 g) (hx.neg t ht)
    rwa [aux_sym_1917.aux_decl_158, map_inf, map_sup, aux_eq_lem_5796 hg hg', aux_eq_lem_12130 hg'] at this

theorem aux_lem_28787 {x : aux_sym_1917 N} (hx : x.AuxNs392) {g : Equiv.Perm (auxDef_77 N)} (hg : AuxNs4763 g)
    (hg' : AuxNs4763 g.symm) : (x.move g).AuxNs392 := by
  obtain ⟨I, hx⟩ := hx
  obtain ⟨J, hg⟩ := hg
  obtain ⟨J', hg'⟩ := hg'
  refine ⟨I ∪ J ∪ J', aux_lem_29760 (aux_lem_14577 hx ?_) (aux_lem_29551 hg ?_) (aux_lem_29551 hg' ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem finset_eq_lem_9 : aux_sym_3124 (∅ : Finset N) = ⊤ := top_le_iff.1 fun _ _ _ => aux_iff_lem_2007.2 (by simp)

omit [DecidableEq N] in
theorem finset_eq_lem_56 : aux_sym_90 (∅ : Finset N) = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n => aux_sym_8342.1 e n (by simp)

omit [DecidableEq N] in
theorem aux_sym_24 (t : ℝ) : (aux_sym_1917.aux_sym_256 : aux_sym_1917 N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [aux_sym_1917.aux_sym_256, aux_sym_1917.F]

omit [DecidableEq N] in
theorem aux_lem_14245 : (aux_sym_1917.aux_sym_256 : aux_sym_1917 N).AuxNs6217 ∅ where
  mono s t h := by
    rw [aux_sym_24, aux_sym_24]
    split_ifs with hs ht ht
    exacts [le_rfl, bot_le, absurd (h.trans ht) hs, le_rfl]
  finite := (Set.toFinite {⊥, ⊤}).subset (by rintro _ ⟨t, rfl⟩; rw [aux_sym_24]; split_ifs <;> simp)
  left t := by
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [aux_sym_24, aux_sym_24, ite_eq_left ht, ite_eq_left (hs.2.trans ht)]⟩
    · exact ⟨t, ht, fun s hs => by
        rw [aux_sym_24, aux_sym_24, ite_eq_right ht.not_ge, ite_eq_right (by simpa using hs.1)]⟩
  low := ⟨0, by simp [aux_sym_24]⟩
  high := ⟨1, by simp [aux_sym_24]⟩
  pos t ht := by rw [aux_sym_384.aux_sym_7508, aux_sym_24, ite_eq_right ht.not_ge]; exact le_top
  neg t ht := by rw [finset_eq_lem_56, aux_sym_24, ite_eq_left ht, inf_bot_eq]

end AuxNs2836
end aux_sym_4249
