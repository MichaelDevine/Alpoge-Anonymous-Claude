module

public import Proofs.Measure.MeasureIntegralMatrix4

@[expose] public section

noncomputable section
namespace aux_sym_4249
namespace AuxNs2836
variable {N : Type} [AuxClass N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem aux_iff_lem_2007 {ω ω' : auxDef_77 N} : aux_sym_3124 I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem aux_sym_8342 {ω ω' : auxDef_77 N} : aux_sym_90 I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  funext_iff.trans Subtype.forall

omit [DecidableEq N] in
theorem aux_le_lem_6321 (h : I ⊆ I') : aux_sym_3124 I' ≤ aux_sym_3124 I :=
  fun _ _ hw => aux_iff_lem_2007.2 fun n hn => aux_iff_lem_2007.1 hw n (h hn)

omit [DecidableEq N] in
theorem aux_le_lem_2711 (h : I ⊆ I') : aux_sym_90 I ≤ aux_sym_90 I' :=
  fun _ _ hw => aux_sym_8342.2 fun n hn => aux_sym_8342.1 hw n fun hI => hn (h hI)

theorem aux_le_lem_240 : aux_sym_90 I ≤ aux_sym_3124 (I' \ I) :=
  fun _ _ hw => aux_iff_lem_2007.2 fun n hn => aux_sym_8342.1 hw n (Finset.mem_sdiff.1 hn).2

theorem aux_le_lem_9217 : aux_sym_3124 (I' \ I) ⊓ aux_sym_90 I' ≤ aux_sym_90 I := fun _ _ hw =>
  aux_sym_8342.2 fun n hn => if hn' : n ∈ I' then aux_iff_lem_2007.1 hw.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
    else aux_sym_8342.1 hw.2 n hn'

theorem aux_lem_14577 {x : aux_sym_1917 N} (hx : x.AuxNs6217 I) (h : I ⊆ I') : x.AuxNs6217 I' :=
  { hx with
    pos t ht := (aux_le_lem_6321 h).trans (hx.pos t ht)
    neg t ht := by
      have e := hx.neg t ht
      have hoff : x t ≤ aux_sym_90 I := e.trans_le inf_le_right
      refine le_antisymm (le_inf le_sup_left (hoff.trans (aux_le_lem_2711 h)))
        ((le_inf ?_ ?_).trans_eq e.symm)
      · exact inf_le_left.trans (sup_le_sup_left (aux_le_lem_6321 h) _)
      · exact (inf_le_inf_right _ (sup_le (hoff.trans aux_le_lem_240)
          (aux_le_lem_6321 Finset.sdiff_subset))).trans aux_le_lem_9217 }

omit [DecidableEq N] in
theorem aux_lem_29551 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (h : I ⊆ I') :
    Renaming g I' :=
  ⟨fun ω => aux_le_lem_2711 h (hg.1 ω), fun ω ω' hw => aux_iff_lem_2007.2 fun n hn =>
    (em (n ∈ I)).elim (fun hI => aux_iff_lem_2007.1 (hg.2 ω ω' (aux_le_lem_6321 h hw)) n hI) fun hI =>
    (aux_sym_8342.1 (hg.1 ω) n hI).trans ((aux_iff_lem_2007.1 hw n hn).trans (aux_sym_8342.1 (hg.1 ω') n hI).symm)⟩

omit [DecidableEq N] in
theorem aux_iff_lem_1832 {g : Equiv.Perm (auxDef_77 N)} {Y : aux_sym_384 N} {a b : auxDef_77 N} :
    aux_sym_384.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem aux_eq_lem_13466 (g : Equiv.Perm (auxDef_77 N)) (Y : aux_sym_384 N) :
    aux_sym_384.move g.symm (aux_sym_384.move g Y) = Y :=
  Setoid.ext fun _ _ => by simp [aux_iff_lem_1832]

omit [DecidableEq N] in
theorem aux_mono_lem_44 (g : Equiv.Perm (auxDef_77 N)) : Monotone (aux_sym_384.move g) :=
  fun _ _ h _ _ hab => h hab

def auxDef_9082 (g : Equiv.Perm (auxDef_77 N)) : aux_sym_384 N ≃o aux_sym_384 N :=
  Equiv.toOrderIso ⟨aux_sym_384.move g, aux_sym_384.move g.symm, aux_eq_lem_13466 g, aux_eq_lem_13466 g.symm⟩
    (aux_mono_lem_44 g) (aux_mono_lem_44 g.symm)

omit [DecidableEq N] in
theorem aux_eq_lem_5796 {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    auxDef_9082 g (aux_sym_3124 I) = aux_sym_3124 I :=
  Setoid.ext fun a b => ⟨fun h => by simpa using hg.2 (g.symm a) (g.symm b) h, hg'.2 a b⟩

omit [DecidableEq N] in
theorem aux_eq_lem_12130 {g : Equiv.Perm (auxDef_77 N)} (hg' : Renaming g.symm I) :
    auxDef_9082 g (aux_sym_90 I) = aux_sym_90 I :=
  Setoid.ext fun a b => ⟨fun h => Eq.trans (hg'.1 a).symm (Eq.trans h (hg'.1 b)),
    fun h => Eq.trans (hg'.1 a) (Eq.trans h (hg'.1 b).symm)⟩

omit [DecidableEq N] in
theorem aux_lem_29760 {x : aux_sym_1917 N} (hx : x.AuxNs6217 I) {g : Equiv.Perm (auxDef_77 N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).AuxNs6217 I where
  mono := (aux_mono_lem_44 g).comp hx.mono
  finite := (hx.finite.image _).subset (Set.range_comp (aux_sym_384.move g) x).le
  left t := (hx.left t).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => congrArg (aux_sym_384.move g) (h s hs)⟩
  low := hx.low.imp fun _ ht => (congrArg (auxDef_9082 g) ht).trans (auxDef_9082 g).map_bot
  high := hx.high.imp fun _ ht => (congrArg (auxDef_9082 g) ht).trans (auxDef_9082 g).map_top
  pos t ht := (aux_eq_lem_5796 hg hg').symm.le.trans ((auxDef_9082 g).monotone (hx.pos t ht))
  neg t ht := by
    have e := congrArg (auxDef_9082 g) (hx.neg t ht)
    simp only [aux_sym_1917.aux_decl_158, OrderIso.map_inf, OrderIso.map_sup, aux_eq_lem_5796 hg hg',
      aux_eq_lem_12130 hg'] at e
    exact e

theorem aux_lem_28787 {x : aux_sym_1917 N} (hx : x.AuxNs392) {g : Equiv.Perm (auxDef_77 N)} (hg : AuxNs4763 g)
    (hg' : AuxNs4763 g.symm) : (x.move g).AuxNs392 := by
  obtain ⟨I, hI⟩ := hx
  obtain ⟨J, aux_sym_5952⟩ := hg
  obtain ⟨K, hK⟩ := hg'
  refine ⟨I ∪ J ∪ K, aux_lem_29760 (aux_lem_14577 hI ?_) (aux_lem_29551 aux_sym_5952 ?_) (aux_lem_29551 hK ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem finset_eq_lem_9 : aux_sym_3124 (∅ : Finset N) = ⊤ :=
  eq_top_iff.2 fun _ _ _ => aux_iff_lem_2007.2 fun n hn => by simp at hn

omit [DecidableEq N] in
theorem finset_eq_lem_56 : aux_sym_90 (∅ : Finset N) = ⊥ :=
  eq_bot_iff.2 fun _ _ h => funext fun n => aux_sym_8342.1 h n (by simp)

omit [DecidableEq N] in
theorem aux_sym_24 (t : ℝ) : (aux_sym_1917.aux_sym_256 : aux_sym_1917 N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [aux_sym_1917.aux_sym_256, aux_sym_1917.F]

omit [DecidableEq N] in
theorem aux_lem_14245 : (aux_sym_1917.aux_sym_256 : aux_sym_1917 N).AuxNs6217 ∅ where
  mono s t hst := by
    rw [aux_sym_24, aux_sym_24]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact le_top | (exfalso; linarith)
  finite := (Set.toFinite ({⊥, ⊤} : Set (aux_sym_384 N))).subset
    (Set.range_subset_iff.2 fun t => by rw [aux_sym_24]; split_ifs <;> simp)
  left t := by
    by_cases ht : t ≤ 0
    · exact ⟨1, one_pos, fun s hs => by simp [aux_sym_24, hs.2.trans ht, ht]⟩
    · exact ⟨t, not_le.1 ht, fun s hs => by simp [aux_sym_24, ht, show ¬s ≤ 0 by linarith [hs.1]]⟩
  low := ⟨0, by simp [aux_sym_24]⟩
  high := ⟨1, by simp [aux_sym_24]⟩
  pos t ht := by simp [aux_sym_384.aux_sym_7508, aux_sym_24, not_le.2 ht]
  neg t ht := by simp [aux_sym_1917.aux_decl_158, aux_sym_24, ht, finset_eq_lem_56]

end AuxNs2836
end aux_sym_4249
