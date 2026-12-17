module

public import Proofs.Matrix.MatrixTendstoNhds3
public import Proofs.Finset.FinsetIff

@[expose] public section

noncomputable section
namespace aux_sym_4249.AuxNs65

theorem aux_lem_32080 {N : Type} [AuxClass N] [DecidableEq N] {g : Equiv.Perm (auxDef_77 N)} {I : Finset N}
    (hg : Renaming g I) : Renaming g.symm I := by
  have h1 : ∀ ω, aux_sym_90 I (g.symm ω) ω := fun ω => (aux_sym_90 I).symm (by simpa using hg.1 (g.symm ω))
  refine ⟨h1, fun ω ω' e => ?_⟩
  let η : auxDef_77 N := fun n => if n ∈ I then g.symm ω' n else g.symm ω n
  have hη : aux_sym_3124 I η (g.symm ω') := AuxNs2836.aux_iff_lem_2007.2 fun n hn => ite_eq_left hn
  have hg' : g η = ω := funext fun n => by
    by_cases hn : n ∈ I
    · have := AuxNs2836.aux_iff_lem_2007.1 (hg.2 _ _ hη) n hn
      rw [this, g.apply_symm_apply]
      exact (AuxNs2836.aux_iff_lem_2007.1 e n hn).symm
    · rw [AuxNs2836.aux_sym_8342.1 (hg.1 η) n hn, ← AuxNs2836.aux_sym_8342.1 (h1 ω) n hn]
      exact ite_eq_right hn
  rwa [← hg', g.symm_apply_apply]

variable {I : Finset auxDef_9505} {E : Finset ℝ}

theorem aux_lem_15804 {x : aux_sym_1917 auxDef_9505} (hx : aux_sym_141 I E x) {g : Equiv.Perm (auxDef_77 auxDef_9505)} (hg : Renaming g I) :
    aux_sym_141 I E (x.move g) := by
  have h := AuxNs2836.aux_lem_29760 hx.2.1 hg (aux_lem_32080 hg)
  refine ⟨⟨⟨I, h⟩, fun t ht => ?_⟩, h, hx.2.2.1, fun s t hs hst he => ?_⟩
  · rw [aux_sym_1917.move, hx.1.2 t ht]
    exact (AuxNs2836.auxDef_9082 g).map_bot
  · rw [aux_sym_1917.move, aux_sym_1917.move, hx.2.2.2 s t hs hst he]

theorem aux_lem_18312 {x x' : aux_sym_1917 auxDef_9505} (hx : aux_sym_141 I E x) (hx' : aux_sym_141 I E x') : aux_sym_141 I E (x.add x') := by
  have neg : ∀ t ≤ 0, x.add x' t = ⊥ := fun t ht => by simp [aux_sym_1917.add, ht, hx.1.2 t ht, hx'.1.2 t ht]
  have pos : ∀ t, 0 < t → x.add x' t = x t ⊓ x' t := fun t ht => ite_eq_right ht.not_ge
  have h : (x.add x').AuxNs6217 I :=
    { mono := fun s t hst => by
        rcases le_or_gt s 0 with hs | hs
        · rw [neg s hs]; exact bot_le
        · rw [pos s hs, pos t (hs.trans_le hst)]
          exact inf_le_inf (hx.2.1.mono hst) (hx'.2.1.mono hst)
      finite := ((hx.2.1.finite.image2 (· ⊓ ·) hx'.2.1.finite).insert ⊥).subset (by
        rintro _ ⟨t, rfl⟩
        rcases le_or_gt t 0 with ht | ht
        · exact Or.inl (neg t ht)
        · exact Or.inr ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, (pos t ht).symm⟩)
      left := fun t => by
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨1, one_pos, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        obtain ⟨a, ha, h⟩ := hx.2.1.left t
        obtain ⟨b, hb, h'⟩ := hx'.2.1.left t
        refine ⟨min t (min a b), by positivity, fun s hs => ?_⟩
        have m1 := min_le_left t (min a b)
        have aux_sym_1112 := (min_le_right t (min a b)).trans (min_le_left a b)
        have aux_sym_9946 := (min_le_right t (min a b)).trans (min_le_right a b)
        rw [pos s (by linarith [hs.1]), pos t ht, h s ⟨by linarith [hs.1], hs.2⟩, h' s ⟨by linarith [hs.1], hs.2⟩]
      low := ⟨0, neg 0 le_rfl⟩
      high := by
        obtain ⟨a, ha⟩ := hx.2.1.high
        obtain ⟨b, hb⟩ := hx'.2.1.high
        refine ⟨max 1 (max a b), ?_⟩
        rw [pos _ (one_pos.trans_le (le_max_left ..)), inf_eq_top_iff]
        exact ⟨top_le_iff.1 (ha ▸ hx.2.1.mono ((le_max_left a b).trans (le_max_right ..))),
          top_le_iff.1 (hb ▸ hx'.2.1.mono ((le_max_right a b).trans (le_max_right ..)))⟩
      pos := fun t ht => by
        rw [pos t ht]
        exact le_inf (hx.2.1.pos t ht) (hx'.2.1.pos t ht)
      neg := fun t ht => by
        have := hx.2.1.neg t ht
        rw [aux_sym_1917.aux_decl_158, hx.1.2 t ht] at this
        rwa [aux_sym_1917.aux_decl_158, neg t ht] }
  refine ⟨⟨⟨I, h⟩, neg⟩, h, hx.2.2.1, fun s t hs hst he => ?_⟩
  rw [pos s hs, pos t (hs.trans_le hst), hx.2.2.2 s t hs hst he, hx'.2.2.2 s t hs hst he]

end aux_sym_4249.AuxNs65
