module
public import Proofs.Measure.MeasureSubgroupFilter6

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249

def auxDef_11330 (g : Equiv.Perm (auxDef_77 aux_sym_247)) (ω : auxDef_77 aux_sym_247) : auxDef_77 aux_sym_247 := fun n =>
  if (Nat.unpair n.2).1 = 0 then (g (aux_sym_247.aux_sym_81 0 ω) (n.1, (Nat.unpair n.2).2) : Fin (n.1 + 2))
  else (ω n : Fin (n.1 + 2))

theorem aux_eq_lem_6270 (ω : auxDef_77 aux_sym_247) {n n' : aux_sym_247} (h : n = n') : (ω n : ℕ) = (ω n' : ℕ) := by
  subst h; rfl

theorem aux_eq_lem_9115 (m : aux_sym_247) : Nat.unpair (aux_sym_247.aux_sym_240 0 m).2 = (0, m.2) := Nat.unpair_pair 0 m.2

theorem aux_eq_lem_15358 {n : aux_sym_247} (h : (Nat.unpair n.2).1 = 0) : aux_sym_247.aux_sym_240 0 (n.1, (Nat.unpair n.2).2) = n := by
  have h2 : Nat.pair 0 (Nat.unpair n.2).2 = n.2 := by
    rw [← h]; exact Nat.pair_unpair n.2
  show ((n.1, Nat.pair 0 (Nat.unpair n.2).2) : ℕ × ℕ) = n
  rw [h2]
  rfl

theorem aux_eq_lem_7235 (g : Equiv.Perm (auxDef_77 aux_sym_247)) (ω : auxDef_77 aux_sym_247) : aux_sym_247.aux_sym_81 0 (auxDef_11330 g ω) = g (aux_sym_247.aux_sym_81 0 ω) := by
  funext m
  apply Fin.ext
  show ((auxDef_11330 g ω (aux_sym_247.aux_sym_240 0 m)) : ℕ) = _
  have h0 : (Nat.unpair (aux_sym_247.aux_sym_240 0 m).2).1 = 0 := by rw [aux_eq_lem_9115]
  unfold auxDef_11330
  rw [if_pos h0]
  exact aux_eq_lem_6270 _ (by rw [aux_eq_lem_9115]; rfl)

theorem aux_eq_lem_5638 (g : Equiv.Perm (auxDef_77 aux_sym_247)) (ω : auxDef_77 aux_sym_247) {n : aux_sym_247} (h : (Nat.unpair n.2).1 ≠ 0) :
    auxDef_11330 g ω n = ω n := by
  unfold auxDef_11330
  rw [if_neg h]

theorem aux_eq_lem_14845 (g : Equiv.Perm (auxDef_77 aux_sym_247)) (ω : auxDef_77 aux_sym_247) {n : aux_sym_247} (h : (Nat.unpair n.2).1 = 0) :
    (auxDef_11330 g ω n : ℕ) = (g (aux_sym_247.aux_sym_81 0 ω) (n.1, (Nat.unpair n.2).2) : ℕ) := by
  have this : ((aux_sym_247.aux_sym_81 0 (auxDef_11330 g ω)) (n.1, (Nat.unpair n.2).2) : ℕ) =
      (g (aux_sym_247.aux_sym_81 0 ω) (n.1, (Nat.unpair n.2).2) : ℕ) := by rw [aux_eq_lem_7235]
  rw [← this]
  exact aux_eq_lem_6270 _ (aux_eq_lem_15358 h).symm

theorem aux_eq_lem_4379 (g : Equiv.Perm (auxDef_77 aux_sym_247)) (ω : auxDef_77 aux_sym_247) (hg : g (aux_sym_247.aux_sym_81 0 ω) = aux_sym_247.aux_sym_81 0 ω) :
    auxDef_11330 g ω = ω := by
  funext n
  by_cases h : (Nat.unpair n.2).1 = 0
  · apply Fin.ext
    rw [aux_eq_lem_14845 g ω h, hg]
    exact aux_eq_lem_6270 _ (aux_eq_lem_15358 h)
  · exact aux_eq_lem_5638 g ω h

theorem aux_eq_lem_14004 (g g' : Equiv.Perm (auxDef_77 aux_sym_247)) (ω : auxDef_77 aux_sym_247) :
    auxDef_11330 g (auxDef_11330 g' ω) = auxDef_11330 (g * g') ω := by
  funext n
  by_cases h : (Nat.unpair n.2).1 = 0
  · apply Fin.ext
    rw [aux_eq_lem_14845 _ _ h, aux_eq_lem_14845 _ _ h, aux_eq_lem_7235]
    rfl
  · rw [aux_eq_lem_5638 _ _ h, aux_eq_lem_5638 _ _ h, aux_eq_lem_5638 _ _ h]

theorem aux_sym_8342 {J : Finset aux_sym_247} {a b : auxDef_77 aux_sym_247} : (aux_sym_90 J) a b ↔ ∀ n, n ∉ J → a n = b n := by
  constructor
  · intro h n hn
    have h' : (fun (ω : auxDef_77 aux_sym_247) (n : {n // n ∉ J}) => ω n) a = (fun ω (n : {n // n ∉ J}) => ω n) b := h
    exact congrFun h' ⟨n, hn⟩
  · intro h
    show (fun (ω : auxDef_77 aux_sym_247) (n : {n // n ∉ J}) => ω n) a = (fun ω (n : {n // n ∉ J}) => ω n) b
    funext ⟨n, hn⟩
    exact h n hn

theorem aux_iff_lem_2007 {J : Finset aux_sym_247} {a b : auxDef_77 aux_sym_247} : (aux_sym_3124 J) a b ↔ ∀ n ∈ J, a n = b n := by
  constructor
  · intro h n hn
    have h' : (fun (ω : auxDef_77 aux_sym_247) (n : J) => ω n) a = (fun ω (n : J) => ω n) b := h
    exact congrFun h' ⟨n, hn⟩
  · intro h
    show (fun (ω : auxDef_77 aux_sym_247) (n : J) => ω n) a = (fun ω (n : J) => ω n) b
    funext ⟨n, hn⟩
    exact h n hn

theorem aux_eq_lem_14960 (g : Equiv.Perm (auxDef_77 aux_sym_247)) (ω : auxDef_77 aux_sym_247) : auxDef_11330 g⁻¹ (auxDef_11330 g ω) = ω := by
  rw [aux_eq_lem_14004]
  apply aux_eq_lem_4379
  rw [inv_mul_cancel]
  rfl

theorem aux_eq_lem_1381 (g : Equiv.Perm (auxDef_77 aux_sym_247)) (ω : auxDef_77 aux_sym_247) : auxDef_11330 g (auxDef_11330 g⁻¹ ω) = ω := by
  rw [aux_eq_lem_14004]
  apply aux_eq_lem_4379
  rw [mul_inv_cancel]
  rfl

def auxDef_2997 (g : Equiv.Perm (auxDef_77 aux_sym_247)) : Equiv.Perm (auxDef_77 aux_sym_247) :=
  ⟨auxDef_11330 g, auxDef_11330 g⁻¹, aux_eq_lem_14960 g, aux_eq_lem_1381 g⟩

theorem aux_eq_lem_12653 : auxDef_2997 1 = 1 := by
  ext ω n
  exact congrArg (fun x : auxDef_77 aux_sym_247 => (x n : ℕ)) (aux_eq_lem_4379 1 ω rfl)

theorem aux_eq_lem_10665 (g g' : Equiv.Perm (auxDef_77 aux_sym_247)) : auxDef_2997 (g * g') = auxDef_2997 g * auxDef_2997 g' := by
  ext ω n
  show (auxDef_11330 (g * g') ω n : ℕ) = (auxDef_11330 g (auxDef_11330 g' ω) n : ℕ)
  by_cases h : (Nat.unpair n.2).1 = 0
  · rw [aux_eq_lem_14845 _ _ h, aux_eq_lem_14845 _ _ h, aux_eq_lem_7235]
    rfl
  · rw [aux_eq_lem_5638 _ _ h, aux_eq_lem_5638 _ _ h, aux_eq_lem_5638 _ _ h]

theorem of_finset_lem_131 {g : Equiv.Perm (auxDef_77 aux_sym_247)} {I : Finset aux_sym_247} (hg : Renaming g I) :
    Renaming (auxDef_2997 g) (I.image (aux_sym_247.aux_sym_240 0)) := by
  refine ⟨fun ω => aux_sym_8342.2 fun n hn => ?_, fun ω ω' hω => aux_iff_lem_2007.2 fun n hn => ?_⟩
  · show auxDef_11330 g ω n = ω n
    by_cases h : (Nat.unpair n.2).1 = 0
    · have hm : (n.1, (Nat.unpair n.2).2) ∉ I := fun hm =>
        hn (Finset.mem_image.2 ⟨_, hm, aux_eq_lem_15358 h⟩)
      apply Fin.ext
      rw [aux_eq_lem_14845 g ω h, aux_sym_8342.1 (hg.1 (aux_sym_247.aux_sym_81 0 ω)) _ hm]
      exact aux_eq_lem_6270 _ (aux_eq_lem_15358 h)
    · exact aux_eq_lem_5638 g ω h
  · show auxDef_11330 g ω n = auxDef_11330 g ω' n
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn
    have h0 : (Nat.unpair (aux_sym_247.aux_sym_240 0 m).2).1 = 0 := by rw [aux_eq_lem_9115]
    have hres : (aux_sym_3124 I) (aux_sym_247.aux_sym_81 0 ω) (aux_sym_247.aux_sym_81 0 ω') :=
      aux_iff_lem_2007.2 fun m' hm' => aux_iff_lem_2007.1 hω _ (Finset.mem_image_of_mem _ hm')
    have hgm := aux_iff_lem_2007.1 (hg.2 _ _ hres)
    apply Fin.ext
    rw [aux_eq_lem_14845 g ω h0, aux_eq_lem_14845 g ω' h0]
    have hmm : ((aux_sym_247.aux_sym_240 0 m).1, (Nat.unpair (aux_sym_247.aux_sym_240 0 m).2).2) = m := by rw [aux_eq_lem_9115]; rfl
    rw [aux_eq_lem_6270 _ hmm, aux_eq_lem_6270 _ hmm, hgm m hm]

theorem aux_lem_20434 (g : aux_sym_4202 aux_sym_247) : AuxNs4763 (auxDef_2997 g.1) := by
  obtain ⟨I, hI⟩ := g.2
  exact ⟨_, of_finset_lem_131 hI⟩

def aux_sym_240 : aux_sym_4202 aux_sym_247 →* aux_sym_4202 aux_sym_247 where
  toFun g := ⟨auxDef_2997 g.1, aux_lem_20434 g⟩
  map_one' := Subtype.ext aux_eq_lem_12653
  map_mul' g g' := Subtype.ext (aux_eq_lem_10665 g.1 g'.1)

theorem aux_eq_lem_12252 (g : aux_sym_4202 aux_sym_247) (ω : auxDef_77 aux_sym_247) (m : aux_sym_247) :
    ((aux_sym_240 g).1 ω (aux_sym_247.aux_sym_240 0 m) : ℕ) = (g.1 (aux_sym_247.aux_sym_81 0 ω) m : ℕ) := by
  have := congrArg (fun x : auxDef_77 aux_sym_247 => (x m : ℕ)) (aux_eq_lem_7235 g.1 ω)
  exact this

theorem aux_eq_lem_2729 (g : aux_sym_4202 aux_sym_247) (ω : auxDef_77 aux_sym_247) {n : aux_sym_247} (hn : ∀ m, aux_sym_247.aux_sym_240 0 m ≠ n) :
    (aux_sym_240 g).1 ω n = ω n := by
  have h : (Nat.unpair n.2).1 ≠ 0 := fun h => hn _ (aux_eq_lem_15358 h)
  exact aux_eq_lem_5638 g.1 ω h

theorem eq_of_finset_lem_267 {I : Finset aux_sym_247} {g : aux_sym_4202 aux_sym_247} (hg : Renaming g.1 I) (σ : Equiv.Perm aux_sym_247) (s : aux_sym_4202 aux_sym_247)
    (hs : ∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), (s.1 ω (σ n) : ℕ) = ω n) (hσ : ∀ n ∈ I, σ n = aux_sym_247.aux_sym_240 0 n) :
    s * g * s⁻¹ = aux_sym_240 g := by
  have hsi : ∀ (ω : auxDef_77 aux_sym_247) (n : aux_sym_247), ((s.1⁻¹ ω) n : ℕ) = (ω (σ n) : ℕ) := by
    intro ω n
    have := hs (s.1⁻¹ ω) n
    rw [show s.1 (s.1⁻¹ ω) = ω from Equiv.apply_symm_apply s.1 ω] at this
    exact this.symm
  apply Subtype.ext
  ext ω n
  show (s.1 (g.1 (s.1⁻¹ ω)) n : ℕ) = (auxDef_11330 g.1 ω n : ℕ)
  have hL : (s.1 (g.1 (s.1⁻¹ ω)) n : ℕ) = (g.1 (s.1⁻¹ ω) (σ.symm n) : ℕ) := by
    have := hs (g.1 (s.1⁻¹ ω)) (σ.symm n)
    rw [Equiv.apply_symm_apply] at this
    exact this
  rw [hL]
  by_cases hI : σ.symm n ∈ I
  ·
    have hn : aux_sym_247.aux_sym_240 0 (σ.symm n) = n := by rw [← hσ _ hI, Equiv.apply_symm_apply]
    have h0 : (Nat.unpair n.2).1 = 0 := by rw [← hn, aux_eq_lem_9115]
    have h_step_20624 : (aux_sym_3124 I) (s.1⁻¹ ω) (aux_sym_247.aux_sym_81 0 ω) := aux_iff_lem_2007.2 fun m hm => by
      apply Fin.ext
      rw [hsi, hσ m hm]
      rfl
    have hg' := aux_iff_lem_2007.1 (hg.2 _ _ h_step_20624) _ hI
    rw [hg', aux_eq_lem_14845 g.1 ω h0]
    exact aux_eq_lem_6270 _ (aux_sym_247.aux_lem_20930 (hn.trans (aux_eq_lem_15358 h0).symm)).2
  ·
    rw [aux_sym_8342.1 (hg.1 (s.1⁻¹ ω)) _ hI, hsi, Equiv.apply_symm_apply]
    by_cases h0 : (Nat.unpair n.2).1 = 0
    · have hm : (n.1, (Nat.unpair n.2).2) ∉ I := by
        intro hm
        apply hI
        have : σ.symm n = (n.1, (Nat.unpair n.2).2) :=
          (Equiv.symm_apply_eq σ).2 (by rw [hσ _ hm, aux_eq_lem_15358 h0])
        rw [this]; exact hm
      rw [aux_eq_lem_14845 g.1 ω h0, aux_sym_8342.1 (hg.1 (aux_sym_247.aux_sym_81 0 ω)) _ hm]
      exact aux_eq_lem_6270 _ (aux_eq_lem_15358 h0).symm
    · rw [aux_eq_lem_5638 g.1 ω h0]

def AuxNs3832 (I : Finset aux_sym_247) : Prop := ∀ n ∈ I, ∀ m, aux_sym_247.aux_sym_240 0 m ≠ n

end aux_sym_10207.AuxNs1824
