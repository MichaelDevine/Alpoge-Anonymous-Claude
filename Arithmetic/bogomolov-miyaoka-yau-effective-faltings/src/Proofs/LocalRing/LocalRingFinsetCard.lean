import Proofs.Submodule.SubmoduleLocalRingExpLe

namespace aux_sym_5167.AuxNs99
open aux_sym_6463.V IsLocalRing SubmoduleLocalRingNs

theorem aux_lem_29159 (h : AuxStruct73) : AuxNs373 := by
  classical
  intro K L _ _ _ _ _ _ W hW f m Q ν aux_sym_7269 aux_sym_1793
  obtain ⟨V₀, h₀, wt⟩ : ∃ V₀ ∈ aux_decl_481 W f, 2 * V₀.g - 2 + ν.aux_sym_2069 V₀ ≤ 0 := by
    by_contra! c
    exact aux_sym_1793 c
  have two := (h.exact K L W hW f m Q ν).2.1
  have fin := (h.closure K L W hW f ν.tr).1
  have aux_sym_4293 := ν.count
  set A := ν.N.filter fun b => b.1 = V₀ with hA
  set M := Finset.univ.filter fun j => (ν.aux_sym_6215 j).1 = V₀ with hM
  have aux_sym_7235 : ∀ b, b ∈ A ↔ b ∈ ν.N ∧ b.1 = V₀ := fun b => Finset.mem_filter
  have mM : ∀ j, j ∈ M ↔ (ν.aux_sym_6215 j).1 = V₀ := fun j => by simp [hM]
  replace wt : 2 * V₀.g - 2 + (A.card + M.card) ≤ 0 := by convert wt; simp [AuxNs6813.aux_sym_2069, AuxNs6813.aux_decl_114, hA, hM]
  obtain ⟨b, b', hb, mb', l, h_step_654⟩ : ∃ b b' : AuxNs364 L W, b.1 = V₀ ∧ b'.1 ∈ aux_decl_481 W f ∧ b.aux_decl_367 f = b'.aux_decl_367 f ∧
      b'.1 ≠ V₀ := by
    by_contra! c
    have e := h.connected K L W hW f ν.tr {V₀} (by simpa using h₀) ⟨_, rfl⟩ c
    have eA : A = ν.N := Finset.filter_true_of_mem fun b a => e.ge (ν.on b a)
    have aux_sym_8077 : M = Finset.univ := Finset.filter_true_of_mem fun j _ => e.ge (ν.fld_797 j)
    rw [← e, finsum_mem_singleton] at aux_sym_4293
    rw [eA, aux_sym_8077, Finset.card_univ, Fintype.card_fin] at wt
    omega
  have ne : b ≠ b' := fun e => h_step_654 (e ▸ hb)
  obtain ⟨bN, only⟩ := two b b' (hb ▸ h₀) mb' l ne
  have bN' := (two b' b mb' (hb ▸ h₀) l.symm ne.symm).1
  have aux_sym_5053 := (aux_sym_7235 b).2 ⟨bN, hb⟩
  have pos := Finset.card_pos.2 ⟨b, aux_sym_5053⟩
  have g₀ : V₀.g = 0 := by
    have : 0 ≤ V₀.g := Int.natCast_nonneg _
    omega
  have self : ∀ c ∈ ν.N, ∀ c' ∈ ν.N, c.1 = V₀ → c'.1 = V₀ → c.aux_decl_367 f = c'.aux_decl_367 f → c = c' := fun c a c' a' p p' q => by
    by_contra n
    have key : ∀ d ∈ ν.N, d.1 = V₀ → b.aux_decl_367 f = d.aux_decl_367 f → d = b := fun d x y z =>
      (only d (ν.on d x) z).resolve_right fun e => h_step_654 (e ▸ y)
    have : 2 < A.card := Finset.two_lt_card.2 ⟨b, aux_sym_5053, c, (aux_sym_7235 _).2 ⟨a, p⟩, c', (aux_sym_7235 _).2 ⟨a', p'⟩,
      fun e => n (e.symm.trans (key c' a' p' (by rw [e]; exact q)).symm),
      fun e => n ((key c a p (by rw [e]; exact q.symm)).trans e), n⟩
    omega
  obtain ⟨x, tr, aux_sym_822, keep, aux_sym_5619, one⟩ := aux_lem_20688 h hW ν h₀ mb' h_step_654 g₀ self
  have aux_sym_4537 : ∀ V, V ∈ aux_decl_481 W x ↔ V ∈ aux_decl_481 W f ∧ V ≠ V₀ := fun V => by rw [aux_sym_822]; rfl
  have sum : ∑ᶠ V ∈ aux_decl_481 W f, (2 * V.g - 2) = -2 + ∑ᶠ V ∈ aux_decl_481 W x, (2 * V.g - 2) := by
    rw [aux_sym_822]
    conv_lhs => rw [← Set.insert_eq_of_mem h₀, ← Set.insert_sdiff_singleton]
    rw [finsum_mem_insert _ (by simp) (fin.subset Set.sdiff_subset), g₀]; rfl
  refine ⟨x, ?_, aux_sym_822 ▸ Set.ncard_sdiff_singleton_lt_of_mem h₀ fin⟩
  by_cases one' : A.card ≤ 1
  · have aux_sym_9707 : ∀ c ∈ ν.N, c.1 = V₀ → c = b := fun c a p => Finset.card_le_one.1 one' _ ((aux_sym_7235 _).2 ⟨a, p⟩) _ aux_sym_5053
    have aux_sym_3999 := Finset.card_le_one.1 (show M.card ≤ 1 by omega)
    have aux_sym_1412 : ∀ c, c ∈ ν.N \ {b, b'} ↔ c ∈ ν.N ∧ ¬ (c = b ∨ c = b') := fun c => by simp
    refine ⟨⟨ν.N \ {b, b'}, fun j => if (ν.aux_sym_6215 j).1 = V₀ then b' else ν.aux_sym_6215 j, tr, fun c a => ?_, fun j => ?_,
      fun c a => ?_, fun j a => ?_, fun i j e => ?_, fun j => ?_, ?_⟩⟩
    · obtain ⟨a, a'⟩ := (aux_sym_1412 c).1 a
      exact (aux_sym_4537 _).2 ⟨ν.on c a, fun p => a' (.inl (aux_sym_9707 c a p))⟩
    · split_ifs with p
      · exact (aux_sym_4537 _).2 ⟨mb', h_step_654⟩
      · exact (aux_sym_4537 _).2 ⟨ν.fld_797 j, p⟩
    · obtain ⟨a, a'⟩ := (aux_sym_1412 c).1 a
      obtain ⟨c', p, q, r⟩ := ν.pair c a
      refine ⟨c', (aux_sym_1412 _).2 ⟨p, fun o => a' (only c (ν.on c a) ?_)⟩, q, keep _ _ r⟩
      rcases o with rfl | rfl
      exacts [r, l.trans r]
    · obtain ⟨a, a'⟩ := (aux_sym_1412 _).1 a
      split_ifs at a a' with p
      exacts [a' (.inr rfl), ν.off j a]
    · dsimp only at e
      split_ifs at e with p q q
      exacts [aux_sym_3999 _ ((mM _).2 p) _ ((mM _).2 q), (ν.off j (e ▸ bN')).elim, (ν.off i (e ▸ bN')).elim, ν.inj e]
    · split_ifs with p
      exacts [(keep _ _ l.symm).trans ((one _ _ hb p).trans (aux_sym_5619 j)), aux_sym_5619 j]
    · have := Finset.le_card_sdiff {b, b'} ν.N
      have := Finset.card_pair ne
      omega
  · have aux_sym_1412 : ∀ c, c ∈ ν.N \ A ↔ c ∈ ν.N ∧ c.1 ≠ V₀ := fun c => by simp +contextual [aux_sym_7235]
    have aux_sym_8077 : M = ∅ := Finset.card_eq_zero.1 (by omega)
    refine ⟨⟨ν.N \ A, ν.aux_sym_6215, tr, fun c a => (aux_sym_4537 _).2 ⟨ν.on c ((aux_sym_1412 c).1 a).1, ((aux_sym_1412 c).1 a).2⟩,
      fun j => (aux_sym_4537 _).2 ⟨ν.fld_797 j, fun p => by simpa [aux_sym_8077] using (mM j).2 p⟩, fun c a => ?_,
      fun j a => ν.off j ((aux_sym_1412 _).1 a).1, ν.inj, aux_sym_5619, ?_⟩⟩
    · obtain ⟨c', p, q, r⟩ := ν.pair c ((aux_sym_1412 c).1 a).1
      by_cases o : c'.1 = V₀
      · obtain ⟨d, dA, nd⟩ := Finset.exists_mem_ne (not_le.1 one') c'
        obtain ⟨aux_sym_2809, d₀⟩ := (aux_sym_7235 d).1 dA
        obtain ⟨d', p', q', r'⟩ := ν.pair d aux_sym_2809
        exact ⟨d', (aux_sym_1412 _).2 ⟨p', fun s => q' (self _ p' _ aux_sym_2809 s d₀ r')⟩,
          fun e => nd (self _ aux_sym_2809 _ p d₀ o (r'.symm.trans (e ▸ r.symm))),
          (keep _ _ r').trans ((one _ _ d₀ o).trans (keep _ _ r))⟩
      · exact ⟨c', (aux_sym_1412 _).2 ⟨p, o⟩, q, keep _ _ r⟩
    · have := Finset.le_card_sdiff A ν.N
      omega

end aux_sym_5167.AuxNs99
