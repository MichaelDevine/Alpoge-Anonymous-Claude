import Proofs.MatrixLinear.MatrixLinearNs2438CoreArithmeticNe

namespace Arithmetic2.CoreArithmeticNs50
open ArtinGaloisNs1868.V IsLocalRing MatrixLinearNs2438

theorem combinatorics_graph_exists_lem_448 (h : CoreArithmeticStruct72) : MatrixLinearFieldNs2 := by
  classical
  intro K L _ _ _ _ _ _ W hW f m Q ν matrix_linear_mem_of_mvpoly_poly_lem_134 deriv_norm_integral_le_lem
  obtain ⟨V₀, h₀, wt⟩ : ∃ V₀ ∈ tot_deg_sum_prod_exists_lem W f, 2 * V₀.g - 2 + ν.mvpolyPolyDef_276 V₀ ≤ 0 := by
    by_contra! c
    exact deriv_norm_integral_le_lem c
  have two := (h.exact K L W hW f m Q ν).2.1
  have fin := (h.closure K L W hW f ν.tr).1
  have card_le_of_mvpoly_poly_lem_20 := ν.count
  set A := ν.N.filter fun b => b.1 = V₀ with hA
  set M := Finset.univ.filter fun j => (ν.core_arithmetic_eq_lem_14220 j).1 = V₀ with hM
  have polynomial_rings_le_lem_1280 : ∀ b, b ∈ A ↔ b ∈ ν.N ∧ b.1 = V₀ := fun b => Finset.mem_filter
  have mM : ∀ j, j ∈ M ↔ (ν.core_arithmetic_eq_lem_14220 j).1 = V₀ := fun j => by simp [hM]
  replace wt : 2 * V₀.g - 2 + (A.card + M.card) ≤ 0 := by convert wt; simp [ArtinGaloisNs3152.mvpolyPolyDef_276, ArtinGaloisNs3152.convexMeasureDef_14, hA, hM]
  obtain ⟨b, b', hb, mb', l, tac_step⟩ : ∃ b b' : MatrixLinearNs118 L W, b.1 = V₀ ∧ b'.1 ∈ tot_deg_sum_prod_exists_lem W f ∧ b.core_arithmetic_eq_lem_236 f = b'.core_arithmetic_eq_lem_236 f ∧
      b'.1 ≠ V₀ := by
    by_contra! c
    have e := h.connected K L W hW f ν.tr {V₀} (by simpa using h₀) ⟨_, rfl⟩ c
    have eA : A = ν.N := Finset.filter_true_of_mem fun b a => e.ge (ν.on b a)
    have core_arithmetic_le_lem_5014 : M = Finset.univ := Finset.filter_true_of_mem fun j _ => e.ge (ν.prop_fld_576 j)
    rw [← e, finsum_mem_singleton] at card_le_of_mvpoly_poly_lem_20
    rw [eA, core_arithmetic_le_lem_5014, Finset.card_univ, Fintype.card_fin] at wt
    omega
  have ne : b ≠ b' := fun e => tac_step (e ▸ hb)
  obtain ⟨bN, only⟩ := two b b' (hb ▸ h₀) mb' l ne
  have bN' := (two b' b mb' (hb ▸ h₀) l.symm ne.symm).1
  have mvpoly_poly_card_le_lem_30 := (polynomial_rings_le_lem_1280 b).2 ⟨bN, hb⟩
  have pos := Finset.card_pos.2 ⟨b, mvpoly_poly_card_le_lem_30⟩
  have g₀ : V₀.g = 0 := by
    have : 0 ≤ V₀.g := Int.natCast_nonneg _
    omega
  have self : ∀ c ∈ ν.N, ∀ c' ∈ ν.N, c.1 = V₀ → c'.1 = V₀ → c.core_arithmetic_eq_lem_236 f = c'.core_arithmetic_eq_lem_236 f → c = c' := fun c a c' a' p p' q => by
    by_contra n
    have key : ∀ d ∈ ν.N, d.1 = V₀ → b.core_arithmetic_eq_lem_236 f = d.core_arithmetic_eq_lem_236 f → d = b := fun d x y z =>
      (only d (ν.on d x) z).resolve_right fun e => tac_step (e ▸ y)
    have : 2 < A.card := Finset.two_lt_card.2 ⟨b, mvpoly_poly_card_le_lem_30, c, (polynomial_rings_le_lem_1280 _).2 ⟨a, p⟩, c', (polynomial_rings_le_lem_1280 _).2 ⟨a', p'⟩,
      fun e => n (e.symm.trans (key c' a' p' (by rw [e]; exact q)).symm),
      fun e => n ((key c a p (by rw [e]; exact q.symm)).trans e), n⟩
    omega
  obtain ⟨x, tr, artinGaloisDef_132, keep, cen, one⟩ := norm_exists_of_finrank_lem h hW ν h₀ mb' tac_step g₀ self
  have IsMatrixLinearLePred76 : ∀ V, V ∈ tot_deg_sum_prod_exists_lem W x ↔ V ∈ tot_deg_sum_prod_exists_lem W f ∧ V ≠ V₀ := fun V => by rw [artinGaloisDef_132]; rfl
  have sum : ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W f, (2 * V.g - 2) = -2 + ∑ᶠ V ∈ tot_deg_sum_prod_exists_lem W x, (2 * V.g - 2) := by
    rw [artinGaloisDef_132]
    conv_lhs => rw [← Set.insert_eq_of_mem h₀, ← Set.insert_sdiff_singleton]
    rw [finsum_mem_insert _ (by simp) (fin.subset Set.sdiff_subset), g₀]; rfl
  refine ⟨x, ?_, artinGaloisDef_132 ▸ Set.ncard_sdiff_singleton_lt_of_mem h₀ fin⟩
  by_cases one' : A.card ≤ 1
  · have core_arithmetic_mem_lem_1174 : ∀ c ∈ ν.N, c.1 = V₀ → c = b := fun c a p => Finset.card_le_one.1 one' _ ((polynomial_rings_le_lem_1280 _).2 ⟨a, p⟩) _ mvpoly_poly_card_le_lem_30
    have IsArtinGaloisEventuallyPred10 := Finset.card_le_one.1 (show M.card ≤ 1 by omega)
    have core_arithmetic_mem_lem_184 : ∀ c, c ∈ ν.N \ {b, b'} ↔ c ∈ ν.N ∧ ¬ (c = b ∨ c = b') := fun c => by simp
    refine ⟨⟨ν.N \ {b, b'}, fun j => if (ν.core_arithmetic_eq_lem_14220 j).1 = V₀ then b' else ν.core_arithmetic_eq_lem_14220 j, tr, fun c a => ?_, fun j => ?_,
      fun c a => ?_, fun j a => ?_, fun i j e => ?_, fun j => ?_, ?_⟩⟩
    · obtain ⟨a, a'⟩ := (core_arithmetic_mem_lem_184 c).1 a
      exact (IsMatrixLinearLePred76 _).2 ⟨ν.on c a, fun p => a' (.inl (core_arithmetic_mem_lem_1174 c a p))⟩
    · split_ifs with p
      · exact (IsMatrixLinearLePred76 _).2 ⟨mb', tac_step⟩
      · exact (IsMatrixLinearLePred76 _).2 ⟨ν.prop_fld_576 j, p⟩
    · obtain ⟨a, a'⟩ := (core_arithmetic_mem_lem_184 c).1 a
      obtain ⟨c', p, q, r⟩ := ν.pair c a
      refine ⟨c', (core_arithmetic_mem_lem_184 _).2 ⟨p, fun o => a' (only c (ν.on c a) ?_)⟩, q, keep _ _ r⟩
      rcases o with rfl | rfl
      exacts [r, l.trans r]
    · obtain ⟨a, a'⟩ := (core_arithmetic_mem_lem_184 _).1 a
      split_ifs at a a' with p
      exacts [a' (.inr rfl), ν.off j a]
    · dsimp only at e
      split_ifs at e with p q q
      exacts [IsArtinGaloisEventuallyPred10 _ ((mM _).2 p) _ ((mM _).2 q), (ν.off j (e ▸ bN')).elim, (ν.off i (e ▸ bN')).elim, ν.inj e]
    · split_ifs with p
      exacts [(keep _ _ l.symm).trans ((one _ _ hb p).trans (cen j)), cen j]
    · have := Finset.le_card_sdiff {b, b'} ν.N
      have := Finset.card_pair ne
      omega
  · have core_arithmetic_mem_lem_184 : ∀ c, c ∈ ν.N \ A ↔ c ∈ ν.N ∧ c.1 ≠ V₀ := fun c => by simp +contextual [polynomial_rings_le_lem_1280]
    have core_arithmetic_le_lem_5014 : M = ∅ := Finset.card_eq_zero.1 (by omega)
    refine ⟨⟨ν.N \ A, ν.core_arithmetic_eq_lem_14220, tr, fun c a => (IsMatrixLinearLePred76 _).2 ⟨ν.on c ((core_arithmetic_mem_lem_184 c).1 a).1, ((core_arithmetic_mem_lem_184 c).1 a).2⟩,
      fun j => (IsMatrixLinearLePred76 _).2 ⟨ν.prop_fld_576 j, fun p => by simpa [core_arithmetic_le_lem_5014] using (mM j).2 p⟩, fun c a => ?_,
      fun j a => ν.off j ((core_arithmetic_mem_lem_184 _).1 a).1, ν.inj, cen, ?_⟩⟩
    · obtain ⟨c', p, q, r⟩ := ν.pair c ((core_arithmetic_mem_lem_184 c).1 a).1
      by_cases o : c'.1 = V₀
      · obtain ⟨d, dA, nd⟩ := Finset.exists_mem_ne (not_le.1 one') c'
        obtain ⟨cont_eq_lem_108, d₀⟩ := (polynomial_rings_le_lem_1280 d).1 dA
        obtain ⟨d', p', q', r'⟩ := ν.pair d cont_eq_lem_108
        exact ⟨d', (core_arithmetic_mem_lem_184 _).2 ⟨p', fun s => q' (self _ p' _ cont_eq_lem_108 s d₀ r')⟩,
          fun e => nd (self _ cont_eq_lem_108 _ p d₀ o (r'.symm.trans (e ▸ r.symm))),
          (keep _ _ r').trans ((one _ _ d₀ o).trans (keep _ _ r))⟩
      · exact ⟨c', (core_arithmetic_mem_lem_184 _).2 ⟨p, o⟩, q, keep _ _ r⟩
    · have := Finset.le_card_sdiff A ν.N
      omega

end Arithmetic2.CoreArithmeticNs50
