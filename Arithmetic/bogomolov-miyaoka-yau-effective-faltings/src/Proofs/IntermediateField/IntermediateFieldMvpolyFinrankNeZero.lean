import Proofs.IntermediateField.IntermediateFieldMvpolyPoly111
noncomputable section
namespace aux_sym_5167.aux_sym_7037.AuxNs2059
open MvPolynomial IntermediateField AuxNs6291

theorem mvpoly_complex_ne_zero_lem_25 (c : ℂ) : (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![c + 1, 0]) h
  simp at this

theorem mvpoly_complex_eq_zero_lem_15 (c : ℂ) : (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem aux_sym_6271 {K : Type} [Field K] [Algebra ℂ K] (u v : K) (j : Fin 2) :
    ![u, v] j ∈ adjoin ℂ (Set.range ![u, v]) := subset_adjoin ℂ _ (Set.mem_range_self j)

def aux_sym_60 {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hL : adjoin ℂ (Set.range ![u, v]) ≠ ⊥)
    (hc : AuxNs699 ℂ (adjoin ℂ (Set.range ![u, v]))) : AuxNs3853 where
  K := adjoin ℂ (Set.range ![u, v])
  aux_sym_5632 := hc
  z j := ⟨![u, v] j, aux_sym_6271 u v j⟩
  top := by
    rw [eq_top_iff]
    rintro x -
    have hx : (x : K) ∈ (adjoin ℂ (Set.range fun j : Fin 2 =>
        (⟨![u, v] j, aux_sym_6271 u v j⟩ : adjoin ℂ (Set.range ![u, v])))).map (adjoin ℂ (Set.range ![u, v])).val := by
      rw [adjoin_map, ← Set.range_comp]
      exact x.2
    obtain ⟨s, hs, hsx⟩ := (mem_map _).1 hx
    rwa [← Subtype.ext hsx]

theorem aeval_of_mvpoly_lem_2 {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hL hc) (q : MvPolynomial (Fin 2) ℂ) :
    aeval (aux_sym_60 u v hL hc).z q = 0 ↔ aeval ![u, v] q = 0 := by
  have h : (adjoin ℂ (Set.range ![u, v])).val (aeval (aux_sym_60 u v hL hc).z q) = aeval ![u, v] q :=
    comp_aeval_apply _ _ q
  rw [← h]
  exact (map_eq_zero_iff _ (adjoin ℂ (Set.range ![u, v])).val.injective).symm

theorem finrank_complex_eq_of_alg_hom_lem_2 {K : Type} [Field K] [Algebra ℂ K] [AuxNs699 ℂ K] (h_step_28935 : auxDef_4562) {u : K}
    (hu : ∀ c : ℂ, u ≠ algebraMap ℂ K c) : FiniteDimensional ℂ⟮u⟯ K ∧ aux_sym_7568 ℂ u = Module.finrank ℂ⟮u⟯ K := by
  obtain ⟨h1, h2⟩ := (h_step_28935 ℂ K).rank u hu
  exact ⟨Module.finite_of_finrank_pos (h1 ▸ h2), h1⟩

theorem aux_sym_6681 {K : Type} [Field K] [Algebra ℂ K] [AuxNs699 ℂ K] (h_step_28935 : auxDef_4562) (u v : K) :
    ∃ Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧ aeval ![u, v] Q = 0 ∧ Q.degreeOf 1 ≤ aux_sym_7568 ℂ u := by
  by_cases hu : ∀ c : ℂ, u ≠ algebraMap ℂ K c
  · obtain ⟨hf, he⟩ := finrank_complex_eq_of_alg_hom_lem_2 h_step_28935 hu
    obtain ⟨Q, h0, h1, h2⟩ := small u v (of_alg_hom_lem_166 hu)
    exact ⟨Q, h0, h1, he ▸ h2⟩
  · push Not at hu
    obtain ⟨c, hc⟩ := hu
    refine ⟨X 0 - MvPolynomial.C c, mvpoly_complex_ne_zero_lem_25 c, by simp [hc], ?_⟩
    rw [mvpoly_complex_eq_zero_lem_15]; exact Nat.zero_le _

theorem mvpoly_complex_iff_of_alg_hom_lem (hC : AuxNs2638) (h_step_28935 : auxDef_4562) (hP : MvpolyComplexCoeffStruct) {K : Type} [Field K] [Algebra ℂ K]
    [AuxNs699 ℂ K] (u v : K) (hnc : (∀ c : ℂ, u ≠ algebraMap ℂ K c) ∨ ∀ c : ℂ, v ≠ algebraMap ℂ K c) :
    ∃ G : MvPolynomial (Fin 2) ℂ, Irreducible G ∧ (∀ q, aeval ![u, v] q = 0 ↔ G ∣ q) ∧
      G.degreeOf 1 ≤ aux_sym_7568 ℂ u ∧ G.degreeOf 0 ≤ aux_sym_7568 ℂ v := by
  set L := adjoin ℂ (Set.range ![u, v])
  have hL : L ≠ ⊥ := by
    intro h
    rcases hnc with hu | aux_sym_6589
    · have : u ∈ L := subset_adjoin _ _ ⟨0, rfl⟩
      rw [h] at this
      obtain ⟨c, hc⟩ := mem_bot.1 this
      exact hu c hc.symm
    · have : v ∈ L := subset_adjoin _ _ ⟨1, rfl⟩
      rw [h] at this
      obtain ⟨c, hc⟩ := mem_bot.1 this
      exact aux_sym_6589 c hc.symm
  obtain ⟨hLc, -⟩ := hC.fld_1821 ℂ K L hL
  let C := aux_sym_60 u v hL hLc
  obtain ⟨Q, h_step_17208, hQ, h_step_17269⟩ := aux_sym_6681 h_step_28935 u v
  obtain ⟨Q', h_step_54612, hQ', h_step_21835⟩ := aux_sym_6681 h_step_28935 v u
  obtain ⟨G, hG, h_step_11323, h_step_41509⟩ := hP.aux_sym_4779 C Q h_step_17208 ((aeval_of_mvpoly_lem_2 u v hL hLc Q).2 hQ)
  have aux_sym_5181 : ∀ q, aeval ![u, v] q = 0 ↔ G ∣ q := by
    intro q
    constructor
    · intro hq
      have hq' := (aeval_of_mvpoly_lem_2 u v hL hLc q).2 hq
      have aux_sym_6589 : ∀ a, eval a G = 0 → eval a q = 0 := fun a ha =>
        (hP.null C q).1 hq' a ((hP.on C G hG h_step_41509 a).2 ha)
      have hpr : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
      have hm : q ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {G})) := by
        rw [mem_vanishingIdeal_iff]
        intro a ha
        rw [mem_zeroLocus_iff] at ha
        exact aux_sym_6589 a (ha G (Ideal.subset_span rfl))
      rw [vanishingIdeal_zeroLocus_eq_radical, hpr.radical] at hm
      exact Ideal.mem_span_singleton.1 hm
    · rintro ⟨r, rfl⟩
      rw [map_mul, (aeval_of_mvpoly_lem_2 u v hL hLc G).1 h_step_41509, zero_mul]
  refine ⟨G, hG, aux_sym_5181, ?_, ?_⟩
  · exact (le_of_mvpoly_lem_178 ((aux_sym_5181 Q).1 hQ) h_step_17208 1).trans h_step_17269
  · have hr : aeval ![u, v] (rename aux_sym_2220 Q') = 0 := by rw [aeval_eq_of_mvpoly_complex_lem_7]; exact hQ'
    have hr0 : rename aux_sym_2220 Q' ≠ 0 := fun h =>
      h_step_54612 (rename_injective _ (Equiv.injective aux_sym_2220) (by rw [h, map_zero]))
    have hd := degreeOf_rename_of_injective (Equiv.injective aux_sym_2220) (p := Q') 1
    rw [show aux_sym_2220 1 = 0 from rfl] at hd
    refine (le_of_mvpoly_lem_178 ((aux_sym_5181 _).1 hr) hr0 0).trans        ?_
    rw [hd]; exact h_step_21835

end aux_sym_5167.aux_sym_7037.AuxNs2059
