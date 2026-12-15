import Proofs.ArtinGalois.PolynomialRingsNs656Small
noncomputable section
namespace Arithmetic2.EffectiveForm.PolynomialRingsNs656
open MvPolynomial IntermediateField CoreArithmeticNs3662

theorem mvpoly_poly_ne_zero_lem_186 (c : ℂ) : (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ≠ 0 := by
  intro h
  have := congrArg (eval ![c + 1, 0]) h
  simp at this

theorem mvpoly_poly_deg_eq_zero_lem_14 (c : ℂ) : (X 0 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ).degreeOf 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  refine (degreeOf_sub_le _ _ _).trans ?_
  simp [degreeOf_X, degreeOf_C]

theorem polynomial_rings_mem_lem_364 {K : Type} [Field K] [Algebra ℂ K] (u v : K) (j : Fin 2) :
    ![u, v] j ∈ adjoin ℂ (Set.range ![u, v]) := subset_adjoin ℂ _ (Set.mem_range_self j)

def core_arithmetic_prop_lem_12 {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hL : adjoin ℂ (Set.range ![u, v]) ≠ ⊥)
    (hc : MatrixLinearNs232 ℂ (adjoin ℂ (Set.range ![u, v]))) : ArtinGaloisNs1732 where
  K := adjoin ℂ (Set.range ![u, v])
  polynomial_rings_mem_of_has_deriv_deriv_lem := hc
  z j := ⟨![u, v] j, polynomial_rings_mem_lem_364 u v j⟩
  top := by
    rw [eq_top_iff]
    rintro x -
    have hx : (x : K) ∈ (adjoin ℂ (Set.range fun j : Fin 2 =>
        (⟨![u, v] j, polynomial_rings_mem_lem_364 u v j⟩ : adjoin ℂ (Set.range ![u, v])))).map (adjoin ℂ (Set.range ![u, v])).val := by
      rw [adjoin_map, ← Set.range_comp]
      exact x.2
    obtain ⟨s, hs, hsx⟩ := (mem_map _).1 hx
    rwa [← Subtype.ext hsx]

theorem tot_deg_prop_of_mvpoly_poly_lem {K : Type} [Field K] [Algebra ℂ K] (u v : K) (hL hc) (q : MvPolynomial (Fin 2) ℂ) :
    aeval (core_arithmetic_prop_lem_12 u v hL hc).z q = 0 ↔ aeval ![u, v] q = 0 := by
  have h : (adjoin ℂ (Set.range ![u, v])).val (aeval (core_arithmetic_prop_lem_12 u v hL hc).z q) = aeval ![u, v] q :=
    comp_aeval_apply _ _ q
  rw [← h]
  exact (map_eq_zero_iff _ (adjoin ℂ (Set.range ![u, v])).val.injective).symm

theorem finrank_eq_lem_16 {K : Type} [Field K] [Algebra ℂ K] [MatrixLinearNs232 ℂ K] (h_eq_hyp_4996 : IsMatrixLinearEqPred566) {u : K}
    (hu : ∀ c : ℂ, u ≠ algebraMap ℂ K c) : FiniteDimensional ℂ⟮u⟯ K ∧ mvpolyPolyDef_1002 ℂ u = Module.finrank ℂ⟮u⟯ K := by
  obtain ⟨h1, h2⟩ := (h_eq_hyp_4996 ℂ K).rank u hu
  exact ⟨Module.finite_of_finrank_pos (h1 ▸ h2), h1⟩

theorem artin_galois_le_of_matrix_prime_lem {K : Type} [Field K] [Algebra ℂ K] [MatrixLinearNs232 ℂ K] (h_eq_hyp_4996 : IsMatrixLinearEqPred566) (u v : K) :
    ∃ Q : MvPolynomial (Fin 2) ℂ, Q ≠ 0 ∧ aeval ![u, v] Q = 0 ∧ Q.degreeOf 1 ≤ mvpolyPolyDef_1002 ℂ u := by
  by_cases hu : ∀ c : ℂ, u ≠ algebraMap ℂ K c
  · obtain ⟨hf, he⟩ := finrank_eq_lem_16 h_eq_hyp_4996 hu
    obtain ⟨Q, h0, h1, h2⟩ := small u v (polynomial_rings_prop_lem_1528 hu)
    exact ⟨Q, h0, h1, he ▸ h2⟩
  · push Not at hu
    obtain ⟨c, hc⟩ := hu
    refine ⟨X 0 - MvPolynomial.C c, mvpoly_poly_ne_zero_lem_186 c, by simp [hc], ?_⟩
    rw [mvpoly_poly_deg_eq_zero_lem_14]; exact Nat.zero_le _

theorem mvpoly_poly_irred_iff_lem (hC : LinearRecurrenceNs64) (h_eq_hyp_4996 : IsMatrixLinearEqPred566) (hP : IrredMvpolyPolyStruct) {K : Type} [Field K] [Algebra ℂ K]
    [MatrixLinearNs232 ℂ K] (u v : K) (hnc : (∀ c : ℂ, u ≠ algebraMap ℂ K c) ∨ ∀ c : ℂ, v ≠ algebraMap ℂ K c) :
    ∃ G : MvPolynomial (Fin 2) ℂ, Irreducible G ∧ (∀ q, aeval ![u, v] q = 0 ↔ G ∣ q) ∧
      G.degreeOf 1 ≤ mvpolyPolyDef_1002 ℂ u ∧ G.degreeOf 0 ≤ mvpolyPolyDef_1002 ℂ v := by
  set L := adjoin ℂ (Set.range ![u, v])
  have hL : L ≠ ⊥ := by
    intro h
    rcases hnc with hu | core_arithmetic_eq_lem_15176
    · have : u ∈ L := subset_adjoin _ _ ⟨0, rfl⟩
      rw [h] at this
      obtain ⟨c, hc⟩ := mem_bot.1 this
      exact hu c hc.symm
    · have : v ∈ L := subset_adjoin _ _ ⟨1, rfl⟩
      rw [h] at this
      obtain ⟨c, hc⟩ := mem_bot.1 this
      exact core_arithmetic_eq_lem_15176 c hc.symm
  obtain ⟨hLc, -⟩ := hC.val_fld_4124 ℂ K L hL
  let C := core_arithmetic_prop_lem_12 u v hL hLc
  obtain ⟨Q, h_ne_zero_hyp_604, hQ, h_step_hyp_19510⟩ := artin_galois_le_of_matrix_prime_lem h_eq_hyp_4996 u v
  obtain ⟨Q', h_lt_hyp_2238, hQ', h_step_hyp_24676⟩ := artin_galois_le_of_matrix_prime_lem h_eq_hyp_4996 v u
  obtain ⟨G, hG, h_le_hyp_3070, h_ne_zero_hyp_1506⟩ := hP.complex_analytic_eq_zero_of_mvpoly_poly_lem_12 C Q h_ne_zero_hyp_604 ((tot_deg_prop_of_mvpoly_poly_lem u v hL hLc Q).2 hQ)
  have det_exists_lem_30 : ∀ q, aeval ![u, v] q = 0 ↔ G ∣ q := by
    intro q
    constructor
    · intro hq
      have hq' := (tot_deg_prop_of_mvpoly_poly_lem u v hL hLc q).2 hq
      have core_arithmetic_eq_lem_15176 : ∀ a, eval a G = 0 → eval a q = 0 := fun a ha =>
        (hP.null C q).1 hq' a ((hP.on C G hG h_ne_zero_hyp_1506 a).2 ha)
      have hpr : (Ideal.span {G}).IsPrime := (Ideal.span_singleton_prime hG.ne_zero).2 hG.prime
      have hm : q ∈ vanishingIdeal ℂ (zeroLocus ℂ (Ideal.span {G})) := by
        rw [mem_vanishingIdeal_iff]
        intro a ha
        rw [mem_zeroLocus_iff] at ha
        exact core_arithmetic_eq_lem_15176 a (ha G (Ideal.subset_span rfl))
      rw [vanishingIdeal_zeroLocus_eq_radical, hpr.radical] at hm
      exact Ideal.mem_span_singleton.1 hm
    · rintro ⟨r, rfl⟩
      rw [map_mul, (tot_deg_prop_of_mvpoly_poly_lem u v hL hLc G).1 h_ne_zero_hyp_1506, zero_mul]
  refine ⟨G, hG, det_exists_lem_30, ?_, ?_⟩
  · exact (deg_le_of_mvpoly_poly_lem_24 ((det_exists_lem_30 Q).1 hQ) h_ne_zero_hyp_604 1).trans h_step_hyp_19510
  · have hr : aeval ![u, v] (rename matrix_linear_eq_lem_2540 Q') = 0 := by rw [polynomial_rings_eq_of_mvpoly_poly_lem_502]; exact hQ'
    have hr0 : rename matrix_linear_eq_lem_2540 Q' ≠ 0 := fun h =>
      h_lt_hyp_2238 (rename_injective _ (Equiv.injective matrix_linear_eq_lem_2540) (by rw [h, map_zero]))
    have hd := degreeOf_rename_of_injective (Equiv.injective matrix_linear_eq_lem_2540) (p := Q') 1
    rw [show matrix_linear_eq_lem_2540 1 = 0 from rfl] at hd
    refine (deg_le_of_mvpoly_poly_lem_24 ((det_exists_lem_30 _).1 hr) hr0 0).trans        ?_
    rw [hd]; exact h_step_hyp_24676

end Arithmetic2.EffectiveForm.PolynomialRingsNs656
