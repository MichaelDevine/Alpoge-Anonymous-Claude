import Mathlib
import Proofs.MatrixLinear.GLArtinGaloisNs2300

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.GL.PolynomialRingsNs814

noncomputable section

open Filter Topology TensorLiouvilleNs66.F TensorLiouvilleNs66.GL

theorem polynomial_rings_eventually_lem_18 {α : Type} {T : ℕ → ℝ} {S : CoreArithmeticStruct102 α} (hT : MatrixLinearNs1090 T) (hB : ContainsSpecialLinear T S) :
    ∀ᶠ m in PolynomialRingsNs2228, (S m).Nonempty := by
  obtain ⟨η, -, h⟩ := hB
  refine h.mono fun m hm => ?_
  have h1 : 0 < T m ^ η := Real.rpow_pos_of_pos (by linarith [hT.2 m]) η
  have h2 : (0 : ℝ) < ((S m).card : ℝ) := lt_of_lt_of_le h1 hm
  exact Finset.card_pos.mp (by exact_mod_cast h2)

theorem polynomial_rings_prop_lem_868 {α : Type} {S₁ S₂ S₃ : CoreArithmeticStruct102 α} (h₁ : ArtinGaloisNs1778 S₁ S₂) (h₂ : ArtinGaloisNs1778 S₂ S₃) :
    ArtinGaloisNs1778 S₁ S₃ :=
  fun m => (h₁ m).trans (h₂ m)

theorem polynomial_rings_prop_lem_616 {D : ArtinGaloisNs2300} {T : ℕ → ℝ} {N : ℕ → Fin D.n → ℕ} {S S' : ArtinGaloisNs56 D.n 0} {g : MatrixLinearNs920 D.n}
    (h : CoreArithmeticNs872 D T N S g) (hs : ArtinGaloisNs1778 S' S) : CoreArithmeticNs872 D T N S' g :=
  core_arithmetic_prop_lem_3008 h hs

theorem polynomial_rings_prop_lem_28 {n δ : ℕ} {S S' : ArtinGaloisNs56 n 0} {g : MatrixLinearNs920 n} {J : Finset (ComplexAnalyticNs196 n)}
    (h : IsMvpolyPolyTotDegEventuallyPred2 δ S g J) (hs : ArtinGaloisNs1778 S' S) : IsMvpolyPolyTotDegEventuallyPred2 δ S' g J :=
  h.mono fun m ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3, fun x hx => h4 x (hs m hx)⟩

theorem polynomial_rings_prop_lem_1194 {n δ δ' : ℕ} {S : ArtinGaloisNs56 n 0} {g : MatrixLinearNs920 n} {J : Finset (ComplexAnalyticNs196 n)}
    (h : IsMvpolyPolyTotDegEventuallyPred2 δ S g J) (hd : δ ≤ δ') : IsMvpolyPolyTotDegEventuallyPred2 δ' S g J :=
  h.mono fun _ ⟨G, h1, h2, h3, h4⟩ => ⟨G, h1, h2, h3.trans hd, h4⟩

theorem polynomial_rings_prop_lem_378 {n : ℕ} {S S' : ArtinGaloisNs56 n 0} {g : MatrixLinearNs920 n} {J : Finset (ComplexAnalyticNs196 n)}
    (h : IsMatrixLinearExistsPred324 S g J) (hs : ArtinGaloisNs1778 S' S) : IsMatrixLinearExistsPred324 S' g J := by
  obtain ⟨δ, hδ⟩ := h
  exact ⟨δ, polynomial_rings_prop_lem_28 hδ hs⟩

theorem polynomial_rings_prop_lem_366 {n k : ℕ} {S S' : ArtinGaloisNs56 n 0} {g : MatrixLinearNs920 n} (h : IsMvpolyPolyCardExistsPred52 S g k)
    (hs : ArtinGaloisNs1778 S' S) : IsMvpolyPolyCardExistsPred52 S' g k := by
  obtain ⟨δ, hδ, matrix_eq_zero_lem_168⟩ := h
  exact ⟨δ, hδ, fun J h_mem_hyp_1720 => polynomial_rings_prop_lem_28 (matrix_eq_zero_lem_168 J h_mem_hyp_1720) hs⟩

theorem polynomial_rings_prop_of_mvpoly_poly_lem_280 {n : ℕ} {S S' : ArtinGaloisNs56 n 0} {g : MatrixLinearNs920 n}
    {Pm : ComplexAnalyticNs196 n → ℕ → MvPolynomial (ComplexAnalyticNs196 n) ℂ} {ConvexMeasureNs1902 : Finset (ComplexAnalyticNs196 n)} (h : IsMvpolyPolyPropPred118 S g Pm ConvexMeasureNs1902)
    (hs : ArtinGaloisNs1778 S' S) : IsMvpolyPolyPropPred118 S' g Pm ConvexMeasureNs1902 :=
  fun j hj => (h j hj).mono fun m hm => ⟨hm.1, fun x hx => hm.2 x (hs m hx)⟩

theorem polynomial_rings_prop_lem_106 {D : ArtinGaloisNs2300} {T : ℕ → ℝ} {S S' : ArtinGaloisNs56 D.n 0} {g : MatrixLinearNs920 D.n} {I : Finset (Fin D.n)}
    {matrix_linear_eq_lem_2192 mvpoly_poly_det_exists_lem_2 : ℕ → Fin D.n → ℤ} (h : IsMatrixLinearPropPred40 D T S g I matrix_linear_eq_lem_2192 mvpoly_poly_det_exists_lem_2) (hs : ArtinGaloisNs1778 S' S) :
    IsMatrixLinearPropPred40 D T S' g I matrix_linear_eq_lem_2192 mvpoly_poly_det_exists_lem_2 :=
  ⟨h.1, h.2.1, core_arithmetic_prop_lem_3008 h.2.2 hs⟩

theorem polynomial_rings_not_lem_38 {n : ℕ} {T : ℕ → ℝ} {S : ArtinGaloisNs56 n 0} {g : MatrixLinearNs920 n} (hT : MatrixLinearNs1090 T) (hB : ContainsSpecialLinear T S)
    (h : IsMatrixLinearExistsPred324 S g ∅) : False := by
  obtain ⟨δ, hδ⟩ := h
  obtain ⟨m, ⟨G, h_ne_zero_hyp_1506, h_step_hyp_25874, -, h_step_hyp_8710⟩, ⟨x, hx⟩⟩ := (hδ.and (polynomial_rings_eventually_lem_18 hT hB)).exists
  have hC : G = MvPolynomial.C (G.coeff 0) :=
    MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp h_step_hyp_25874)
  have hz := h_step_hyp_8710 x hx
  rw [hC, MvPolynomial.eval_C] at hz
  apply h_ne_zero_hyp_1506
  rw [hC, hz, map_zero]

theorem polynomial_rings_eq_lem_2188 : TensorLiouvilleNs66.GL.IsCardEqPred10 := by
  intro absDef_436 artin_galois_eq_lem_1364 pf pc h_step_hyp_38552 h_step_hyp_51130 h_step_hyp_45796 h_step_hyp_54760 n1 convexMeasureDef_106 coreArithmeticDef_2204 h_step_hyp_49808 h_step_hyp_35738 artin_galois_eq_lem_10278 h_step_hyp_10436 h_step_hyp_50858 h_step_hyp_9674 h_step_hyp_44390 h_step_hyp_45730 D T N S g k ConvexMeasureNs1902 hT hR hB hK hk
  subst hk
  classical
  obtain ⟨S1, hs1, hB1, hc1⟩ := h_step_hyp_9674 pf D T N S g ConvexMeasureNs1902.card ConvexMeasureNs1902 hT hR hB hK rfl
  have hR1 := polynomial_rings_prop_lem_616 hR hs1
  rcases hc1 with hrel | ⟨Pm, δ, hδ, IsPolyCoeffNatDegLePred6, h_mem_hyp_1406, hlc⟩
  · refine ⟨S1, hs1, hB1, ?_, Or.inl hrel⟩
    rcases Nat.eq_zero_or_pos ConvexMeasureNs1902.card with h0 | h0
    · exfalso
      rw [Finset.card_eq_zero] at h0
      subst h0
      exact polynomial_rings_not_lem_38 hT hB1 hrel
    · exact h0
  obtain ⟨CoreArithmeticNs2740, Ti, det_eq_lem_132, val_fld_2436, hTi, h_step_hyp_43430⟩ := h_step_hyp_51130 pf D T N S1 g hT hR1 hB1
  have h_le_hyp_668 := polynomial_rings_prop_lem_616 hR1 det_eq_lem_132
  have norm_le_lem_26 := h_step_hyp_45796 D T N CoreArithmeticNs2740 g Ti hT h_le_hyp_668 hTi h_step_hyp_43430
  obtain ⟨I, hI⟩ : ∃ I : Finset (Fin D.n), ∀ i, i ∈ I ↔ D.a i ∈ Ti :=
    ⟨Finset.univ.filter (fun i => D.a i ∈ Ti), fun i => by simp⟩
  have hI2 : ArtinGaloisNs2186 CoreArithmeticNs2740 (fun m x => ∀ i ∈ I,
      g m x i 1 0 = 0 ∧ g m x i 0 0 * g m x i 1 1 = (N m i : ℤ)) :=
    combinatorics_graph_eq_lem_1574 norm_le_lem_26 fun m x hx i hi => (hx i).1 ((hI i).mp hi)
  obtain ⟨MatrixLinearNs2454, matrix_linear_eq_lem_2192, mvpoly_poly_det_exists_lem_2, h_le_hyp_13608, val_fld_5392, h_step_hyp_39750⟩ := h_step_hyp_54760 pf pc h_step_hyp_38552 D T N CoreArithmeticNs2740 g I hT h_le_hyp_668 val_fld_2436 hI2
  have h_le_hyp_13582 := polynomial_rings_prop_lem_616 h_le_hyp_668 h_le_hyp_13608
  have h_step_hyp_17304 : IsMatrixLinearPropPred40 D T MatrixLinearNs2454 g I matrix_linear_eq_lem_2192 mvpoly_poly_det_exists_lem_2 := by
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [hI, hI, D.prop_fld_1970 i]
    · rw [Finset.disjoint_left]
      intro i h_mem_hyp_3908 tensorLiouvilleDef_62
      have h_mem_hyp_4128 : D.a i ∈ MatrixLinearNs2180 D := hTi ((hI i).mp h_mem_hyp_3908)
      obtain ⟨m, hm, ⟨x, hx⟩⟩ := (h_le_hyp_668.and (polynomial_rings_eventually_lem_18 hT val_fld_2436)).exists
      have hz := (hm x hx).1.2.2.2 i
      have hai : D.a i = i := (hz.2.2.2.2.2 tensorLiouvilleDef_62).1
      have hn := (Finset.mem_filter.mp h_mem_hyp_4128).2.2
      rw [hai] at hn
      exact hn tensorLiouvilleDef_62
    · refine ((core_arithmetic_prop_lem_3008 norm_le_lem_26 h_le_hyp_13608).and h_step_hyp_39750).mono fun m hm x hx i => ⟨fun hi => ?_, fun hi => ?_⟩
      · exact ⟨((hm.1 x hx i).1 ((hI i).mp hi)).1, (hm.2 x hx i hi).1, (hm.2 x hx i hi).2⟩
      · exact (hm.1 x hx i).2 (fun h => hi ((hI i).mpr h))
  obtain ⟨PolynomialRingsNs136, h_le_hyp_1842, val_fld_3474, h_le_hyp_9894⟩ := n1 D.n T MatrixLinearNs2454 val_fld_5392
  have h_step_hyp_53540 := polynomial_rings_prop_lem_616 h_le_hyp_13582 h_le_hyp_1842
  obtain ⟨MatrixLinearNs1934, h_le_hyp_10968, val_fld_2448, val_fld_2330⟩ := convexMeasureDef_106 pf D T N PolynomialRingsNs136 g hT h_step_hyp_53540 val_fld_3474 h_le_hyp_9894
  have h_step_hyp_51218 := polynomial_rings_prop_lem_616 h_step_hyp_53540 h_le_hyp_10968
  have h_step_hyp_43756 : IsMatrixLinearEqPred986 T MatrixLinearNs1934 := matrix_linear_prop_lem_2402 h_le_hyp_9894 h_le_hyp_10968 val_fld_2448
  have h_step_hyp_7904 : Loc T MatrixLinearNs1934 = Loc T PolynomialRingsNs136 := h_le_hyp_9894 MatrixLinearNs1934 h_le_hyp_10968 val_fld_2448
  have h_eq_hyp_7646 := polynomial_rings_prop_lem_106 h_step_hyp_17304 (polynomial_rings_prop_lem_868 h_le_hyp_10968 h_le_hyp_1842)
  have h_step_hyp_58404 : ArtinGaloisNs1778 MatrixLinearNs1934 S1 := polynomial_rings_prop_lem_868 h_le_hyp_10968 (polynomial_rings_prop_lem_868 h_le_hyp_1842 (polynomial_rings_prop_lem_868 h_le_hyp_13608 det_eq_lem_132))
  obtain ⟨ArtinGaloisNs2390, MatrixLinearNs718, h_lt_hyp_2168, h_eq_hyp_5020, hF⟩ := coreArithmeticDef_2204 pf pc D T N MatrixLinearNs1934 g I matrix_linear_eq_lem_2192 mvpoly_poly_det_exists_lem_2 hT h_step_hyp_51218 val_fld_2448 h_eq_hyp_7646
    (fun j hj => val_fld_2330 j (by rwa [h_step_hyp_7904] at hj)) Pm δ IsPolyCoeffNatDegLePred6 (fun e => core_arithmetic_prop_lem_3008 (h_mem_hyp_1406 e) h_step_hyp_58404)
  have h_eq_hyp_5282 := polynomial_rings_prop_lem_616 h_step_hyp_51218 h_lt_hyp_2168
  have h_step_hyp_63122 : ArtinGaloisNs1778 ArtinGaloisNs2390 S1 := polynomial_rings_prop_lem_868 h_lt_hyp_2168 h_step_hyp_58404
  have h_step_hyp_51898 : ArtinGaloisNs1778 ArtinGaloisNs2390 S := polynomial_rings_prop_lem_868 h_step_hyp_63122 hs1
  let h_step_hyp_48394 : Fin ConvexMeasureNs1902.card → ComplexAnalyticNs196 D.n := fun i => ((ConvexMeasureNs1902.equivFin.symm i : ConvexMeasureNs1902) : ComplexAnalyticNs196 D.n)
  have hJi : Function.Injective h_step_hyp_48394 := Subtype.val_injective.comp ConvexMeasureNs1902.equivFin.symm.injective
  have h_step_hyp_37242 : Finset.univ.image h_step_hyp_48394 = ConvexMeasureNs1902 := by
    ext e
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (ConvexMeasureNs1902.equivFin.symm i).2
    · intro he
      exact ⟨ConvexMeasureNs1902.equivFin ⟨e, he⟩, by simp [h_step_hyp_48394]⟩
  have h_step_hyp_62620 : IsMvpolyPolyPropPred118 ArtinGaloisNs2390 g Pm (Finset.univ.image h_step_hyp_48394) := by
    rw [h_step_hyp_37242]
    exact polynomial_rings_prop_of_mvpoly_poly_lem_280 hlc h_step_hyp_63122
  obtain ⟨h_ne_zero_hyp_872, hInt, analyticMatrixDef⟩ := h_step_hyp_49808 D T N ArtinGaloisNs2390 g (Loc T MatrixLinearNs1934) Pm MatrixLinearNs718 hT hF
  obtain ⟨S', hs', hB', hex⟩ := absDef_436 MatrixLinearNs718.PolynomialRingsNs1072 MatrixLinearNs718.ℓ MatrixLinearNs718.sum_le_lem_288 MatrixLinearNs718.val_fld_2394 ConvexMeasureNs1902.card T hT.1 (MatrixLinearNs718.CombinatoricsGraphNs800 ArtinGaloisNs2390) (h_ne_zero_hyp_872 h_eq_hyp_5020)
    hF.base MatrixLinearNs718.f hF.prop_fld_596 hF.prop_fld_484 MatrixLinearNs718.h hF.prop_fld_2002 (MatrixLinearNs718.eg ∘ h_step_hyp_48394) (hF.inj_fld.comp hJi)
    (hInt ConvexMeasureNs1902.card h_step_hyp_48394)
  obtain ⟨hps, h_step_hyp_24618⟩ := analyticMatrixDef S' hs' hB'
  have hpS : ArtinGaloisNs1778 (MatrixLinearNs718.pull ArtinGaloisNs2390 S') S := polynomial_rings_prop_lem_868 hps h_step_hyp_51898
  have hmax : ∀ v, v ∈ Loc T (MatrixLinearNs718.pull ArtinGaloisNs2390 S') → v ∉ Loc T MatrixLinearNs1934 → False := by
    intro v core_arithmetic_eq_lem_15176 h_eq_hyp_8526
    rw [h_step_hyp_43756 _ (polynomial_rings_prop_lem_868 hps h_lt_hyp_2168) h_step_hyp_24618] at core_arithmetic_eq_lem_15176
    exact h_eq_hyp_8526 core_arithmetic_eq_lem_15176
  rcases hex with hw | ⟨schemes_curves_mem_lem_272, hrel⟩ | ⟨h_ne_zero_hyp_608, val_fld_1682, polynomial_rings_eq_lem_148⟩ | h4 | ⟨schemes_curves_mem_lem_272, h5⟩
  ·
    obtain ⟨v, h_eq_hyp_8526, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_35738 D T N ArtinGaloisNs2390 g (Loc T MatrixLinearNs1934) Pm MatrixLinearNs718 hT hF S' hs' hw
    exact (hmax v core_arithmetic_eq_lem_15176 h_eq_hyp_8526).elim
  ·
    refine ⟨MatrixLinearNs718.pull ArtinGaloisNs2390 S', hpS, h_step_hyp_24618, schemes_curves_mem_lem_272, Or.inl ?_⟩
    have h2 := h_step_hyp_44390 D T N ArtinGaloisNs2390 g (Loc T MatrixLinearNs1934) Pm MatrixLinearNs718 hT hF ConvexMeasureNs1902.card h_step_hyp_48394 hJi S' hs' hrel
    rwa [h_step_hyp_37242] at h2
  ·
    obtain ⟨v, h_eq_hyp_8526, core_arithmetic_eq_lem_15176⟩ := h_step_hyp_45730 D T N ArtinGaloisNs2390 g (Loc T MatrixLinearNs1934) Pm MatrixLinearNs718 hT hF val_fld_1682.symm h_ne_zero_hyp_608 S' hs' polynomial_rings_eq_lem_148
    exact (hmax v core_arithmetic_eq_lem_15176 h_eq_hyp_8526).elim
  ·
    exact (h_step_hyp_10436 artin_galois_eq_lem_10278 D T N ArtinGaloisNs2390 g (Loc T MatrixLinearNs1934) Pm MatrixLinearNs718 ConvexMeasureNs1902.card h_step_hyp_48394 hT h_eq_hyp_5282 hF h_step_hyp_62620 S' hs' hB' h4).elim
  ·
    obtain ⟨S'', g', hs'', h_le_hyp_15102, hR'', hC''⟩ := h_step_hyp_50858 artin_galois_eq_lem_1364 artin_galois_eq_lem_10278 pf D T N ArtinGaloisNs2390 g (Loc T MatrixLinearNs1934) Pm MatrixLinearNs718 ConvexMeasureNs1902.card
      h_step_hyp_48394 δ schemes_curves_mem_lem_272 hJi hT h_eq_hyp_5282 hF h_step_hyp_62620 hδ IsPolyCoeffNatDegLePred6 S' hs' hB' h5
    exact ⟨S'', polynomial_rings_prop_lem_868 hs'' hpS, h_le_hyp_15102, schemes_curves_mem_lem_272, Or.inr ⟨g', hR'', hC''⟩⟩

theorem polynomial_rings_eq_lem_4644 : TensorLiouvilleNs66.GL.IsCardEqPred10 := polynomial_rings_eq_lem_2188

theorem abs_mem_lem_390 : TensorLiouvilleNs66.GL.ConvexMeasureNs386 := by
  intro hL D T N S g hT hR hB
  classical
  have h0 : ∀ (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n), CoreArithmeticNs872 D T N S g → ContainsSpecialLinear T S → IsMvpolyPolyCardExistsPred52 S g 0 → False := by
    intro S g hR hB hK
    obtain ⟨_, _, _, h1, _⟩ := hL D T N S g 0 ∅ hT hR hB hK Finset.card_empty
    omega
  have key : ∀ (k : ℕ) (S : ArtinGaloisNs56 D.n 0) (g : MatrixLinearNs920 D.n), CoreArithmeticNs872 D T N S g → ContainsSpecialLinear T S →
      IsMvpolyPolyCardExistsPred52 S g k → False := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      intro S g hR hB hK
      have step : ∀ 𝒥 : Finset (Finset (ComplexAnalyticNs196 D.n)), (∀ J ∈ 𝒥, J.card = k + 1) →
          ∃ (S' : ArtinGaloisNs56 D.n 0) (δ : ℕ), ArtinGaloisNs1778 S' S ∧ ContainsSpecialLinear T S' ∧ 1 ≤ δ ∧
            ∀ J ∈ 𝒥, IsMvpolyPolyTotDegEventuallyPred2 δ S' g J := by
        intro 𝒥
        refine Finset.induction_on 𝒥 ?_ ?_
        · intro _
          exact ⟨S, 1, core_arithmetic_eq_lem_5312 S, hB, le_rfl, by simp⟩
        · intro J h_step_hyp_55064 _ ih2 hc
          obtain ⟨S1, h_step_hyp_59176, hs1, hB1, hδ1, hr1⟩ :=
            ih2 (fun J' hJ' => hc J' (Finset.mem_insert_of_mem hJ'))
          obtain ⟨CoreArithmeticNs2740, det_eq_lem_132, val_fld_2436, -, matrix_eq_of_mvpoly_poly_lem_14⟩ := hL D T N S1 g (k + 1) J hT (polynomial_rings_prop_lem_616 hR hs1) hB1
            (polynomial_rings_prop_lem_366 hK hs1) (hc J (Finset.mem_insert_self J h_step_hyp_55064))
          rcases matrix_eq_of_mvpoly_poly_lem_14 with ⟨abelianHeightsDef_210, hrel⟩ | ⟨g', hR', hC'⟩
          · refine ⟨CoreArithmeticNs2740, max h_step_hyp_59176 abelianHeightsDef_210, polynomial_rings_prop_lem_868 det_eq_lem_132 hs1, val_fld_2436, le_max_of_le_left hδ1, ?_⟩
            intro J' hJ'
            rcases Finset.mem_insert.mp hJ' with rfl | hJ'
            · exact polynomial_rings_prop_lem_1194 hrel (le_max_right _ _)
            · exact polynomial_rings_prop_lem_1194 (polynomial_rings_prop_lem_28 (hr1 J' hJ') det_eq_lem_132) (le_max_left _ _)
          · exact (h0 CoreArithmeticNs2740 g' hR' val_fld_2436 (matrix_linear_eq_lem_1210 _ CoreArithmeticNs2740 g' hC')).elim
      obtain ⟨S', δ, hs', hB', hδ, hr⟩ := step (Finset.univ.powersetCard (k + 1))
        (fun J matrix_eq_zero_lem_168 => (Finset.mem_powersetCard.mp matrix_eq_zero_lem_168).2)
      exact ih S' g (polynomial_rings_prop_lem_616 hR hs') hB'
        ⟨δ, hδ, fun J matrix_eq_zero_lem_168 => hr J (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, matrix_eq_zero_lem_168⟩)⟩
  exact key (4 * D.n) S g hR hB (card_eq_lem_662 S g)

end

end TensorLiouvilleNs66.GL.PolynomialRingsNs814
