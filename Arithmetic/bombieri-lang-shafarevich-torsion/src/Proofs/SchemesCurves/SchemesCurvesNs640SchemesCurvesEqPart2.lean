import Proofs.SchemesCurves.SchemesCurvesNs640SchemesCurves230
import Proofs.SchemesCurves.SchemesCurvesNs640SchemesCurvesIdealPart3

noncomputable section

open CategoryTheory AlgebraicGeometry Arithmetic2.V.SchemeSetting

namespace Arithmetic2.Hyperbolic.SchemesCurvesNs640

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}} {Y : ArtinGaloisNs80 k K}

theorem schemes_curves_eq_lem_1456 {A C B : Subalgebra k K} (hAC : A ≤ C) (hCB : C ≤ B) :
    Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hCB).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion hAC).toRingHom) =
      Spec.map (CommRingCat.ofHom (Subalgebra.inclusion (hAC.trans hCB)).toRingHom) := by
  rw [← Spec.map_comp]
  rfl

theorem schemes_curves_prop_of_ideal_prime_lem_18 {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemesCurvesNs936.SchemesCurvesNs742 π J)
    (ι : ∀ b, Spec (CommRingCat.of (Y.artin_galois_eq_lem_7100 b)) ⟶ X) (hopen : ∀ b, IsOpenImmersion (ι b))
    (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : ∀ b, Spec.map (CommRingCat.ofHom (Y.artin_galois_eq_lem_7100 b).val.toRingHom) ≫ ι b = η)
    (h_mem_hyp_1504 : ∀ b c (q : PrimeSpectrum (Y.artin_galois_eq_lem_7100 b)), (∃ q', (ι c).base q' = (ι b).base q) ↔
      (⟨Y.x c / Y.x b, Algebra.subset_adjoin ⟨c, rfl⟩⟩ : Y.artin_galois_eq_lem_7100 b) ∉ q.asIdeal)
    (G : CoreArithmeticNs3794 Y) (hG : ∀ b, idealIdealDef_8 J (ι b) = Ideal.span (Set.range (G.a b)))
    (j j' : Fin (G.convexMeasureDef_26.M + 1)) (q : PrimeSpectrum (G.convexMeasureDef_26.artin_galois_eq_lem_7100 j)) :
    (∃ q', (idealDef_230 hπ ι G hG j').base q' = (idealDef_230 hπ ι G hG j).base q) ↔
      (⟨G.convexMeasureDef_26.x j' / G.convexMeasureDef_26.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ : G.convexMeasureDef_26.artin_galois_eq_lem_7100 j) ∉
        q.asIdeal := by
  have matrix_linear_exists_lem_1318 : G.convexMeasureDef_26.x j' / G.convexMeasureDef_26.x j ≠ 0 := div_ne_zero (G.convexMeasureDef_26.x_ne j') (G.convexMeasureDef_26.x_ne j)
  constructor
  · rintro ⟨q', hq'⟩
    have := schemes_curves_prop_of_ideal_lem_106 hπ ι hopen G hG j'
    let O := (idealDef_230 hπ ι G hG j) ⁻¹ᵁ (idealDef_230 hπ ι G hG j').opensRange
    have h_poly_hyp_98 : q ∈ O := ⟨q', hq'⟩
    obtain ⟨_, ⟨s, rfl⟩, hqs, h_eq_hyp_2826⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (u := (O : Set (Spec (CommRingCat.of (G.convexMeasureDef_26.artin_galois_eq_lem_7100 j))))) h_poly_hyp_98 O.2
    have hs : s ∉ q.asIdeal := hqs
    have hs0 : (s : K) ≠ 0 := fun h0 =>
      hs (by rw [show s = 0 from Subtype.ext h0]; exact q.asIdeal.zero_mem)
    let B : Subalgebra k K := G.convexMeasureDef_26.artin_galois_eq_lem_7100 j ⊔ Algebra.adjoin k {(s : K)⁻¹}
    have h_val_hyp_168 : G.convexMeasureDef_26.artin_galois_eq_lem_7100 j ≤ B := le_sup_left
    have h_mem_hyp_2552 : (s : K)⁻¹ ∈ B := le_sup_right (a := G.convexMeasureDef_26.artin_galois_eq_lem_7100 j) (Algebra.subset_adjoin rfl)
    have hunit : ∀ P : PrimeSpectrum B, Subalgebra.inclusion h_val_hyp_168 s ∉ P.asIdeal := by
      intro P hP
      apply P.isPrime.ne_top
      refine Ideal.eq_top_of_isUnit_mem _ hP
        (isUnit_iff_exists_inv.mpr ⟨⟨_, h_mem_hyp_2552⟩, Subtype.ext ?_⟩)
      simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
      exact mul_inv_cancel₀ hs0
    let h := Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_val_hyp_168).toRingHom) ≫
      idealDef_230 hπ ι G hG j
    have hh : Spec.map (CommRingCat.ofHom B.val.toRingHom) ≫ h =
        Spec.map (CommRingCat.ofHom (G.convexMeasureDef_26.artin_galois_eq_lem_7100 0).val.toRingHom) ≫
          idealDef_230 hπ ι G hG 0 := by
      rw [← Category.assoc, ← Spec.map_comp]
      exact schemes_curves_eq_of_ideal_lem_16 hπ ι η hη G hG j
    have hr : ∀ Q, ∃ q'', (idealDef_230 hπ ι G hG j').base q'' = h.base Q := by
      intro Q
      have hP : PrimeSpectrum.comap (Subalgebra.inclusion h_val_hyp_168).toRingHom Q ∈
          (O : Set (Spec (CommRingCat.of (G.convexMeasureDef_26.artin_galois_eq_lem_7100 j)))) := h_eq_hyp_2826 (hunit Q)
      obtain ⟨q'', hq''⟩ := hP
      exact ⟨q'', hq''⟩
    obtain ⟨hAB, -⟩ := schemes_curves_le_of_scheme_lem_102 (A := G.convexMeasureDef_26.artin_galois_eq_lem_7100 j') (B := B)
      (idealDef_230 hπ ι G hG j') _ (schemes_curves_eq_of_ideal_lem_16 hπ ι η hη G hG j') h hh hr
    have h_step_hyp_8450 : (G.convexMeasureDef_26.x j' / G.convexMeasureDef_26.x j)⁻¹ ∈ B := by
      rw [inv_div]
      exact hAB (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨Q, hQ⟩ := ideal_prime_eq_lem_12 h_val_hyp_168 s h_mem_hyp_2552 (artin_galois_mem_lem_88 _ s) q hs
    intro ht
    have h_step_hyp_22374 : Subalgebra.inclusion h_val_hyp_168
        (⟨G.convexMeasureDef_26.x j' / G.convexMeasureDef_26.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ : G.convexMeasureDef_26.artin_galois_eq_lem_7100 j) ∈
          Q.asIdeal := by
      have hmem : (⟨G.convexMeasureDef_26.x j' / G.convexMeasureDef_26.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ :
          G.convexMeasureDef_26.artin_galois_eq_lem_7100 j) ∈ Q.asIdeal.comap (Subalgebra.inclusion h_val_hyp_168).toRingHom := hQ ▸ ht
      exact hmem
    apply Q.isPrime.ne_top
    refine Ideal.eq_top_of_isUnit_mem _ h_step_hyp_22374
      (isUnit_iff_exists_inv.mpr ⟨⟨_, h_step_hyp_8450⟩, Subtype.ext ?_⟩)
    simp only [Subalgebra.coe_inclusion, MulMemClass.coe_mul, OneMemClass.coe_one]
    exact mul_inv_cancel₀ matrix_linear_exists_lem_1318
  · intro ht
    have := hopen (G.polynomialRingsDef_72 j)
    let B : Subalgebra k K := G.convexMeasureDef_26.artin_galois_eq_lem_7100 j ⊔ G.convexMeasureDef_26.artin_galois_eq_lem_7100 j'
    have h_val_hyp_168 : G.convexMeasureDef_26.artin_galois_eq_lem_7100 j ≤ B := le_sup_left
    have h_le_hyp_12082 : G.convexMeasureDef_26.artin_galois_eq_lem_7100 j' ≤ B := le_sup_right
    have h_step_hyp_8450 : (G.convexMeasureDef_26.x j' / G.convexMeasureDef_26.x j)⁻¹ ∈ B := by
      rw [inv_div]
      exact h_le_hyp_12082 (Algebra.subset_adjoin ⟨j, rfl⟩)
    obtain ⟨Q, hQ⟩ := ideal_prime_eq_lem_12 h_val_hyp_168
      ⟨G.convexMeasureDef_26.x j' / G.convexMeasureDef_26.x j, Algebra.subset_adjoin ⟨j', rfl⟩⟩ h_step_hyp_8450
      (artin_galois_mem_lem_1084 G.convexMeasureDef_26 j j') q ht
    have h_step_hyp_18294 : Y.artin_galois_eq_lem_7100 (G.polynomialRingsDef_72 j) ≤ B := (G.core_arithmetic_le_lem_1126 j).trans h_val_hyp_168
    have h_step_hyp_11972 : Y.artin_galois_eq_lem_7100 (G.polynomialRingsDef_72 j') ≤ B := (G.core_arithmetic_le_lem_1126 j').trans h_le_hyp_12082
    have h_step_hyp_56102 : Y.artin_galois_eq_lem_7100 (G.polynomialRingsDef_72 j) ⊔ Y.artin_galois_eq_lem_7100 (G.polynomialRingsDef_72 j') ≤ B := sup_le h_step_hyp_18294 h_step_hyp_11972
    have h_step_hyp_53988 : SchemesCurvesNs936.SchemesCurvesNs714 (J.comap
        (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_hyp_18294).toRingHom) ≫
          ι (G.polynomialRingsDef_72 j))) := by
      refine schemes_curves_prop_of_ideal_lem_150 J (ι (G.polynomialRingsDef_72 j)) (G.a (G.polynomialRingsDef_72 j)) (hG _) _
        (G.coreArithmeticDef_208 j) ?_ ?_
      · intro h0
        apply G.artin_galois_ne_zero_lem_818 (G.polynomialRingsDef_72 j) (G.coreArithmeticDef_208 j)
        have := congrArg Subtype.val h0
        simpa using this
      · intro m
        refine ⟨⟨G.g m / G.g (G.coreArithmeticDef_208 j), h_val_hyp_168 (G.core_arithmetic_mem_lem_460 j m)⟩, Subtype.ext ?_⟩
        simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Subalgebra.coe_inclusion,
          MulMemClass.coe_mul]
        rw [mul_comm]
        exact (G.core_arithmetic_ne_zero_lem_6 _ _ _).symm
    have e₁ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_val_hyp_168).toRingHom) ≫
        idealDef_230 hπ ι G hG j) ≫ π =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_hyp_18294).toRingHom) ≫
            ι (G.polynomialRingsDef_72 j) := by
      rw [Category.assoc, schemes_curves_eq_of_ideal_lem_336, schemesCurvesDef_230, ← Category.assoc,
        schemes_curves_eq_lem_1456]
    have e₂ : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_hyp_12082).toRingHom) ≫
        idealDef_230 hπ ι G hG j') ≫ π =
          Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_step_hyp_18294).toRingHom) ≫
            ι (G.polynomialRingsDef_72 j) := by
      rw [Category.assoc, schemes_curves_eq_of_ideal_lem_336, schemesCurvesDef_230, ← Category.assoc,
        schemes_curves_eq_lem_1456,
        ← schemes_curves_eq_lem_1456 (le_sup_right : Y.artin_galois_eq_lem_7100 (G.polynomialRingsDef_72 j') ≤
          Y.artin_galois_eq_lem_7100 (G.polynomialRingsDef_72 j) ⊔ Y.artin_galois_eq_lem_7100 (G.polynomialRingsDef_72 j')) h_step_hyp_56102, Category.assoc,
        ← schemes_curves_prop_of_ideal_prime_lem_10 ι hopen η hη h_mem_hyp_1504, ← Category.assoc, schemes_curves_eq_lem_1456]
    have h_zmod_eq_hyp_14 := schemes_curves_eq_of_ideal_scheme_lem_46 hπ h_step_hyp_53988 e₁ e₂
    refine ⟨(Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_le_hyp_12082).toRingHom)).base Q, ?_⟩
    have hq : (Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_val_hyp_168).toRingHom)).base Q = q :=
      PrimeSpectrum.ext hQ
    rw [← hq]
    exact (congrArg (fun f => f.base Q) h_zmod_eq_hyp_14).symm

end Arithmetic2.Hyperbolic.SchemesCurvesNs640
