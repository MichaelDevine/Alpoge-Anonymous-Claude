module
public import Proofs.PolynomialRings.PolynomialRingsNs284PolynomialRingsExists
public import Proofs.PolynomialRings.PolynomialRingsNs284PolynomialRings1454
public import Proofs.PolynomialRings.PolynomialRingsNs284ConvexMeasureStruct
public import Proofs.PolynomialRings.PolynomialRingsNs854PolynomialRingsMvpoly
public import Proofs.MatrixLinear.PolynomialRingsNs854MatrixLinearFinrank
public import Proofs.ArtinGalois.PolynomialRingsNs854MvpolyPoly296
public import Proofs.ArtinGalois.LogCotangentDefsMatrixLinearNs836

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs284
open MvPolynomial Module PolynomialRingsNs854
variable {r : ℕ} {k : Type} [Field k] {ι ι' : Type} [Fintype ι'] [DecidableEq ι'] {ρ : ι → MvPolynomial (Fin (r + 1)) k}
  {F : Type} [Field F] [DecidableEq F]

theorem artin_galois_prop_of_mvpoly_poly_lem_144 [CharZero k] (h_step_hyp_26852 : MatrixLinearNs2620) (hρ : Homogeneous2 ρ)
    {ω : PolynomialRingsNs1216 ρ} (G : ω.PolynomialRingsNs1508) (hω : ω.IsMvpolyPolySumExistsPred) [Algebra k F] {σ : ι' → MvPolynomial (Fin (r + 1)) F}
    (hσ : Homogeneous2 σ) {E : Type} [Field E] [IsAlgClosed E] [Algebra k E] [Algebra F E] [IsScalarTower k F E]
    {z : Fin (r + 1) → F} {P : G.CoreArithmeticNs62 E} (hP : P.ConvexMeasureNs74 fun l => algebraMap F E (z l))
    (hs : (core_arithmetic_prop_of_inj_lem (polynomialRingsDef_1166 (ConvexMeasureStruct σ) ω) (mvpolyPolyAbsDef k σ)).WittSubspaceNs904 fun j => algebraMap F E (schemesCurvesDef_318 z (mvpolyPolyCoeffDef_34 σ) j)) :
    ∃ H : AddSubgroup (G.CoreArithmeticNs62 E), Infinite H ∧ ∀ b ∈ H, (P + b).ArtinGaloisNs2186 σ := by
  classical
  obtain ⟨o', K, _, _, ξ, h_eq_hyp_8132, h_step_hyp_36248, h_step_hyp_58084, hadj, h_step_hyp_21528, hspec, hpos, hrank⟩ := hs
  letI : Algebra k K := ((algebraMap E K).comp (algebraMap k E)).toAlgebra
  haveI : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  letI : Algebra F K := ((algebraMap E K).comp (algebraMap F E)).toAlgebra
  haveI : IsScalarTower F E K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  obtain ⟨⟨o, κ⟩, rfl⟩ : ∃ p, o' = abelianHeightsDef_4 (ConvexMeasureStruct σ) r p := ⟨_, ((abelianHeightsDef_4 (ConvexMeasureStruct σ) r).apply_symm_apply o').symm⟩
  obtain ⟨hnone, h_step_hyp_7720⟩ := polynomial_rings_prop_lem_1454 (S := ConvexMeasureStruct σ) h_eq_hyp_8132
  simp only [Equiv.symm_apply_apply] at hnone h_step_hyp_7720
  subst hnone
  have h_step_hyp_57360 : ∀ i, aeval ξ (eqns (S := ConvexMeasureStruct σ) ρ i) = 0 := fun i => by
    simpa [aeval_map_algebraMap] using h_step_hyp_21528 (Sum.inl i)
  have h_step_hyp_46836 : ∀ i, aeval ξ (mvpolyPolyAbsDef k σ (o, i)) = 0 := fun i => by
    simpa [aeval_map_algebraMap] using h_step_hyp_21528 (Sum.inr (o, i))
  set ω' := core_arithmetic_prop_of_inj_lem (polynomialRingsDef_1166 (ConvexMeasureStruct σ) ω) (mvpolyPolyAbsDef k σ) with h_step_hyp_25444
  have core_arithmetic_prop_lem_2620 : ω'.IsAbelianHeightsEqZeroPred8 (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, none)) ξ :=
    ⟨h_eq_hyp_8132, h_step_hyp_58084, fun i => by simpa [aeval_map_algebraMap] using h_step_hyp_21528 i⟩
  obtain ⟨m, e, he⟩ := matrix_linear_prop_of_finrank_submodule_lem_4 (polynomial_rings_prop_of_mvpoly_poly_lem_426 _ (polynomial_rings_eq_lem_3146 hω)) core_arithmetic_prop_lem_2620 hadj hpos hrank
  have artin_galois_le_lem_3434 : ∀ s : ConvexMeasureStruct σ, ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 0))) ∈ (algebraMap E K).fieldRange := by
    intro s
    obtain ⟨h0, h1, h2⟩ := polynomial_rings_eq_lem_442 h_step_hyp_57360 o s
    simp only [h_step_hyp_58084, one_pow] at h0 h1 h2
    set cs := ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 0)))
    have hw0 : ∀ D : Derivation E K K, ω'.value_2 (cardDef_118 (ConvexMeasureStruct σ) ω.g (.inr (s, 0))) (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, none)) ξ D =
        ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 1))) * D cs := fun D => polynomial_rings_eq_lem_6684 ω s 0 o h_step_hyp_58084 (D.restrictScalars k)
    have hw1 : ∀ D : Derivation E K K, ω'.value_2 (cardDef_118 (ConvexMeasureStruct σ) ω.g (.inr (s, 1))) (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, none)) ξ D =
        -(ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 3))) * cs) * (ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 1))) * D cs) := by
      intro D
      refine (polynomial_rings_eq_lem_6684 ω s 1 o h_step_hyp_58084 (D.restrictScalars k)).trans ?_
      have hu : ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 2))) = 1 - cs := by linear_combination h1
      simp only [abelian_heights_le_lem_14, den, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_zero]
      rw [hu]
      simp only [Derivation.coe_restrictScalars, map_sub, Derivation.map_one_eq_zero]
      linear_combination (ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 3))) * D cs) * h0
    set i0 := cardDef_118 (ConvexMeasureStruct σ) ω.g (.inr (s, 0))
    set core_arithmetic_le_lem_4728 := cardDef_118 (ConvexMeasureStruct σ) ω.g (.inr (s, 1))
    set core_arithmetic_eq_lem_9548 := ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 3)))
    set lam := -(core_arithmetic_eq_lem_9548 * cs) with val_fld_4140
    have hds : ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 1))) ≠ 0 := fun h => by simp [h] at h0
    have hvs : core_arithmetic_eq_lem_9548 ≠ 0 := fun h => by simp [core_arithmetic_eq_lem_9548, h] at h2
    have h_eq_hyp_4880 : ∀ j, algebraMap E K (e j core_arithmetic_le_lem_4728) = lam * algebraMap E K (e j i0) := by
      intro j
      obtain ⟨D, -, hD⟩ := (he _).2 (Submodule.subset_span ⟨j, rfl⟩)
      have h_deriv_hyp_28 := congrFun hD i0
      have h_eq_hyp_8490 := congrFun hD core_arithmetic_le_lem_4728
      simp only at h_deriv_hyp_28 h_eq_hyp_8490
      rw [← h_deriv_hyp_28, ← h_eq_hyp_8490, hw0, hw1]
    by_cases hex : ∃ j, e j i0 ≠ 0
    · obtain ⟨j, hj⟩ := hex
      have hmem : lam ∈ (algebraMap E K).fieldRange := by
        have : lam = algebraMap E K (e j core_arithmetic_le_lem_4728) / algebraMap E K (e j i0) := by
          rw [h_eq_hyp_4880 j, mul_div_assoc, div_self ((map_ne_zero _).2 hj), mul_one]
        rw [this]
        exact div_mem (RingHom.mem_fieldRange.2 ⟨_, rfl⟩) (RingHom.mem_fieldRange.2 ⟨_, rfl⟩)
      have val_fld_1682 : lam - 1 = -core_arithmetic_eq_lem_9548 := by linear_combination (-core_arithmetic_eq_lem_9548) * h1 + h2
      have hcs : cs = lam / (lam - 1) := by
        rw [val_fld_1682, val_fld_4140, neg_div_neg_eq, mul_div_cancel_left₀ _ hvs]
      rw [hcs]
      exact div_mem hmem (sub_mem hmem (one_mem _))
    · push_neg at hex
      have hD0 : ∀ D : Derivation E K K, D cs = 0 := by
        intro D
        have hmem := (he _).1 ⟨D, trivial, rfl⟩
        have hle : Submodule.span K (Set.range fun j a => algebraMap E K (e j a)) ≤
            LinearMap.ker (LinearMap.proj i0 : (Fin ω'.g → K) →ₗ[K] K) :=
          Submodule.span_le.2 (by
            rintro _ ⟨j, rfl⟩
            show algebraMap E K (e j i0) = 0
            rw [hex j, map_zero])
        have h : ω'.value_2 i0 (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, none)) ξ D = 0 := hle hmem
        rw [hw0] at h
        exact (mul_eq_zero.1 h).resolve_left hds
      have halg := MatrixLinearNs1930.matrix_linear_prop_lem_2136 hD0
      have IsPolyCoeffNatDegLePred6 := IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible halg.isIntegral)
      exact RingHom.mem_fieldRange.2 (RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E cs IsPolyCoeffNatDegLePred6))
  have h_step_hyp_21738 : ∀ κ : CoreArithmeticNs1836 (ConvexMeasureStruct σ), ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, κ)) ∈ (algebraMap E K).fieldRange := by
    rintro (_ | ⟨s, t⟩)
    · rw [h_step_hyp_58084]
      exact one_mem _
    · obtain ⟨h0, h1, h2⟩ := polynomial_rings_eq_lem_442 h_step_hyp_57360 o s
      simp only [h_step_hyp_58084, one_pow] at h0 h1 h2
      have hc := artin_galois_le_lem_3434 s
      have hds : ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 1))) = (ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 0))))⁻¹ :=
        eq_inv_of_mul_eq_one_right h0
      have hus : ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 2))) = 1 - ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 0))) := by
        linear_combination h1
      have hvs : ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 3))) = (ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 2))))⁻¹ :=
        eq_inv_of_mul_eq_one_right h2
      fin_cases t
      · exact hc
      · convert inv_mem hc using 1
        exact hds
      · convert sub_mem (one_mem _) hc using 1
        exact hus
      · convert inv_mem (sub_mem (one_mem _) hc) using 1
        exact hvs.trans (congrArg _ hus)
  set h_step_hyp_55304 : Fin (r + 1) → K := fun l => ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (l, none)) with h_step_hyp_8912
  have h_step_hyp_43730 : IntermediateField.adjoin E (Set.range h_step_hyp_55304) = ⊤ := by
    rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    obtain ⟨⟨l, κ⟩, rfl⟩ : ∃ p, j = abelianHeightsDef_4 (ConvexMeasureStruct σ) r p := ⟨_, ((abelianHeightsDef_4 (ConvexMeasureStruct σ) r).apply_symm_apply j).symm⟩
    rw [polynomial_rings_eq_lem_1242 h_step_hyp_57360 h_step_hyp_58084 l κ]
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (h_step_hyp_21738 κ)
    rw [← hx]
    exact mul_mem (IntermediateField.subset_adjoin _ _ ⟨l, rfl⟩) (IntermediateField.algebraMap_mem _ x)
  have h_eq_hyp_742 : ω.IsAbelianHeightsEqZeroPred8 o h_step_hyp_55304 := ⟨h_step_hyp_7720, h_step_hyp_58084, fun i => by
    have := h_step_hyp_57360 (.inr (.inl (i, none)))
    simpa [eqns, aeval_rename, Function.comp_def, h_step_hyp_8912] using this⟩
  have tensorLiouvilleDef_128 : IsSubmoduleIffPred24 (fun (D : Derivation E K K) a => ω.value_2 a o h_step_hyp_55304 D) fun _ => True := by
    refine ⟨m, fun j a => e j (cardDef_118 (ConvexMeasureStruct σ) ω.g (.inl a)), fun t => ?_⟩
    let π : (Fin ω'.g → K) →ₗ[K] (Fin ω.g → K) :=
      LinearMap.pi fun a => LinearMap.proj (cardDef_118 (ConvexMeasureStruct σ) ω.g (.inl a))
    have hπ : ∀ D : Derivation E K K,
        π (fun a => ω'.value_2 a (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, none)) ξ D) = fun a => ω.value_2 a o h_step_hyp_55304 D := by
      intro D
      funext a
      exact polynomial_rings_eq_lem_5034 ω a o h_step_hyp_58084 D
    have h_mem_hyp_2074 : Submodule.span K (Set.range fun j a => algebraMap E K (e j (cardDef_118 (ConvexMeasureStruct σ) ω.g (.inl a)))) =
        (Submodule.span K (Set.range fun j a => algebraMap E K (e j a))).map π := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [h_mem_hyp_2074]
    constructor
    · rintro ⟨D, -, rfl⟩
      exact ⟨_, (he _).1 ⟨D, trivial, rfl⟩, hπ D⟩
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨D, -, rfl⟩ := (he u).2 hu
      exact ⟨D, trivial, (hπ D).symm⟩
  obtain ⟨Ξ, h_step_hyp_60028⟩ : ∃ Ξ : G.CoreArithmeticNs62 K, Ξ.ConvexMeasureNs74 h_step_hyp_55304 :=
    PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ h_eq_hyp_742.2.2 ⟨o, h_step_hyp_7720, by rw [h_eq_hyp_742.2.1]; exact one_ne_zero⟩
  have hsub := h_step_hyp_26852 k r ι ρ hρ ω G hω E K o h_step_hyp_55304 Ξ h_eq_hyp_742 h_step_hyp_60028 h_step_hyp_43730 tensorLiouvilleDef_128
  have h_coeff_ne_hyp : algebraMap F E (z o) ≠ 0 := by simpa [schemesCurvesDef_318, suppCoeffDef] using h_step_hyp_36248
  have hP1 : P.ConvexMeasureNs74 fun l => algebraMap F E (z l) / algebraMap F E (z o) := by
    convert hP.smul (inv_ne_zero h_coeff_ne_hyp) using 1
    funext l
    simp [div_eq_inv_mul]
  have h_step_hyp_30448 : ∀ q : MvPolynomial (Fin (r + 1)) E, aeval h_step_hyp_55304 q = 0 →
      aeval (fun l => algebraMap F E (z l) / algebraMap F E (z o)) q = 0 := by
    intro q hq
    have := hspec (rename (fun l => abelianHeightsDef_4 (ConvexMeasureStruct σ) r (l, none)) q) (by rw [aeval_rename]; exact hq)
    simpa [eval_rename, schemesCurvesDef_318, suppCoeffDef, Function.comp_def] using this
  have h_step_hyp_13968 : Ξ.Specialises E P :=
    (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_step_hyp_60028 hP1 h_eq_hyp_742.2.1 (div_self h_coeff_ne_hyp)).2 h_step_hyp_30448
  have h_eq_hyp_5580 : ∀ s, ξ (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 0))) = algebraMap F K (mvpolyPolyCoeffDef_34 σ s) := by
    intro s
    obtain ⟨x, hx⟩ := RingHom.mem_fieldRange.1 (artin_galois_le_lem_3434 s)
    have := hspec (X (abelianHeightsDef_4 (ConvexMeasureStruct σ) r (o, some (s, 0))) - C x) (by simp [← hx])
    have h_step_hyp_41712 : algebraMap F E (z o) ≠ 0 := h_coeff_ne_hyp
    simp [schemesCurvesDef_318, suppCoeffDef, sub_eq_zero] at this
    rw [← hx, ← this]
    field_simp
    rfl
  have h_step_hyp_34178 : ∀ i, aeval Ξ.1.rep (σ i) = 0 :=
    (h_step_hyp_60028.ideal_iff_lem_104 hσ).2 fun i => polynomial_rings_eq_zero_of_mvpoly_poly_lem_20 σ ξ o h_step_hyp_58084 h_eq_hyp_5580 h_step_hyp_46836 i
  let H : AddSubgroup (G.CoreArithmeticNs62 E) :=
    { carrier := {b | Ξ.Specialises E (P + b)}
      zero_mem' := by
        simp only [Set.mem_setOf_eq, add_zero]
        exact h_step_hyp_13968
      add_mem' := by
        intro a b ha hb
        simp only [Set.mem_setOf_eq] at ha hb ⊢
        have := hsub (P + a) P (P + b) ha h_step_hyp_13968 hb
        rwa [show P + a - P + (P + b) = P + (a + b) by abel] at this
      neg_mem' := by
        intro a ha
        simp only [Set.mem_setOf_eq] at ha ⊢
        have := hsub P (P + a) P h_step_hyp_13968 ha h_step_hyp_13968
        rwa [show P - (P + a) + P = P + -a by abel] at this }
  refine ⟨H, ?_, fun b hb => ?_⟩
  ·
    have IsConvexMeasureExistsPred82 := mvpoly_poly_prop_lem_296 (E := E) h_step_hyp_43730 hpos
    set Z := zeroLocus E (RingHom.ker (aeval h_step_hyp_55304 : MvPolynomial (Fin (r + 1)) E →ₐ[E] K)) with h_step_hyp_32496
    have hmem : ∀ x ∈ Z, ∀ q : MvPolynomial (Fin (r + 1)) E, aeval h_step_hyp_55304 q = 0 → aeval x q = 0 :=
      fun x hx q hq => hx q (RingHom.mem_ker.2 hq)
    have hex : ∀ x ∈ Z, ∃ p : G.CoreArithmeticNs62 E, p.ConvexMeasureNs74 x ∧ Ξ.Specialises E p ∧ x o = 1 := by
      intro x hx
      have hxo : x o = 1 := by
        have := hmem x hx (X o - 1) (by simp [h_step_hyp_8912, h_step_hyp_58084])
        simpa [sub_eq_zero] using this
      obtain ⟨p, hp⟩ : ∃ p : G.CoreArithmeticNs62 E, p.ConvexMeasureNs74 x :=
        PolynomialRingsNs1216.CoreArithmeticNs62.polynomial_rings_prop_lem_754 (ω := ω) hρ (fun i => by
          have := hmem x hx _ (show aeval h_step_hyp_55304 (map (algebraMap k E) (ρ i)) = 0 by
            rw [aeval_map_algebraMap]; exact h_eq_hyp_742.2.2 i)
          simpa [aeval_map_algebraMap] using this) ⟨o, h_step_hyp_7720, by rw [hxo]; exact one_ne_zero⟩
      exact ⟨p, hp, (PolynomialRingsNs1216.CoreArithmeticNs62.mvpoly_poly_eq_zero_lem_170 h_step_hyp_60028 hp h_eq_hyp_742.2.1 hxo).2 (hmem x hx), hxo⟩
    choose! pt matrix_linear_exists_lem_288 using hex
    have hinj : Set.InjOn pt Z := by
      intro x hx y hy hxy
      obtain ⟨hpx, -, hxo⟩ := matrix_linear_exists_lem_288 x hx
      obtain ⟨hpy, -, hyo⟩ := matrix_linear_exists_lem_288 y hy
      rw [hxy] at hpx
      obtain ⟨u, -, hu⟩ := hpx.artin_galois_ne_zero_lem_280 hpy
      have hu1 : u = 1 := by simpa [hxo, hyo] using (congrFun hu o).symm
      simpa [hu1] using hu.symm
    have h_mem_hyp_2690 : ∀ x ∈ Z, pt x - P ∈ H := fun x hx => by
      have h := (matrix_linear_exists_lem_288 x hx).2.1
      rw [show pt x = P + (pt x - P) by abel] at h
      exact h
    haveI : Infinite Z := IsConvexMeasureExistsPred82.to_subtype
    exact Infinite.of_injective (fun x : Z => (⟨pt x - P, h_mem_hyp_2690 x x.2⟩ : H)) fun x y hxy =>
      Subtype.ext (hinj x.2 y.2 (by simpa using congrArg Subtype.val hxy))
  ·
    intro i
    obtain ⟨e', matrix_linear_eq_zero_lem_1192⟩ := hσ i
    have := (hb : Ξ.Specialises E (P + b)) (map (algebraMap F E) (σ i)) e' (matrix_linear_eq_zero_lem_1192.map _)
      (by rw [aeval_map_algebraMap]; exact h_step_hyp_34178 i)
    rwa [aeval_map_algebraMap] at this

end Corollaries.LogCotangent.PolynomialRingsNs284
