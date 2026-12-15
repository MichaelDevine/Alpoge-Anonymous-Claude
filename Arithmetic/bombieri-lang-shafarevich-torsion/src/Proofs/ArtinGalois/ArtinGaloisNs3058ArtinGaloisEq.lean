import Mathlib
import Proofs.AbelianHeights.FAbelianHeightsEq
import Proofs.AbelianHeights.AbelianHeightsNs270AbelianHeightsNe
import Proofs.AbelianHeights.CAbelianHeightsEqPart2
import Proofs.ArtinGalois.ArtinGaloisMainNsMainArtinGaloisStruct126

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.F.ArtinGaloisNs3058

open AbelianHeightsNs446 AbelianHeightsNs446.F Polynomial WeierstrassCurve.Affine

noncomputable section

set_option linter.unusedSectionVars false

variable {K : Type} [Field K] [NumberField K] {W : WeierstrassCurve K}

local notation "AlgClosureLoc6" => AlgebraicClosure K
local notation "φ" => algebraMap K (AlgebraicClosure K)

theorem artin_galois_eq_lem_8946 : @Algebra.IsAlgebraic ℚ AlgClosureLoc6 _ _ DivisionRing.toRatAlgebra := by
  have h := Algebra.IsAlgebraic.trans ℚ K AlgClosureLoc6
  convert h

theorem artin_galois_eq_lem_2472 : @IsAlgClosure ℚ AlgClosureLoc6 _ _ DivisionRing.toRatAlgebra _ := ⟨inferInstance, artin_galois_eq_lem_8946⟩

theorem artin_galois_prop_lem_3060 (X : IntermediateField ℚ AlgClosureLoc6) :
    Normal ℚ (IntermediateField.normalClosure ℚ X AlgClosureLoc6) := by
  have := artin_galois_eq_lem_2472 (K := K)
  have hN : @Normal ℚ AlgClosureLoc6 _ _ DivisionRing.toRatAlgebra := IsAlgClosure.normal _ _
  exact normalClosure.normal ℚ X AlgClosureLoc6

theorem galois_prop_lem_6 (X : IntermediateField ℚ AlgClosureLoc6) :
    IsGalois ℚ (IntermediateField.normalClosure ℚ X AlgClosureLoc6) := by
  have := artin_galois_eq_lem_2472 (K := K)
  have hS : @Algebra.IsSeparable ℚ AlgClosureLoc6 _ _ DivisionRing.toRatAlgebra := IsAlgClosure.separable _ _
  have := Algebra.isSeparable_tower_bot_of_isSeparable ℚ (IntermediateField.normalClosure ℚ X AlgClosureLoc6) AlgClosureLoc6
  have := artin_galois_prop_lem_3060 X
  exact IsGalois.mk

theorem artin_galois_finite_lem_42 (S S' : Set AlgClosureLoc6) (hS : S.Finite) (hS' : S'.Finite) :
    FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K AlgClosureLoc6) ∪ S ∪ S')) := by
  have := artin_galois_eq_lem_8946 (K := K)
  have : Finite S := hS
  have : Finite S' := hS'
  rw [IntermediateField.adjoin_union, IntermediateField.adjoin_union]
  have h1 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S) :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have h_eq_hyp_8490 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ S') :=
    IntermediateField.finiteDimensional_adjoin (fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral)
  have h2 : FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range (algebraMap K AlgClosureLoc6))) := by
    have e : IntermediateField.adjoin ℚ (Set.range (algebraMap K AlgClosureLoc6)) =
        (algebraMap K AlgClosureLoc6).toRatAlgHom.fieldRange := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨a, rfl⟩
        exact ⟨a, rfl⟩
      · rintro _ ⟨a, rfl⟩
        exact IntermediateField.subset_adjoin _ _ ⟨a, rfl⟩
    rw [e]
    exact LinearEquiv.finiteDimensional (AlgEquiv.ofInjectiveField _).toLinearEquiv
  infer_instance

theorem matrix_linear_eventually_of_ideal_lem (fr : Frame W) (T : ArtinGaloisNs1088 W) {x : AlgClosureLoc6}
    (hx : x ∈ Set.range (algebraMap K AlgClosureLoc6) ∪ Set.range fr.e ∪ {fr.s, fr.artinGaloisDef_204.s, fr.artinGaloisDef_514.s,
      wittSubspaceDef_1026 (fr.IsConvexMeasureExistsPred2 T), absDef_186 (fr.IsConvexMeasureExistsPred2 T), wittSubspaceDef_1026 (fr.artinGaloisDef_204.IsConvexMeasureExistsPred2 T), absDef_186 (fr.artinGaloisDef_204.IsConvexMeasureExistsPred2 T), wittSubspaceDef_1026 (fr.artinGaloisDef_514.IsConvexMeasureExistsPred2 T),
      absDef_186 (fr.artinGaloisDef_514.IsConvexMeasureExistsPred2 T)}) : x ∈ SchemesCurvesNs922 fr T :=
  IntermediateField.le_normalClosure _ (IntermediateField.subset_adjoin _ _ hx)

theorem artin_galois_eq_lem_1962 (fr : Frame W) (T : ArtinGaloisNs1088 W) : FiniteDimensional ℚ (SchemesCurvesNs922 fr T) := by
  have := artin_galois_finite_lem_42 (Set.range fr.e) ({fr.s, fr.artinGaloisDef_204.s, fr.artinGaloisDef_514.s, wittSubspaceDef_1026 (fr.IsConvexMeasureExistsPred2 T), absDef_186 (fr.IsConvexMeasureExistsPred2 T),
    wittSubspaceDef_1026 (fr.artinGaloisDef_204.IsConvexMeasureExistsPred2 T), absDef_186 (fr.artinGaloisDef_204.IsConvexMeasureExistsPred2 T), wittSubspaceDef_1026 (fr.artinGaloisDef_514.IsConvexMeasureExistsPred2 T), absDef_186 (fr.artinGaloisDef_514.IsConvexMeasureExistsPred2 T)} : Set AlgClosureLoc6)
    (Set.finite_range _) (Set.toFinite _)
  unfold SchemesCurvesNs922
  infer_instance

theorem artin_galois_eq_lem_4904 (fr : Frame W) (T : ArtinGaloisNs1088 W) : NumberField (SchemesCurvesNs922 fr T) :=
  { to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ (SchemesCurvesNs922 fr T)).injective
    to_finiteDimensional := artin_galois_eq_lem_1962 fr T }

theorem poly_galois_exists_lem (fr : Frame W) (T : ArtinGaloisNs1088 W) : IsGalois ℚ (SchemesCurvesNs922 fr T) := by
  unfold SchemesCurvesNs922
  exact galois_prop_lem_6 _

theorem linear_recurrence_mem_of_coeff_val_lem (fr : Frame W) (y : AlgClosureLoc6)
    (hy : y ∈ W.twoTorsionPolynomial.toPoly.rootSet AlgClosureLoc6) : ∃ i, y = fr.e i := by
  have h := ((mem_rootSet).1 hy).2
  simp only [Cubic.toPoly, WeierstrassCurve.twoTorsionPolynomial, map_add, map_mul, map_pow, aeval_C,
    aeval_X, map_ofNat] at h
  have hb2 : φ W.b₂ = φ W.a₁ ^ 2 + 4 * φ W.a₂ := by
    simp only [WeierstrassCurve.b₂, map_add, map_mul, map_pow, map_ofNat]
  have h_step_hyp_38566 : φ W.b₄ = 2 * φ W.a₄ + φ W.a₁ * φ W.a₃ := by
    simp only [WeierstrassCurve.b₄, map_add, map_mul, map_ofNat]
  have h_step_hyp_34224 : φ W.b₆ = φ W.a₃ ^ 2 + 4 * φ W.a₆ := by
    simp only [WeierstrassCurve.b₆, map_add, map_mul, map_pow, map_ofNat]
  obtain ⟨v2, matrix_linear_le_lem_1238, v6⟩ := AbelianHeightsNs446.C.AbelianHeightsNs270.abelian_heights_eq_lem_2198 fr
  rw [hb2, h_step_hyp_38566, h_step_hyp_34224, v2, matrix_linear_le_lem_1238, v6] at h
  have h3 : 4 * ((y - fr.e 0) * ((y - fr.e 1) * (y - fr.e 2))) = 0 := by linear_combination h
  rcases mul_eq_zero.1 h3 with h4 | h4
  · norm_num at h4
  rcases mul_eq_zero.1 h4 with h5 | h5
  · exact ⟨0, sub_eq_zero.1 h5⟩
  rcases mul_eq_zero.1 h5 with core_arithmetic_eq_lem_23628 | core_arithmetic_eq_lem_23628
  · exact ⟨1, sub_eq_zero.1 core_arithmetic_eq_lem_23628⟩
  · exact ⟨2, sub_eq_zero.1 core_arithmetic_eq_lem_23628⟩

theorem artin_galois_mem_lem_74 (fr : Frame W) (T : ArtinGaloisNs1088 W) (x : AlgClosureLoc6) (hx : x ∈ CoreArithmeticNs2718 W) : x ∈ SchemesCurvesNs922 fr T := by
  let X := IntermediateField.adjoin ℚ (Set.range (algebraMap K AlgClosureLoc6) ∪ Set.range fr.e ∪
    {fr.s, fr.artinGaloisDef_204.s, fr.artinGaloisDef_514.s, wittSubspaceDef_1026 (fr.IsConvexMeasureExistsPred2 T), absDef_186 (fr.IsConvexMeasureExistsPred2 T), wittSubspaceDef_1026 (fr.artinGaloisDef_204.IsConvexMeasureExistsPred2 T), absDef_186 (fr.artinGaloisDef_204.IsConvexMeasureExistsPred2 T),
      wittSubspaceDef_1026 (fr.artinGaloisDef_514.IsConvexMeasureExistsPred2 T), absDef_186 (fr.artinGaloisDef_514.IsConvexMeasureExistsPred2 T)})
  let X' : IntermediateField K AlgClosureLoc6 := X.toSubfield.toIntermediateField
    (fun r => IntermediateField.subset_adjoin _ _ (Or.inl (Or.inl ⟨r, rfl⟩)))
  have h1 : ∀ y, y ∈ X → y ∈ X' := fun y h => h
  have h2 : ∀ y, y ∈ X' → y ∈ X := fun y h => h
  have hle : CoreArithmeticNs2718 W ≤ X' := by
    unfold CoreArithmeticNs2718
    rw [IntermediateField.adjoin_le_iff]
    intro y hy
    obtain ⟨i, rfl⟩ := linear_recurrence_mem_of_coeff_val_lem fr y hy
    exact h1 _ (IntermediateField.subset_adjoin ℚ _ (Or.inl (Or.inr ⟨i, rfl⟩)))
  exact IntermediateField.le_normalClosure X (h2 _ (hle hx))

theorem artin_galois_eq_lem_9128 [W.IsElliptic] (E : IntermediateField ℚ AlgClosureLoc6) (fr' : Frame W) (T : ArtinGaloisNs1088 W)
    (hl : fr'.lam ∈ E) (hx : wittSubspaceDef_1026 (fr'.IsConvexMeasureExistsPred2 T) ∈ E) (hy : absDef_186 (fr'.IsConvexMeasureExistsPred2 T) ∈ E) :
    ∃ core_arithmetic_le_lem_1384 : (CoreArithmeticNs2748 (⟨fr'.lam, hl⟩ : E)).toAffine.Point, addOrderOf core_arithmetic_le_lem_1384 = addOrderOf T ∧
      ((wittSubspaceDef_1026 core_arithmetic_le_lem_1384 : E) : AlgClosureLoc6) = wittSubspaceDef_1026 (fr'.IsConvexMeasureExistsPred2 T) ∧ ((absDef_186 core_arithmetic_le_lem_1384 : E) : AlgClosureLoc6) = absDef_186 (fr'.IsConvexMeasureExistsPred2 T) := by
  classical
  obtain ⟨_, matrix_linear_le_lem_250, hbij⟩ := AbelianHeightsNs446.C.abelian_heights_eq_lem_3244 K W fr'
  have h_step_hyp_30152 : addOrderOf (fr'.IsConvexMeasureExistsPred2 T) = addOrderOf T :=
    addOrderOf_injective (AddMonoidHom.mk' fr'.IsConvexMeasureExistsPred2 matrix_linear_le_lem_250) hbij.1 T
  obtain ⟨m, hm, hms⟩ := AbelianHeightsNs446.C.abelian_heights_eq_lem_282 E AlgClosureLoc6 (algebraMap E AlgClosureLoc6) ⟨fr'.lam, hl⟩
  rw [← h_step_hyp_30152]
  generalize fr'.IsConvexMeasureExistsPred2 T = P at hx hy ⊢
  cases P with
  | zero =>
    refine ⟨0, ?_, rfl, rfl⟩
    show addOrderOf (0 : (CoreArithmeticNs2748 (⟨fr'.lam, hl⟩ : E)).toAffine.Point) = addOrderOf (0 : (CoreArithmeticNs2748 fr'.lam).toAffine.Point)
    simp
  | some x y h =>
    have hW : (CoreArithmeticNs2748 (⟨fr'.lam, hl⟩ : E)).toAffine.map (algebraMap E AlgClosureLoc6) = (CoreArithmeticNs2748 fr'.lam).toAffine := by
      ext <;> simp [CoreArithmeticNs2748, polynomial_rings_le_lem_2]
    have h' : (CoreArithmeticNs2748 (⟨fr'.lam, hl⟩ : E)).toAffine.Nonsingular ⟨x, hx⟩ ⟨y, hy⟩ := by
      refine ((CoreArithmeticNs2748 (⟨fr'.lam, hl⟩ : E)).toAffine.map_nonsingular (algebraMap E AlgClosureLoc6).injective
        ⟨x, hx⟩ ⟨y, hy⟩).1 ?_
      rw [hW]
      exact h
    refine ⟨.some ⟨x, hx⟩ ⟨y, hy⟩ h', ?_, rfl, rfl⟩
    obtain ⟨_, he⟩ := hms ⟨x, hx⟩ ⟨y, hy⟩ h'
    rw [← addOrderOf_injective m hm, he]
    rfl

end

end AbelianHeightsNs446.F.ArtinGaloisNs3058

namespace AbelianHeightsNs446.F

open AbelianHeightsNs446.F.ArtinGaloisNs3058

theorem artin_galois_mem_lem_450 : GaloisStruct24 := by
  intro K _ _ W _ N T hS fr
  refine ⟨artin_galois_eq_lem_4904 fr T, poly_galois_exists_lem fr T, fun x hx => artin_galois_mem_lem_74 fr T x hx, ?_⟩
  intro fr' h_sum_eq_hyp_18
  have he : ∀ j, fr.e j ∈ SchemesCurvesNs922 fr T := fun j => matrix_linear_eventually_of_ideal_lem fr T (Or.inl (Or.inr ⟨j, rfl⟩))
  have key : ∀ fr' : Frame W, (∀ j, fr'.e j ∈ SchemesCurvesNs922 fr T) → wittSubspaceDef_1026 (fr'.IsConvexMeasureExistsPred2 T) ∈ SchemesCurvesNs922 fr T →
      absDef_186 (fr'.IsConvexMeasureExistsPred2 T) ∈ SchemesCurvesNs922 fr T →
      ∃ (hl : fr'.lam ∈ SchemesCurvesNs922 fr T) (core_arithmetic_le_lem_1384 : (CoreArithmeticNs2748 (⟨fr'.lam, hl⟩ : SchemesCurvesNs922 fr T)).toAffine.Point),
        addOrderOf core_arithmetic_le_lem_1384 = N ∧ ((wittSubspaceDef_1026 core_arithmetic_le_lem_1384 : SchemesCurvesNs922 fr T) : AlgebraicClosure K) = wittSubspaceDef_1026 (fr'.IsConvexMeasureExistsPred2 T) ∧
          ((absDef_186 core_arithmetic_le_lem_1384 : SchemesCurvesNs922 fr T) : AlgebraicClosure K) = absDef_186 (fr'.IsConvexMeasureExistsPred2 T) := by
    intro fr' matrix_linear_eq_zero_lem_1192 hx hy
    have hl : fr'.lam ∈ SchemesCurvesNs922 fr T := div_mem (sub_mem (matrix_linear_eq_zero_lem_1192 2) (matrix_linear_eq_zero_lem_1192 0)) (sub_mem (matrix_linear_eq_zero_lem_1192 1) (matrix_linear_eq_zero_lem_1192 0))
    obtain ⟨core_arithmetic_le_lem_1384, h1, h2, h3⟩ := artin_galois_eq_lem_9128 (SchemesCurvesNs922 fr T) fr' T hl hx hy
    exact ⟨hl, core_arithmetic_le_lem_1384, h1.trans hS.2.1, h2, h3⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_sum_eq_hyp_18
  rcases h_sum_eq_hyp_18 with rfl | rfl | rfl
  · exact key _ he (matrix_linear_eventually_of_ideal_lem _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      (matrix_linear_eventually_of_ideal_lem _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
  · exact key _ (fun j => he _) (matrix_linear_eventually_of_ideal_lem _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))
      (matrix_linear_eventually_of_ideal_lem _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))))
  · exact key _ (fun j => he _)
      (matrix_linear_eventually_of_ideal_lem _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))))))
      (matrix_linear_eventually_of_ideal_lem _ T (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))))))

theorem artin_galois_eq_lem_7430 : PolyCoeffSumStruct := by
  intro K _ _ W _ N T hS fr n hn g hg
  have matrix_linear_le_lem_250 : AbelianHeightsNs446.F.ArtinGaloisMainNs.ArtinGaloisStruct126 := fun K _ _ W _ fr => (AbelianHeightsNs446.C.abelian_heights_eq_lem_3244 K W fr).2.1
  rw [← InfiniteGalois.fixedField_fixingSubgroup (CoreArithmeticNs2718 W), IntermediateField.mem_fixedField_iff]
  intro σ hσ
  rw [IntermediateField.mem_fixingSubgroup_iff] at hσ
  have he : ∀ j, σ (fr.e j) = fr.e j := fun j => hσ _ (fr.poly_mem_lem_46 j)
  have h_step_hyp_31686 : g.map (σ : AlgebraicClosure K →+* AlgebraicClosure K) = g := by
    ext i
    rw [Polynomial.coeff_map]
    exact hσ _ (hg i)
  have key : ∀ a, σ (g.eval a) = g.eval (σ a) := fun a => by
    conv_rhs => rw [← h_step_hyp_31686]
    rw [Polynomial.eval_map]
    exact (Polynomial.eval₂_at_apply (p := g) (σ : AlgebraicClosure K →+* AlgebraicClosure K) a).symm
  have e1 := AddEquiv.map_finsum_mem σ.toRingEquiv.toAddEquiv (fun Q => g.eval (wittSubspaceDef_1026 Q))
    (AbelianHeightsNs446.F.ArtinGaloisMainNs.artin_galois_finite_lem_30 matrix_linear_le_lem_250 hS fr hn)
  change σ.toRingEquiv.toAddEquiv (∑ᶠ S ∈ abelianHeightsDef_522 fr.lam (fr.ArtinGaloisNs2926 N T n), g.eval (wittSubspaceDef_1026 S)) = _
  rw [e1]
  apply finsum_mem_eq_of_bijOn (AbelianHeightsNs446.F.ArtinGaloisMainNs.conj σ (AbelianHeightsNs446.F.ArtinGaloisMainNs.artin_galois_eq_lem_5136 fr σ he))
    (AbelianHeightsNs446.F.ArtinGaloisMainNs.artin_galois_prop_lem_1812 matrix_linear_le_lem_250 hS fr n σ he)
  intro Q _
  rw [AbelianHeightsNs446.F.ArtinGaloisMainNs.artin_galois_eq_lem_5312]
  exact key _

end AbelianHeightsNs446.F
