module
public import Proofs.ArtinGalois.SchemeSettingAttributeArtinGaloisEq
public import Proofs.WittSubspace.CorollariesInfPlaceProd

@[expose] public section

namespace Arithmetic2.V.SchemeSetting

open AlgebraicGeometry NumberField Module SchemesCurvesNs610

attribute [-instance] SchemesCurvesNs610.witt_eq_lem_2

theorem artin_galois_prop_lem_2824 (h_step_hyp_4060 : IsArtinGaloisEqPred300) (h_step_hyp_23014 : IsIdealProdExistsPred) :
    SchemesCurvesNs636 idealSchemeDef_44 :=
  fun y => ⟨h_step_hyp_4060 y, h_step_hyp_23014 y⟩

private theorem log_le_lem_490 {F : Type} [Field F] [NumberField F] (x : F) : 0 ≤ AbcStatement.logarithmicRadical x :=
  div_nonneg (finsum_nonneg fun _ => finsum_nonneg fun _ => Real.log_natCast_nonneg _)
    (Nat.cast_nonneg _)

private theorem discr_abs_le_lem_22 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |discr K| := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

theorem artin_galois_prop_of_supp_lem (h_step_hyp_53164 : SchemesCurvesNs636 idealSchemeDef_44)
    (h_eq_hyp_862 : ∀ i,
      schemesCurvesDef_468.IsMvpolyPolyIdealExistsPred140 idealSchemeDef_44 0 (schemesCurvesDef_450 i))
    (h_eq_hyp_3940 : ArtinGaloisStruct406) (h_step_hyp_44320 : ArtinGaloisStruct620) (h_step_hyp_33766 : ArtinGaloisStruct456)
    (zmodZmodDef_144 : ∀ (F : Type) [Field F] [Algebra ℚ F] (P : schemesCurvesDef_468.CoreArithmeticNs62 F)
      (s : schemesCurvesDef_468.X.presheaf.stalk P.pt) (x : F),
      algebraMap _ schemesCurvesDef_468.K s = mvpolyPolyDef_254 →
      P.iso ((schemesCurvesDef_468.X.residue P.pt).hom s) = x → x ≠ 0 → x ≠ 1 →
      P.pt ∉ idealSchemeDef_44.support)
    (hRoot : IsPolyExistsPred24) (h_step_hyp_50236 : LogHeightStruct2) (h_step_hyp_32852 : DiscrFinrankLogStruct34) :
    IsArtinGaloisEqPred114 := by
  intro hV ε hε d
  set ε' : ℝ := ε / (1 + ε) with hε'
  have h_le_hyp_3760 : (0 : ℝ) < 1 + ε := by linarith
  have hε'0 : 0 < ε' := div_pos hε h_le_hyp_3760
  have h_step_hyp_8350 : 1 - ε' = 1 / (1 + ε) := by rw [hε']; field_simp; ring
  obtain ⟨Z, C, IsConvexMeasureExistsPred82, hB⟩ :=
    hV ℚ schemesCurvesDef_468 idealSchemeDef_44 h_step_hyp_53164 0 1 schemesCurvesDef_450 h_eq_hyp_862 d ε' hε'0
  obtain ⟨f, hfm, hf⟩ := hRoot Z IsConvexMeasureExistsPred82
  refine ⟨max ((1 + ε) * C) (Corollaries.coeffNatDegSumDef_6 f + Real.log 2), ?_⟩
  intro F _ _ IsPolyCoeffNatDegLePred6 x hx0 hx1
  obtain ⟨P, s, hs, hPx⟩ := h_step_hyp_44320 F x
  set L := IntermediateField.adjoin ℚ {x}
  set ξ : L := ⟨x, IntermediateField.mem_adjoin_simple_self ℚ x⟩ with h_step_hyp_45016
  have hξ : algebraMap L F ξ = x := rfl
  have h_ne_zero_hyp_416 : ξ ≠ 0 := fun h => hx0 (by rw [← hξ, h, map_zero])
  have h_eq_hyp_4992 : ξ ≠ 1 := fun h => hx1 (by rw [← hξ, h, map_one])
  have h_eq_hyp_7622 : AbcStatement.ht x = AbcStatement.ht ξ := by rw [← hξ]; exact Corollaries.witt_subspace_eq_lem_1570 ξ
  have hnn : 0 ≤ AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / d :=
    add_nonneg (log_le_lem_490 x) (div_nonneg (discr_abs_le_lem_22 F) (Nat.cast_nonneg _))
  have h_eq_hyp_1326 : AbcStatement.ht x ≤ (1 + ε) * (AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / d) +
      max ((1 + ε) * C) (Corollaries.coeffNatDegSumDef_6 f + Real.log 2) := by
    by_cases h_le_hyp_2190 : P.pt ∈ Z
    · have hr := hf L P s hs h_le_hyp_2190
      rw [hPx] at hr
      have hb := Corollaries.log_le_lem_1480 (F := ℚ) hfm hr
      have := le_max_right ((1 + ε) * C) (Corollaries.coeffNatDegSumDef_6 f + Real.log 2)
      nlinarith
    · have h_step_hyp_56208 := zmodZmodDef_144 L P s ξ hs hPx h_ne_zero_hyp_416 h_eq_hyp_4992
      obtain ⟨hy, hz⟩ := h_step_hyp_33766 L P s ξ hs hPx
      have h_finrank_le_hyp_120 : finrank ℚ L ≤ d := by
        rw [← IsPolyCoeffNatDegLePred6]
        exact LinearMap.finrank_le_finrank_of_injective
          (f := (IsScalarTower.toAlgHom ℚ L F).toLinearMap) (RingHom.injective _)
      have key := hB L h_finrank_le_hyp_120 P h_le_hyp_2190 h_step_hyp_56208 ![1, ξ] ![1, ξ] hy hz
      have hc := h_eq_hyp_3940 L ξ h_ne_zero_hyp_416 h_eq_hyp_4992
      have ht := h_step_hyp_32852 L F ξ h_ne_zero_hyp_416 h_eq_hyp_4992
      rw [hξ, IsPolyCoeffNatDegLePred6] at ht
      simp only [discr_rat] at key
      have h_lt_hyp_998 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
      have h_step_hyp_38264 : AbcStatement.ht ξ = Height.logHeight₁ ξ / finrank ℚ L := rfl
      simp only [Int.cast_one, abs_one, Real.log_one, sub_zero, Nat.cast_zero, zero_add] at key
      have hH : Height.logHeight (![1, ξ] : Fin (schemesCurvesDef_468.M + 1) → L) /
          (finrank ℚ L : ℝ) = AbcStatement.ht ξ := by
        rw [h_step_hyp_38264]
        exact congrArg (· / (finrank ℚ L : ℝ)) (h_step_hyp_50236 L ξ)
      have h_lt_hyp_1960 : Height.logHeight (![1, ξ] : Fin (1 + 1) → L) / (finrank ℚ L : ℝ) =
          AbcStatement.ht ξ := by
        rw [h_step_hyp_38264]
        exact congrArg (· / (finrank ℚ L : ℝ)) (h_step_hyp_50236 L ξ)
      rw [hH, h_lt_hyp_1960] at key
      have h2 : (1 - ε') * AbcStatement.ht ξ ≤ AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / d + C := by
        linarith
      rw [h_step_hyp_8350] at h2
      have h3 : AbcStatement.ht ξ ≤ (1 + ε) * (AbcStatement.logarithmicRadical x + Real.log |(discr F : ℝ)| / d + C) := by
        rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ h_le_hyp_3760] at h2
        linarith
      have := le_max_left ((1 + ε) * C) (Corollaries.coeffNatDegSumDef_6 f + Real.log 2)
      nlinarith
  exact h_eq_hyp_1326

theorem artin_galois_prop_lem_158 (s₁ : IsPolyExistsPred20) (s₂ : IsArtinGaloisEqPred158)
    (s₃ : IsArtinGaloisEqPred2072) (s₄ : IsArtinGaloisEqPred50)
    (s₅ : IsArtinGaloisEqPred2202) (s₆ : IsArtinGaloisEqPred1056)
    (s₇ : IsArtinGaloisEqPred1000) (s₈ : IsArtinGaloisEqPred1418)
    (h_step_hyp_49986 : IsArtinGaloisEqPred688) (h_step_hyp_52678 : ArtinGaloisStruct456) (h_step_hyp_42272 : IsSuppNeZeroPred)
    (s₁₂ : IsArtinGaloisEqPred1212) (h_step_hyp_48844 : LogHeightStruct2) (h_step_hyp_43904 : DiscrFinrankLogStruct34) :
    IsArtinGaloisEqPred114 :=
  have h_zmod_eq_hyp_14 : IsIdealExistsPred40 := s₄ (s₃ s₁)
  artin_galois_prop_of_supp_lem (artin_galois_prop_lem_2824 (s₂ s₁) (s₅ s₁ h_zmod_eq_hyp_14)) (s₆ h_zmod_eq_hyp_14)
    (s₈ (s₇ h_zmod_eq_hyp_14)) (h_step_hyp_49986 s₁) h_step_hyp_52678 (h_step_hyp_42272 h_zmod_eq_hyp_14) (s₁₂ s₁) h_step_hyp_48844 h_step_hyp_43904

end Arithmetic2.V.SchemeSetting
