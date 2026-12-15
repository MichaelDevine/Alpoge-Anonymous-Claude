module

public import Proofs.ArtinGalois.ArtinGaloisNs748CoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs1718ArtinGaloisDisjoint
public import Proofs.ArtinGalois.ArtinGaloisNs2508ConvexMeasureExists

@[expose] public section

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs748

open PlacedTensorLiouville PlacedTensorLiouville.CoreArithmeticNs3666 PlacedTensorLiouville.MatrixLinearNs370 AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs748.Closed2
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem disjoint_exists_lem_62 (h : Ext L) {A B : Set h.W.M.F} (hAB : CoreArithmeticNs1634 h A B) (g : SchemesCurvesNs400 CombinatoricsGraphNs16)
    (J₀ : Finset CombinatoricsGraphNs16) :
    ∃ (k : SchemesCurvesNs400 CombinatoricsGraphNs16) (I J : Finset CombinatoricsGraphNs16), Disjoint J J₀ ∧ Disjoint I J ∧
      (∀ y ∈ A, k • y = g • y ∧ ConvexMeasureConeNs26 I (k • y)) ∧ ∀ z ∈ B, ConvexMeasureConeNs26 J (k • z) := by
  obtain ⟨g₀, I, I', h_step_hyp_432, hA, hB⟩ := hAB
  obtain ⟨S, hS⟩ := (g * g₀⁻¹).2
  obtain ⟨e, I'', h_step_hyp_60338, he⟩ := disjoint_exists_lem_6 I' (I ∪ S ∪ J₀)
  have heR := (CombinatoricsGraphNs702.renaming he).1
  simp only [Finset.disjoint_union_right] at h_step_hyp_60338
  obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h_step_hyp_60338
  refine ⟨g * g₀⁻¹ * e * g₀, I ∪ S, I'', h4, Finset.disjoint_union_left.2 ⟨h2.symm, h3.symm⟩, ?_, ?_⟩
  · intro y hy
    have hfix : e • g₀ • y = g₀ • y :=
      hA y hy e (I' ∪ I'') heR (Finset.disjoint_union_right.2 ⟨h_step_hyp_432, h2.symm⟩)
    have hk : (g * g₀⁻¹ * e * g₀) • y = (g * g₀⁻¹) • g₀ • y := by
      simp only [mul_smul, hfix]
    refine ⟨by rw [hk, mul_smul, inv_smul_smul], ?_⟩
    rw [hk]
    exact ((hA y hy).mono Finset.subset_union_left).renaming (hS.mono Finset.subset_union_right)
  · intro z hz
    have hz' : ConvexMeasureConeNs26 I'' (e • g₀ • z) := by
      have := ConvexMeasureConeNs26.convex_measure_eq_lem_6174 (I := ∅) (by simpa using hB z hz) he (Finset.disjoint_empty_left _)
      simpa using this
    have hk : (g * g₀⁻¹ * e * g₀) • z = e • g₀ • z := by
      have hfix : (g * g₀⁻¹) • e • g₀ • z = e • g₀ • z := hz' (g * g₀⁻¹) S hS h3
      rw [← hfix]
      simp only [mul_smul]
    rw [hk]
    exact hz'

theorem artin_galois_prop_of_disjoint_lem_10 {h : ConvexMeasureReductionNs L} {p : CoreArithmeticNs226 L} (s : MatrixLinearStateNs h p) (J₀ : Finset CombinatoricsGraphNs16)
    (hs : ∀ z ∈ s.IsSchemesCurvesNeZeroPred10, ConvexMeasureConeNs26 J₀ z) {I₀ J : Finset CombinatoricsGraphNs16} (hIJ : Disjoint I₀ J) :
    ∃ σ : SchemesCurvesNs400 CombinatoricsGraphNs16, (h.polynomial_rings_eq_of_mvpoly_poly_lem_238 p).convexMeasureDef_598 σ s.IsConvexMeasureExistsPred2 = s.IsConvexMeasureExistsPred2 ∧
      (∀ x : h.W.M.F, ConvexMeasureConeNs26 I₀ x → σ • (injDef_80 h.toExt).φ x = (injDef_80 h.toExt).φ x) ∧
      ∃ val_fld_1388 : Finset CombinatoricsGraphNs16, CoreArithmeticNs2236 val_fld_1388 ∧ Disjoint val_fld_1388 J₀ ∧
        ∀ x : h.W.M.F, ConvexMeasureConeNs26 J x → ConvexMeasureConeNs26 val_fld_1388 (σ • (injDef_80 h.toExt).φ x) := by
  exact ArtinGaloisNs1718.artin_galois_prop_of_disjoint_lem_10 s J₀ hs hIJ

theorem convex_measure_exists_lem_492 (h : Ext L) {z : h.W.M.F} (hz : z.integrable_integral_eq_of_tendsto_lem = 0) {J : Finset CombinatoricsGraphNs16} (matrix_eq_zero_lem_168 : ConvexMeasureConeNs26 J z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ z' : h.W.M.F, IsCardLePred12 z' ∧ IsCoreArithmeticExistsPred342 z' ∧ ConvexMeasureConeNs26 J z' ∧ dist z z' ≤ ε := by
  exact ArtinGaloisNs2508.convex_measure_exists_lem_492 h hz matrix_eq_zero_lem_168 hε

end ArtinDedekindLSeries.ArtinGaloisNs748
