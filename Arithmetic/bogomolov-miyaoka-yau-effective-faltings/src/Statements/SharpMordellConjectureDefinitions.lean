import Statements.SharpMordellConjecture
import Proofs.CoreArithmetic.SmoothCurveSharpMordellExplicit
import Proofs.AbelianHeights.SmoothCurveAbelianHeightsExists
import Proofs.CoreArithmetic.SmoothCurveHeightAckermannBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace CoreArithmeticNs3610

theorem definitions_rfl_bridge :
    @_root_.SharpMordellConjecture.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.Arithmetic2.V.EffectiveForm.jump ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight = @_root_.Arithmetic2.MilnorWood.diffHeight ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc = @_root_.Arithmetic2.MilnorWood.IsDisc ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.HeightLe = @_root_.Arithmetic2.MilnorWood.HeightLe ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPluriform = @_root_.Arithmetic2.MilnorWood.IsPluriform ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsIntegralForm = @_root_.Arithmetic2.MilnorWood.IsIntegralForm ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.HasUnitMass = @_root_.Arithmetic2.MilnorWood.HasUnitMass ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.FormsLe = @_root_.Arithmetic2.MilnorWood.FormsLe ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.extend = @_root_.Arithmetic2.MilnorWood.extend_2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.regularOff = @_root_.Arithmetic2.MilnorWood.regularOff ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsDivisorDisc = @_root_.Arithmetic2.MilnorWood.IsDivisorDisc ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorHeightLe = @_root_.Arithmetic2.MilnorWood.DivisorHeightLe ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPolarForm = @_root_.Arithmetic2.MilnorWood.IsPolarForm ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PolarFormsLe = @_root_.Arithmetic2.MilnorWood.PolarFormsLe ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.SamePoints = @_root_.Arithmetic2.MilnorWood.SamePoints ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.formsOn = @_root_.Arithmetic2.SmoothCurve.formsOn ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.constants = @_root_.Arithmetic2.SmoothCurve.constants_2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.localRing = @_root_.Arithmetic2.SmoothCurve.localRing ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.VanishesAt = @_root_.Arithmetic2.SmoothCurve.VanishesAt ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.bound = @_root_.Arithmetic2.SmoothCurve.bound ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.power = @_root_.Arithmetic2.SmoothCurve.power_2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.pluriformsOn = @_root_.Arithmetic2.SmoothCurve.pluriformsOn ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsLogarithmic = @_root_.Arithmetic2.SmoothCurve.IsLogarithmic ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HasValue = @_root_.Arithmetic2.SmoothCurve.HasValue ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.jacobianWith = @_root_.Arithmetic2.SmoothCurve.jacobianWith ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsDualising = @_root_.Arithmetic2.SmoothCurve.IsDualising ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsNodal = @_root_.Arithmetic2.SmoothCurve.IsNodal ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsUnitAt = @_root_.Arithmetic2.SmoothCurve.IsUnitAt ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Value = @_root_.Arithmetic2.SmoothCurve.Value2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsFrame = @_root_.Arithmetic2.SmoothCurve.IsFrame ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsImage = @_root_.Arithmetic2.SmoothCurve.IsImage ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPresentation = @_root_.Arithmetic2.SmoothCurve.IsPresentation ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Base = @_root_.Arithmetic2.SmoothCurve.Base ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsNodalChart = @_root_.Arithmetic2.SmoothCurve.IsNodalChart ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsAmple = @_root_.Arithmetic2.SmoothCurve.IsAmple ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.primeSum = @_root_.Arithmetic2.MilnorWood.primeSum ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPointedCurve = @_root_.Arithmetic2.MilnorWood.IsPointedCurve ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.GoodReduction = @_root_.Arithmetic2.MilnorWood.GoodReduction ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsMarkedDisc = @_root_.Arithmetic2.MilnorWood.IsMarkedDisc ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedReduction = @_root_.Arithmetic2.MilnorWood.MarkedReduction ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedHeightLe = @_root_.Arithmetic2.MilnorWood.MarkedHeightLe ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorReduction = @_root_.Arithmetic2.MilnorWood.DivisorReduction :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem core_arithmetic_eq_lem_24346 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound = @_root_.Arithmetic2.MilnorWood.nestedBound := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound _root_.Arithmetic2.MilnorWood.nestedBound
  rw [definitions_rfl_bridge.1]

theorem core_arithmetic_eq_lem_12902 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightAt = @_root_.Arithmetic2.MilnorWood.PointHeightAt := rfl

theorem core_arithmetic_eq_lem_22700 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal = @_root_.Arithmetic2.MilnorWood.PointHeightDiagonal := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal _root_.Arithmetic2.MilnorWood.PointHeightDiagonal
  rw [core_arithmetic_eq_lem_24346, core_arithmetic_eq_lem_12902]

theorem core_arithmetic_eq_lem_7804 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedHeightAt = @_root_.Arithmetic2.MilnorWood.MarkedHeightAt := rfl

theorem core_arithmetic_eq_lem_10516 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorHeightAt = @_root_.Arithmetic2.MilnorWood.DivisorHeightAt := rfl

theorem core_arithmetic_eq_lem_13384 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightWith = @_root_.Arithmetic2.MilnorWood.PairHeightWith := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightWith _root_.Arithmetic2.MilnorWood.PairHeightWith
  rw [core_arithmetic_eq_lem_7804, core_arithmetic_eq_lem_10516]

theorem core_arithmetic_eq_lem_24808 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal = @_root_.Arithmetic2.MilnorWood.PairHeightDiagonal := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal _root_.Arithmetic2.MilnorWood.PairHeightDiagonal
  rw [core_arithmetic_eq_lem_24346, core_arithmetic_eq_lem_13384]

abbrev coreArithmeticDef_1484 {F : Type} [Field F] (C : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve F) : _root_.Arithmetic2.SmoothCurve F :=
  @_root_.Arithmetic2.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev monoDef_18 {F : Type} [Field F] (C : _root_.Arithmetic2.SmoothCurve F) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve F :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev coreArithmeticDef_254 {F : Type} [Field F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) : _root_.Arithmetic2.SmoothCurve.Pair F :=
  @_root_.Arithmetic2.SmoothCurve.Pair.mk F _ (coreArithmeticDef_1484 P.C) P.x P.Δ P.closed P.off

abbrev polynomial_rings_eq_lem_1972 {F : Type} [Field F] (P : _root_.Arithmetic2.SmoothCurve.Pair F) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.mk F _ (monoDef_18 P.C) P.x P.Δ P.closed P.off

abbrev coreArithmeticDef_1934 {F : Type} [Field F] {P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F} {E : Type} [Field E] [Algebra F E] {n : ℕ}
    (σ : P.Split E n) : (coreArithmeticDef_254 P).MatrixLinearNs30 E n :=
  @_root_.Arithmetic2.SmoothCurve.Pair.MatrixLinearNs30.mk F _ (coreArithmeticDef_254 P) E _ _ n (coreArithmeticDef_1484 σ.C) σ.p σ.x σ.y σ.change σ.point
    σ.injective σ.divisor

abbrev ArtinGaloisNs1546 {F : Type} [Field F] {P : _root_.Arithmetic2.SmoothCurve.Pair F} {E : Type} [Field E] [Algebra F E] {n : ℕ}
    (σ : P.MatrixLinearNs30 E n) : (polynomial_rings_eq_lem_1972 P).Split E n :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.Split.mk F _ (polynomial_rings_eq_lem_1972 P) E _ _ n (monoDef_18 σ.C) σ.p σ.x σ.y σ.change σ.point
    σ.injective σ.divisor

abbrev coreArithmeticDef_952 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily) : _root_.Arithmetic2.SmoothCurve.SchemesCurvesNs914 :=
  @_root_.Arithmetic2.SmoothCurve.SchemesCurvesNs914.mk Φ.X Φ.T Φ.π Φ.b Φ.integral Φ.proper Φ.properBase Φ.connected Φ.θ Φ.ne Φ.c
    Φ.chart

abbrev coreArithmeticDef_602 (Φ : _root_.Arithmetic2.SmoothCurve.SchemesCurvesNs914) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily.mk Φ.X Φ.T Φ.π Φ.b Φ.integral Φ.proper Φ.schemes_curves_prop_lem_734 Φ.connected Φ.θ Φ.ne Φ.c
    Φ.artin_galois_eq_lem_7100

abbrev coreArithmeticDef_600 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily) : _root_.Arithmetic2.SmoothCurve.AbelianHeightsNs544 :=
  @_root_.Arithmetic2.SmoothCurve.AbelianHeightsNs544.mk (coreArithmeticDef_952 Φ.toNodalFamily) Φ.Z Φ.z Φ.closed Φ.etale Φ.f Φ.equation

abbrev polynomial_rings_eq_lem_3944 (Φ : _root_.Arithmetic2.SmoothCurve.AbelianHeightsNs544) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily.mk (coreArithmeticDef_602 Φ.toSchemesCurvesNs914) Φ.Z Φ.z Φ.closed Φ.etale Φ.f Φ.mvpolyPolyDef_636

abbrev coreArithmeticDef_2406 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily) : _root_.Arithmetic2.SmoothCurve.CoreArithmeticStruct470 :=
  @_root_.Arithmetic2.SmoothCurve.CoreArithmeticStruct470.mk (coreArithmeticDef_600 Φ.toPointedFamily) Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.ample Φ.pos Φ.presentation

abbrev coreArithmeticDef_2366 (Φ : _root_.Arithmetic2.SmoothCurve.CoreArithmeticStruct470) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily.mk (polynomial_rings_eq_lem_3944 Φ.toAbelianHeightsNs544) Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.core_arithmetic_eq_lem_17060 Φ.pos Φ.presentation

abbrev coreArithmeticDef_2346 (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) : _root_.Arithmetic2.SmoothCurve.AbelianHeightsStruct198 :=
  fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P => @h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P)

abbrev convex_measure_eq_lem_7476 (h : _root_.Arithmetic2.SmoothCurve.AbelianHeightsStruct198) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction :=
  fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P => @h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P)

theorem core_arithmetic_prop_lem_3160 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) (w : ℝ)
    (H : Φ.HasHeight s r k n P w) : (coreArithmeticDef_600 Φ).IsAbelianHeightsPropPred18 s r k n (coreArithmeticDef_254 P) w := by
  obtain ⟨E, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, σ, IsCombinatoricsGraphLtPred14⟩ := H
  exact ⟨E, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, coreArithmeticDef_1934 σ, IsCombinatoricsGraphLtPred14⟩

theorem core_arithmetic_prop_lem_342 (Φ : _root_.Arithmetic2.SmoothCurve.AbelianHeightsNs544) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : _root_.Arithmetic2.SmoothCurve.Pair F) (w : ℝ)
    (H : Φ.IsAbelianHeightsPropPred18 s r k n P w) : (polynomial_rings_eq_lem_3944 Φ).HasHeight s r k n (polynomial_rings_eq_lem_1972 P) w := by
  obtain ⟨E, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, σ, IsCombinatoricsGraphLtPred14⟩ := H
  exact ⟨E, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, ArtinGaloisNs1546 σ, IsCombinatoricsGraphLtPred14⟩

theorem core_arithmetic_prop_lem_2762 (γ n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsHeightOfPsi γ n h) :
    _root_.Arithmetic2.SmoothCurve.IsAbsExistsPred194 γ n (coreArithmeticDef_2346 h) := by
  intro Φ
  obtain ⟨c, hc⟩ := H (coreArithmeticDef_2366 Φ)
  exact ⟨c, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w hg hw =>
    @hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P) w hg (core_arithmetic_prop_lem_342 Φ.toAbelianHeightsNs544 Φ.s Φ.r Φ.k (n - 1) P w hw)⟩

theorem core_arithmetic_prop_lem_2060 (γ n : ℕ) (h : _root_.Arithmetic2.SmoothCurve.AbelianHeightsStruct198) (H : _root_.Arithmetic2.SmoothCurve.IsAbsExistsPred194 γ n h) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsHeightOfPsi γ n (convex_measure_eq_lem_7476 h) := by
  intro Φ
  obtain ⟨c, hc⟩ := H (coreArithmeticDef_2406 Φ)
  exact ⟨c, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w hg hw =>
    @hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P) w hg (core_arithmetic_prop_lem_3160 Φ.toPointedFamily Φ.s Φ.r Φ.k (n - 1) P w hw)⟩

theorem core_arithmetic_prop_lem_1636 (γ n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPsiHeight γ n h) :
    _root_.Arithmetic2.SmoothCurve.IsPrimeSpectrumAbsExistsPred10 γ n (coreArithmeticDef_2346 h) := by
  obtain ⟨Φ, ν, ν', s, r, k, c, ha, hf, hk, hp, hw⟩ := H
  refine ⟨coreArithmeticDef_600 Φ, ν, ν', s, r, k, c, ha, fun K i C x y => @hf K i (monoDef_18 C) x y, hk, hp, ?_⟩
  intro F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P hg hd
  obtain ⟨w, ⟨E, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, σ, IsCombinatoricsGraphLtPred14⟩, hc⟩ := @hw F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P) hg hd
  exact ⟨w, ⟨E, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, coreArithmeticDef_1934 σ, IsCombinatoricsGraphLtPred14⟩, hc⟩

theorem absDef_250 (γ n : ℕ) (h : _root_.Arithmetic2.SmoothCurve.AbelianHeightsStruct198) (H : _root_.Arithmetic2.SmoothCurve.IsPrimeSpectrumAbsExistsPred10 γ n h) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPsiHeight γ n (convex_measure_eq_lem_7476 h) := by
  obtain ⟨Φ, ν, ν', s, r, k, c, ha, hf, hk, hp, hw⟩ := H
  refine ⟨polynomial_rings_eq_lem_3944 Φ, ν, ν', s, r, k, c, ha, fun K i C x y => @hf K i (coreArithmeticDef_1484 C) x y, hk, hp, ?_⟩
  intro F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P hg hd
  obtain ⟨w, ⟨E, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, σ, IsCombinatoricsGraphLtPred14⟩, hc⟩ := @hw F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P) hg hd
  exact ⟨w, ⟨E, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, ArtinGaloisNs1546 σ, IsCombinatoricsGraphLtPred14⟩, hc⟩

theorem core_arithmetic_eq_lem_9614 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists) : _root_.Arithmetic2.SmoothCurve.IsAbsIffPred36 := by
  intro γ n h1 h2
  obtain ⟨h, hh, hu⟩ := H γ n h1 h2
  refine ⟨coreArithmeticDef_2346 h, core_arithmetic_prop_lem_2762 γ n h hh, fun h' => ⟨fun H' => ?_, fun H' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hu (convex_measure_eq_lem_7476 h')).1 (core_arithmetic_prop_lem_2060 γ n h' H')
    exact ⟨c, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P hg hd => @hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P) hg hd⟩
  · obtain ⟨c, hc⟩ := H'
    exact core_arithmetic_prop_lem_2762 γ n (convex_measure_eq_lem_7476 h') ((hu (convex_measure_eq_lem_7476 h')).2 ⟨c, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P hg hd => @hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P) hg hd⟩)

theorem artin_galois_eq_lem_7238 (H : _root_.Arithmetic2.SmoothCurve.IsAbsIffPred36) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists := by
  intro γ n h1 h2
  obtain ⟨h, hh, hu⟩ := H γ n h1 h2
  refine ⟨convex_measure_eq_lem_7476 h, core_arithmetic_prop_lem_2060 γ n h hh, fun h' => ⟨fun H' => ?_, fun H' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hu (coreArithmeticDef_2346 h')).1 (core_arithmetic_prop_lem_2762 γ n h' H')
    exact ⟨c, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P hg hd => @hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P) hg hd⟩
  · obtain ⟨c, hc⟩ := H'
    exact core_arithmetic_prop_lem_2060 γ n (coreArithmeticDef_2346 h') ((hu (coreArithmeticDef_2346 h')).2 ⟨c, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P hg hd => @hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P) hg hd⟩)

theorem core_arithmetic_eq_lem_3480 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll) : _root_.Arithmetic2.SmoothCurve.IsFinrankExistsPred12 := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (convex_measure_eq_lem_7476 h) (core_arithmetic_prop_lem_2060 γ n h hh)
  exact ⟨C, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr P hg hd => @hC F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr (polynomial_rings_eq_lem_1972 P) hg hd⟩

theorem core_arithmetic_eq_lem_16270 (H : _root_.Arithmetic2.SmoothCurve.IsFinrankExistsPred12) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (coreArithmeticDef_2346 h) (core_arithmetic_prop_lem_2762 γ n h hh)
  exact ⟨C, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr P hg hd => @hC F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr (coreArithmeticDef_254 P) hg hd⟩

theorem core_arithmetic_eq_lem_12218 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad) : _root_.Arithmetic2.SmoothCurve.AbelianHeightsStruct172 :=
  fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P => @H F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P)

theorem core_arithmetic_eq_lem_18872 (H : _root_.Arithmetic2.SmoothCurve.AbelianHeightsStruct172) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad :=
  fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P => @H F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P)

theorem core_arithmetic_eq_lem_16854 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Complete) : _root_.Arithmetic2.SmoothCurve.CompleteVarieties := by
  intro g m h
  obtain ⟨N, Φ, hΦ⟩ := H g m h
  refine ⟨N, fun i => coreArithmeticDef_2406 (Φ i), fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P hg hd => ?_⟩
  obtain ⟨i, w, hw⟩ := @hΦ F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P) hg hd
  exact ⟨i, w, core_arithmetic_prop_lem_3160 (Φ i).toPointedFamily (Φ i).s (Φ i).r (Φ i).k m (polynomial_rings_eq_lem_1972 P) w hw⟩

theorem core_arithmetic_eq_lem_18200 (H : _root_.Arithmetic2.SmoothCurve.CompleteVarieties) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Complete := by
  intro g m h
  obtain ⟨N, Φ, hΦ⟩ := H g m h
  refine ⟨N, fun i => coreArithmeticDef_2366 (Φ i), fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P hg hd => ?_⟩
  obtain ⟨i, w, hw⟩ := @hΦ F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P) hg hd
  exact ⟨i, w, core_arithmetic_prop_lem_342 (Φ i).toAbelianHeightsNs544 (Φ i).s (Φ i).r (Φ i).k m (coreArithmeticDef_254 P) w hw⟩

theorem core_arithmetic_eq_lem_24334 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Comparable) : _root_.Arithmetic2.SmoothCurve.IsCoreArithmeticExistsPred12 := by
  intro Φ Ψ g m h
  obtain ⟨c, hc⟩ := H (coreArithmeticDef_2366 Φ) (coreArithmeticDef_2366 Ψ) g m h
  exact ⟨c, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w w' hg hw hw' => @hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P) w w' hg
    (core_arithmetic_prop_lem_342 Φ.toAbelianHeightsNs544 Φ.s Φ.r Φ.k m P w hw) (core_arithmetic_prop_lem_342 Ψ.toAbelianHeightsNs544 Ψ.s Ψ.r Ψ.k m P w' hw')⟩

theorem core_arithmetic_eq_lem_9132 (H : _root_.Arithmetic2.SmoothCurve.IsCoreArithmeticExistsPred12) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Comparable := by
  intro Φ Ψ g m h
  obtain ⟨c, hc⟩ := H (coreArithmeticDef_2406 Φ) (coreArithmeticDef_2406 Ψ) g m h
  exact ⟨c, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w w' hg hw hw' => @hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P) w w' hg
    (core_arithmetic_prop_lem_3160 Φ.toPointedFamily Φ.s Φ.r Φ.k m P w hw) (core_arithmetic_prop_lem_3160 Ψ.toPointedFamily Ψ.s Ψ.r Ψ.k m P w' hw')⟩

theorem core_arithmetic_eq_lem_11084 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiOfOne) : _root_.Arithmetic2.SmoothCurve.IsCoreArithmeticLePred256 := by
  intro γ n h1 h2 h hh
  exact core_arithmetic_prop_lem_2762 γ n (convex_measure_eq_lem_7476 h) (H γ n h1 h2 (convex_measure_eq_lem_7476 h) (absDef_250 γ n h hh))

theorem oneOf (H : _root_.Arithmetic2.SmoothCurve.IsCoreArithmeticLePred256) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiOfOne := by
  intro γ n h1 h2 h hh
  exact core_arithmetic_prop_lem_2060 γ n (coreArithmeticDef_2346 h) (H γ n h1 h2 (coreArithmeticDef_2346 h) (core_arithmetic_prop_lem_1636 γ n h hh))

theorem core_arithmetic_eq_lem_4380 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G) : _root_.Arithmetic2.SmoothCurve.SharpMordellAllWith G := by
  intro γ n h1 h2 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h2 (convex_measure_eq_lem_7476 h) (core_arithmetic_prop_lem_2060 γ n h hh)
  exact ⟨c, fun s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr hs P hg hd => @hc s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr hs (polynomial_rings_eq_lem_1972 P) hg hd⟩

theorem artin_galois_eq_lem_7280 (G : ℕ → ℕ) (H : _root_.Arithmetic2.SmoothCurve.SharpMordellAllWith G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G := by
  intro γ n h1 h2 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h2 (coreArithmeticDef_2346 h) (core_arithmetic_prop_lem_2762 γ n h hh)
  exact ⟨c, fun s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr hs P hg hd => @hc s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr hs (coreArithmeticDef_254 P) hg hd⟩

theorem core_arithmetic_eq_lem_18790 {F : Type} [Field F] [NumberField F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) :
    _root_.Arithmetic2.SmoothCurve.Pair.PolyFinrankProdStruct (coreArithmeticDef_254 P) = _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.DiscLe P := rfl

theorem core_arithmetic_eq_lem_19874 {F : Type} [Field F] [NumberField F] (P : _root_.Arithmetic2.SmoothCurve.Pair F) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.DiscLe (polynomial_rings_eq_lem_1972 P) = _root_.Arithmetic2.SmoothCurve.Pair.PolyFinrankProdStruct P := rfl

theorem core_arithmetic_eq_lem_13778 {F : Type} [Field F] [NumberField F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) :
    _root_.Arithmetic2.SmoothCurve.absDef_102 F (coreArithmeticDef_254 P) = _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.discHeight F P :=
  congrArg (fun Q : ℝ → Prop => sInf {h | Q h}) (core_arithmetic_eq_lem_18790 P)

theorem valueOf {F : Type} [Field F] [NumberField F] (P : _root_.Arithmetic2.SmoothCurve.Pair F) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.discHeight F (polynomial_rings_eq_lem_1972 P) = _root_.Arithmetic2.SmoothCurve.absDef_102 F P :=
  congrArg (fun Q : ℝ → Prop => sInf {h | Q h}) (core_arithmetic_eq_lem_19874 P)

theorem core_arithmetic_eq_lem_7302 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi) : _root_.Arithmetic2.SmoothCurve.IsCoreArithmeticLePred164 := by
  intro γ n h1 h2 Φ
  obtain ⟨c, hc⟩ := core_arithmetic_prop_lem_2762 γ n _ (H γ n h1 h2) Φ
  refine ⟨c, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w hg hw => ?_⟩
  rw [← valueOf P]
  exact @hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w hg hw

theorem core_arithmetic_eq_lem_4242 (H : _root_.Arithmetic2.SmoothCurve.IsCoreArithmeticLePred164) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi := by
  intro γ n h1 h2 Φ
  obtain ⟨c, hc⟩ := core_arithmetic_prop_lem_2060 γ n _ (H γ n h1 h2) Φ
  refine ⟨c, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w hg hw => ?_⟩
  rw [← core_arithmetic_eq_lem_13778 P]
  exact @hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w hg hw

theorem core_arithmetic_eq_lem_992 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc G) : _root_.Arithmetic2.SmoothCurve.IsFinrankLePred78 G := by
  intro s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P hr hy hs
  rw [← valueOf P]
  exact @H s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P) hr hy hs

theorem core_arithmetic_eq_lem_2520 (G : ℕ → ℕ) (H : _root_.Arithmetic2.SmoothCurve.IsFinrankLePred78 G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc G := by
  intro s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P hr hy hs
  rw [← core_arithmetic_eq_lem_13778 P]
  exact @H s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P) hr hy hs

theorem core_arithmetic_eq_lem_5298 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscsOfWeil) : _root_.Arithmetic2.SmoothCurve.IsCoreArithmeticLtPred32 := by
  intro g n h Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n h (polynomial_rings_eq_lem_3944 Φ) ν ν' s r k ha hk hp
  exact ⟨c, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w hg hw =>
    (congrFun (core_arithmetic_eq_lem_19874 P) (w + c)).mp (@hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P) w hg (core_arithmetic_prop_lem_342 Φ s r k n P w hw))⟩

theorem core_arithmetic_eq_lem_23726 (H : _root_.Arithmetic2.SmoothCurve.IsCoreArithmeticLtPred32) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscsOfWeil := by
  intro g n h Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n h (coreArithmeticDef_600 Φ) ν ν' s r k ha hk hp
  exact ⟨c, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w hg hw =>
    (congrFun (core_arithmetic_eq_lem_18790 P) (w + c)).mp (@hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P) w hg (core_arithmetic_prop_lem_3160 Φ s r k n P w hw))⟩

theorem core_arithmetic_eq_lem_17928 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G) : _root_.Arithmetic2.SmoothCurve.SharpMordellExplicit G := by
  intro γ n h1 h2
  obtain ⟨hp, hi⟩ := H γ n h1 h2
  refine ⟨?_, ?_⟩
  · intro Φ
    obtain ⟨c, hc⟩ := core_arithmetic_prop_lem_2762 γ n _ hp Φ
    refine ⟨c, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w hg hw => ?_⟩
    rw [← valueOf P]
    exact @hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w hg hw
  · intro r s ε hr hs he F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hd P hg hn
    rw [← valueOf P]
    exact @hi r s ε hr hs he F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hd (polynomial_rings_eq_lem_1972 P) hg hn

theorem core_arithmetic_eq_lem_3632 (G : ℕ → ℕ) (H : _root_.Arithmetic2.SmoothCurve.SharpMordellExplicit G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G := by
  intro γ n h1 h2
  obtain ⟨hp, hi⟩ := H γ n h1 h2
  refine ⟨?_, ?_⟩
  · intro Φ
    obtain ⟨c, hc⟩ := core_arithmetic_prop_lem_2060 γ n _ hp Φ
    refine ⟨c, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w hg hw => ?_⟩
    rw [← core_arithmetic_eq_lem_13778 P]
    exact @hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w hg hw
  · intro r s ε hr hs he F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hd P hg hn
    rw [← core_arithmetic_eq_lem_13778 P]
    exact @hi r s ε hr hs he F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hd (coreArithmeticDef_254 P) hg hn

theorem core_arithmetic_eq_lem_13864 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G) : _root_.Arithmetic2.SmoothCurve.SharpMordellWith G := by
  intro γ n h1 h3 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h3 (convex_measure_eq_lem_7476 h) (absDef_250 γ n h hh)
  exact ⟨c, fun s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr hs P hg hd => @hc s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr hs (polynomial_rings_eq_lem_1972 P) hg hd⟩

theorem core_arithmetic_eq_lem_5640 (G : ℕ → ℕ) (H : _root_.Arithmetic2.SmoothCurve.SharpMordellWith G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G := by
  intro γ n h1 h3 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h3 (coreArithmeticDef_2346 h) (core_arithmetic_prop_lem_1636 γ n h hh)
  exact ⟨c, fun s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr hs P hg hd => @hc s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr hs (coreArithmeticDef_254 P) hg hd⟩

theorem core_arithmetic_eq_lem_17310 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilOfDiscs) : _root_.Arithmetic2.SmoothCurve.IsCoreArithmeticLePred448 := by
  intro g n hgn Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n hgn (polynomial_rings_eq_lem_3944 Φ) ν ν' s r k ha hk hp
  refine ⟨c, ?_⟩
  intro F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w hg hw
  obtain ⟨E, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, σ, IsCombinatoricsGraphLtPred14⟩ := hw
  exact @hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P) w hg ⟨E, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, ArtinGaloisNs1546 σ, IsCombinatoricsGraphLtPred14⟩

theorem artin_galois_eq_lem_7358 (H : _root_.Arithmetic2.SmoothCurve.IsCoreArithmeticLePred448) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilOfDiscs := by
  intro g n hgn Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n hgn (coreArithmeticDef_600 Φ) ν ν' s r k ha hk hp
  refine ⟨c, ?_⟩
  intro F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P w hg hw
  obtain ⟨E, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, σ, IsCombinatoricsGraphLtPred14⟩ := hw
  exact @hc F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P) w hg ⟨E, mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, coreArithmeticDef_1934 σ, IsCombinatoricsGraphLtPred14⟩

theorem core_arithmetic_eq_lem_16386 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordell) : _root_.Arithmetic2.SmoothCurve.IsFinrankExistsPred192 := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (convex_measure_eq_lem_7476 h) (absDef_250 γ n h hh)
  exact ⟨C, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr P hg hd => @hC F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr (polynomial_rings_eq_lem_1972 P) hg hd⟩

theorem tensor_liouville_eq_lem_534 (H : _root_.Arithmetic2.SmoothCurve.IsFinrankExistsPred192) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordell := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (coreArithmeticDef_2346 h) (core_arithmetic_prop_lem_1636 γ n h hh)
  exact ⟨C, fun F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr P hg hd => @hC F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 hr (coreArithmeticDef_254 P) hg hd⟩

theorem core_arithmetic_eq_lem_4702 (g n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedHeight g n) : _root_.Arithmetic2.SmoothCurve.IsSchemesCurvesExistsPred102 g n := by
  intro Φ ν ν' s r k ha hf hk hp d ε hε
  obtain ⟨B, hB⟩ := h (polynomial_rings_eq_lem_3944 Φ) ν ν' s r k ha (fun K i C x y => @hf K i (coreArithmeticDef_1484 C) x y) hk hp d ε hε
  refine ⟨B, ?_⟩
  intro F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 P σ S
  exact @hB F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 (polynomial_rings_eq_lem_1972 P) (ArtinGaloisNs1546 σ) S

theorem core_arithmetic_eq_lem_12570 (g n : ℕ) (h : _root_.Arithmetic2.SmoothCurve.IsSchemesCurvesExistsPred102 g n) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedHeight g n := by
  intro Φ ν ν' s r k ha hf hk hp d ε hε
  obtain ⟨B, hB⟩ := h (coreArithmeticDef_600 Φ) ν ν' s r k ha (fun K i C x y => @hf K i (monoDef_18 C) x y) hk hp d ε hε
  refine ⟨B, ?_⟩
  intro F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 P σ S
  exact @hB F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 (coreArithmeticDef_254 P) (coreArithmeticDef_1934 σ) S

theorem core_arithmetic_eq_lem_8778 (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SplittingProperties) : _root_.Arithmetic2.SmoothCurve.SchemesCurvesStruct204 := by
  intro F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P E core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312
  obtain ⟨h1, E', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064, h_eq_hyp_8928, ⟨σ⟩⟩ := @h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P) E core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312
  exact ⟨fun n τ => h1 n (ArtinGaloisNs1546 τ), E', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064, h_eq_hyp_8928, ⟨coreArithmeticDef_1934 σ⟩⟩

theorem IsAbsExistsPred116 (h : _root_.Arithmetic2.SmoothCurve.SchemesCurvesStruct204) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SplittingProperties := by
  intro F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P E core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312
  obtain ⟨h1, E', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064, h_eq_hyp_8928, ⟨σ⟩⟩ := @h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P) E core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312
  exact ⟨fun n τ => h1 n (coreArithmeticDef_1934 τ), E', mvpolyPolyDef_950, core_arithmetic_eq_lem_9840, prop_fld_68, prop_fld_1064, h_eq_hyp_8928, ⟨ArtinGaloisNs1546 σ⟩⟩

theorem inverse {F : Type} [Field F] [NumberField F] :
    (∀ P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F, polynomial_rings_eq_lem_1972 (coreArithmeticDef_254 P) = P ∧ (coreArithmeticDef_254 P).C.genus = P.C.genus ∧
      (coreArithmeticDef_254 P).degree_2 = P.degree ∧ (coreArithmeticDef_254 P).conductor_2 = P.conductor) ∧
    (∀ P : _root_.Arithmetic2.SmoothCurve.Pair F, coreArithmeticDef_254 (polynomial_rings_eq_lem_1972 P) = P) ∧
    (∀ Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily, coreArithmeticDef_2366 (coreArithmeticDef_2406 Φ) = Φ) ∧ ∀ Φ : _root_.Arithmetic2.SmoothCurve.CoreArithmeticStruct470, coreArithmeticDef_2406 (coreArithmeticDef_2366 Φ) = Φ :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem core_arithmetic_iff_lem_764 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith (_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound 24) ↔
    _root_.Arithmetic2.SmoothCurve.SharpMordellAllWith (_root_.Arithmetic2.MilnorWood.nestedBound 24) := by
  rw [core_arithmetic_eq_lem_24346]
  exact ⟨core_arithmetic_eq_lem_4380 _, artin_galois_eq_lem_7280 _⟩

theorem core_arithmetic_iff_lem_132 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc (_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound 24) ↔
    _root_.Arithmetic2.SmoothCurve.IsFinrankLePred78 (_root_.Arithmetic2.MilnorWood.nestedBound 24) := by
  rw [core_arithmetic_eq_lem_24346]
  exact ⟨core_arithmetic_eq_lem_992 _, core_arithmetic_eq_lem_2520 _⟩

theorem least : _root_.SharpMordellConjecture.Least ↔ ∀ (F : Type) [Field F] [NumberField F] (P : _root_.Arithmetic2.SmoothCurve.Pair F),
    2 < 2 * P.C.genus + P.degree_2 → IsGLB {h | P.PolyFinrankProdStruct h} (_root_.Arithmetic2.SmoothCurve.absDef_102 F P) :=
  ⟨fun H F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P hy => @H F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P) hy, fun H F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P hy => @H F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P) hy⟩

theorem matrix_linear_eq_lem_10600 (G : ℕ → ℕ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscMordell G ↔ _root_.Arithmetic2.SmoothCurve.DiscMordell G := by
  constructor
  · intro h s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P
    exact @h s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P)
  · intro h s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P
    exact @h s F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P)

theorem line (n r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.LineHeightWith n r a b B ↔ _root_.Arithmetic2.SmoothCurve.LineHeightWith n r a b B := by
  constructor
  · intro h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 P
    exact @h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 (polynomial_rings_eq_lem_1972 P)
  · intro h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 P
    exact @h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 (coreArithmeticDef_254 P)

theorem point (g r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscHeightAt g r ε B ↔ _root_.Arithmetic2.SmoothCurve.FinrankStruct28 g r ε B := by
  constructor
  · intro h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 C
    exact @h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (monoDef_18 C)
  · intro h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 C
    exact @h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_1484 C)

theorem core_arithmetic_eq_lem_24118 (g r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightWith g r a b B ↔ _root_.Arithmetic2.SmoothCurve.HeightWith g r a b B := by
  constructor
  · intro h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 C
    exact @h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 (monoDef_18 C)
  · intro h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 C
    exact @h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 (coreArithmeticDef_1484 C)

theorem pair (g n r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairHeightAt g n r ε B ↔ _root_.Arithmetic2.SmoothCurve.FinrankStruct24 g n r ε B := by
  constructor
  · intro h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P
    exact @h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (polynomial_rings_eq_lem_1972 P)
  · intro h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 P
    exact @h F core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 (coreArithmeticDef_254 P)

theorem pole (g n r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PoleHeightAt g n r ε B ↔ _root_.Arithmetic2.SmoothCurve.FinrankInjStruct g n r ε B := by
  constructor
  · intro h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 P
    exact @h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 (polynomial_rings_eq_lem_1972 P)
  · intro h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 P
    exact @h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 (coreArithmeticDef_254 P)

theorem canonical (g n r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalHeightWith g n r a b B ↔ _root_.Arithmetic2.SmoothCurve.CanonicalHeightWith g n r a b B := by
  constructor
  · intro h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 P C
    exact @h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 (polynomial_rings_eq_lem_1972 P) (monoDef_18 C)
  · intro h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 P C
    exact @h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 (coreArithmeticDef_254 P) (coreArithmeticDef_1484 C)

theorem forms (g n d : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorFormsAt g n d ε B ↔ _root_.Arithmetic2.SmoothCurve.IsFinrankLtPred g n d ε B := by
  constructor
  · intro h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 P σ S
    exact @h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 (polynomial_rings_eq_lem_1972 P) (ArtinGaloisNs1546 σ) S
  · intro h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 P σ S
    exact @h F E core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850 core_arithmetic_le_lem_3670 core_arithmetic_le_lem_3792 core_arithmetic_le_lem_5312 (coreArithmeticDef_254 P) (coreArithmeticDef_1934 σ) S

theorem convexMeasureDef_638 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiFibre ↔ _root_.Arithmetic2.SmoothCurve.PsiFibre :=
  ⟨fun ⟨h, H⟩ => ⟨_, core_arithmetic_prop_lem_1636 0 4 h H⟩, fun ⟨h, H⟩ => ⟨_, absDef_250 0 4 h H⟩⟩

theorem core_arithmetic_eq_lem_17632 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds ↔ _root_.Arithmetic2.SmoothCurve.HeightAckermannBounds := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds _root_.Arithmetic2.SmoothCurve.HeightAckermannBounds
  exact forall_congr' fun s => and_congr (forall_congr' fun n => imp_congr_right fun _ => line _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => and_congr
      (imp_congr_right fun _ => and_congr (point _ _ _ _) (core_arithmetic_eq_lem_24118 _ _ _ _ _))
      (forall_congr' fun n => imp_congr_right fun _ => and_congr (pair _ _ _ _ _) (pole _ _ _ _ _)))

theorem core_arithmetic_eq_lem_7750 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalAckermannBounds ↔ _root_.Arithmetic2.SmoothCurve.CanonicalAckermannBounds := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalAckermannBounds _root_.Arithmetic2.SmoothCurve.CanonicalAckermannBounds
  exact forall_congr' fun s => forall_congr' fun g => forall_congr' fun n =>
    imp_congr_right fun _ => imp_congr_right fun _ => canonical _ _ _ _ _ _

theorem core_arithmetic_eq_lem_5808 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorAckermannBounds ↔ _root_.Arithmetic2.SmoothCurve.DivisorAckermannBounds := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorAckermannBounds _root_.Arithmetic2.SmoothCurve.DivisorAckermannBounds
  exact forall_congr' fun s => forall_congr' fun n => and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)

theorem named (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G ↔ _root_.Arithmetic2.SmoothCurve.SharpMordellExplicit G :=
  ⟨core_arithmetic_eq_lem_17928 G, core_arithmetic_eq_lem_3632 G⟩

theorem core_arithmetic_eq_lem_24688 (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G ↔ _root_.Arithmetic2.SmoothCurve.SharpMordellAllWith G :=
  ⟨core_arithmetic_eq_lem_4380 G, artin_galois_eq_lem_7280 G⟩

theorem IsAbsLePred180 (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G ↔ _root_.Arithmetic2.SmoothCurve.SharpMordellWith G :=
  ⟨core_arithmetic_eq_lem_13864 G, core_arithmetic_eq_lem_5640 G⟩

theorem core_arithmetic_eq_lem_25230 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorForms ↔ _root_.Arithmetic2.SmoothCurve.DivisorForms := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorForms _root_.Arithmetic2.SmoothCurve.DivisorForms
  rw [core_arithmetic_eq_lem_24346]
  exact forall_congr' fun s => forall_congr' fun n => and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)

theorem core_arithmetic_iff_lem_384 : _root_.SharpMordellConjecture.ExplicitInequalities ↔
    ((_root_.Arithmetic2.SmoothCurve.SharpMordellExplicit fun s => ack 19 (s + 5)) ∧
      _root_.Arithmetic2.SmoothCurve.SharpMordellAllWith fun s => ack 19 (s + 5)) := by
  unfold _root_.SharpMordellConjecture.ExplicitInequalities
  rw [named, core_arithmetic_eq_lem_24688]

theorem core_arithmetic_iff_lem_966 : _root_.SharpMordellConjecture.SharpInequality ↔
    (_root_.Arithmetic2.SmoothCurve.IsAbsIffPred36 ∧ _root_.Arithmetic2.SmoothCurve.IsFinrankExistsPred12 ∧ _root_.Arithmetic2.SmoothCurve.AbelianHeightsStruct172) :=
  and_congr ⟨core_arithmetic_eq_lem_9614, artin_galois_eq_lem_7238⟩ (and_congr ⟨core_arithmetic_eq_lem_3480, core_arithmetic_eq_lem_16270⟩ ⟨core_arithmetic_eq_lem_12218, core_arithmetic_eq_lem_18872⟩)

theorem core_arithmetic_iff_lem_88 : _root_.SharpMordellConjecture.Comparisons ↔
    (_root_.Arithmetic2.SmoothCurve.CompleteVarieties ∧ _root_.Arithmetic2.SmoothCurve.IsCoreArithmeticExistsPred12 ∧ _root_.Arithmetic2.SmoothCurve.IsCoreArithmeticLePred256 ∧
      _root_.Arithmetic2.SmoothCurve.SharpMordellAllWith (_root_.Arithmetic2.MilnorWood.nestedBound 24)) :=
  and_congr ⟨core_arithmetic_eq_lem_16854, core_arithmetic_eq_lem_18200⟩ (and_congr ⟨core_arithmetic_eq_lem_24334, core_arithmetic_eq_lem_9132⟩ (and_congr ⟨core_arithmetic_eq_lem_11084, oneOf⟩ core_arithmetic_iff_lem_764))

theorem abs_iff_lem_110 : _root_.SharpMordellConjecture.ExplicitConstantsForm ↔
    (_root_.Arithmetic2.SmoothCurve.IsCoreArithmeticLePred164 ∧ _root_.Arithmetic2.SmoothCurve.IsFinrankLePred78 (_root_.Arithmetic2.MilnorWood.nestedBound 24) ∧
      _root_.Arithmetic2.SmoothCurve.IsCoreArithmeticLtPred32 ∧ ∀ (F : Type) [Field F] [NumberField F] (P : _root_.Arithmetic2.SmoothCurve.Pair F),
        2 < 2 * P.C.genus + P.degree_2 → IsGLB {h | P.PolyFinrankProdStruct h} (_root_.Arithmetic2.SmoothCurve.absDef_102 F P)) :=
  and_congr ⟨core_arithmetic_eq_lem_7302, core_arithmetic_eq_lem_4242⟩ (and_congr core_arithmetic_iff_lem_132 (and_congr ⟨core_arithmetic_eq_lem_5298, core_arithmetic_eq_lem_23726⟩ least))

theorem core_arithmetic_iff_lem_438 : _root_.SharpMordellConjecture.AckermannBounds ↔
    ((_root_.Arithmetic2.SmoothCurve.SharpMordellWith fun s => ack 19 (s + 5)) ∧
      (_root_.Arithmetic2.SmoothCurve.DiscMordell fun s => ack 19 (s + 5)) ∧
      _root_.Arithmetic2.SmoothCurve.HeightAckermannBounds ∧ _root_.Arithmetic2.SmoothCurve.CanonicalAckermannBounds ∧ _root_.Arithmetic2.SmoothCurve.DivisorAckermannBounds) := by
  unfold _root_.SharpMordellConjecture.AckermannBounds
  rw [IsAbsLePred180, matrix_linear_eq_lem_10600, core_arithmetic_eq_lem_17632, core_arithmetic_eq_lem_7750, core_arithmetic_eq_lem_5808]

theorem core_arithmetic_iff_lem_792 : _root_.SharpMordellConjecture.AuxiliaryInequalities ↔
    (_root_.Arithmetic2.SmoothCurve.IsCoreArithmeticLePred448 ∧ _root_.Arithmetic2.SmoothCurve.PsiFibre ∧ _root_.Arithmetic2.SmoothCurve.IsFinrankExistsPred192) :=
  and_congr ⟨core_arithmetic_eq_lem_17310, artin_galois_eq_lem_7358⟩ (and_congr convexMeasureDef_638 ⟨core_arithmetic_eq_lem_16386, tensor_liouville_eq_lem_534⟩)

theorem core_arithmetic_iff_lem_340 : _root_.SharpMordellConjecture.Families ↔
    ((∀ g n : ℕ, 2 < 2 * g + n → _root_.Arithmetic2.SmoothCurve.IsSchemesCurvesExistsPred102 g n) ∧
      _root_.Arithmetic2.SmoothCurve.DivisorForms ∧ _root_.Arithmetic2.SmoothCurve.SchemesCurvesStruct204) :=
  and_congr (forall_congr' fun g => forall_congr' fun n => imp_congr_right fun _ => ⟨core_arithmetic_eq_lem_4702 g n, core_arithmetic_eq_lem_12570 g n⟩)
    (and_congr core_arithmetic_eq_lem_25230 ⟨core_arithmetic_eq_lem_8778, IsAbsExistsPred116⟩)

theorem core_arithmetic_iff_lem_128 : _root_.SharpMordellConjecture.Rings ↔
    (_root_.Arithmetic2.MilnorWood.PointHeightDiagonal ∧ _root_.Arithmetic2.MilnorWood.PairHeightDiagonal) :=
  Iff.of_eq (congrArg₂ And core_arithmetic_eq_lem_22700 core_arithmetic_eq_lem_24808)

end CoreArithmeticNs3610

end
