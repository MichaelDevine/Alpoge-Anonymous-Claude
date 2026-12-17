import Statements.SharpMordellConjecture
import Proofs.NumberField.NumberFieldFinrank13
import Proofs.NumberField.NumberFieldMvpolyMatrixExists
import Proofs.General.AuxLemmas676

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 1000000

noncomputable section

namespace NumberFieldNs3

theorem aux_eq_lem_11606 :
    @_root_.SharpMordellConjecture.Arithmetic.VojtaInequality.EffectiveForm.jump = @_root_.aux_sym_5167.V.aux_sym_7037.aux_sym_1727 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.diffHeight = @_root_.aux_sym_5167.aux_sym_7962.diffHeight_2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsDisc = @_root_.aux_sym_5167.aux_sym_7962.AuxNs2932 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.HeightLe = @_root_.aux_sym_5167.aux_sym_7962.auxDef_7252 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPluriform = @_root_.aux_sym_5167.aux_sym_7962.IsPluriform2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsIntegralForm = @_root_.aux_sym_5167.aux_sym_7962.auxDef_13581 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.HasUnitMass = @_root_.aux_sym_5167.aux_sym_7962.HasUnitMass2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.FormsLe = @_root_.aux_sym_5167.aux_sym_7962.FormsLe2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.extend = @_root_.aux_sym_5167.aux_sym_7962.aux_sym_383 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.regularOff = @_root_.aux_sym_5167.aux_sym_7962.regularOff_2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsDivisorDisc = @_root_.aux_sym_5167.aux_sym_7962.IsDivisorDisc2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorHeightLe = @_root_.aux_sym_5167.aux_sym_7962.DivisorHeightLe2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPolarForm = @_root_.aux_sym_5167.aux_sym_7962.IsPolarForm2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PolarFormsLe = @_root_.aux_sym_5167.aux_sym_7962.PolarFormsLe2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.SamePoints = @_root_.aux_sym_5167.aux_sym_7962.SamePoints2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.formsOn = @_root_.aux_sym_5167.AuxNs2369.submoduleDef_49 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.constants = @_root_.aux_sym_5167.AuxNs2369.aux_sym_391 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.localRing = @_root_.aux_sym_5167.AuxNs2369.aux_sym_5398 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.VanishesAt = @_root_.aux_sym_5167.AuxNs2369.AuxNs4283 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.bound = @_root_.aux_sym_5167.AuxNs2369.bound ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.power = @_root_.aux_sym_5167.AuxNs2369.aux_decl_196 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.pluriformsOn = @_root_.aux_sym_5167.AuxNs2369.pluriformsOn_2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsLogarithmic = @_root_.aux_sym_5167.AuxNs2369.IsLogarithmic2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HasValue = @_root_.aux_sym_5167.AuxNs2369.AuxNs2277 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.jacobianWith = @_root_.aux_sym_5167.AuxNs2369.jacobianWith_2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsDualising = @_root_.aux_sym_5167.AuxNs2369.IsDualising2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsNodal = @_root_.aux_sym_5167.AuxNs2369.auxDef_4549 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsUnitAt = @_root_.aux_sym_5167.AuxNs2369.AuxNs5534 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Value = @_root_.aux_sym_5167.AuxNs2369.algHomDef_4 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsFrame = @_root_.aux_sym_5167.AuxNs2369.AuxNs564 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsImage = @_root_.aux_sym_5167.AuxNs2369.auxDef_197 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPresentation = @_root_.aux_sym_5167.AuxNs2369.aux_decl_163 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Base = @_root_.aux_sym_5167.AuxNs2369.Base ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsNodalChart = @_root_.aux_sym_5167.AuxNs2369.IsNodalChart2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsAmple = @_root_.aux_sym_5167.AuxNs2369.schemeDef_130 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.primeSum = @_root_.aux_sym_5167.aux_sym_7962.primeSum_2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsPointedCurve = @_root_.aux_sym_5167.aux_sym_7962.IsPointedCurve2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.GoodReduction = @_root_.aux_sym_5167.aux_sym_7962.AuxNs919 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.IsMarkedDisc = @_root_.aux_sym_5167.aux_sym_7962.IsMarkedDisc2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedReduction = @_root_.aux_sym_5167.aux_sym_7962.MarkedReduction2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedHeightLe = @_root_.aux_sym_5167.aux_sym_7962.MarkedHeightLe2 ∧
    @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorReduction = @_root_.aux_sym_5167.aux_sym_7962.DivisorReduction2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem aux_eq_lem_15676 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound = @_root_.aux_sym_5167.aux_sym_7962.nestedBound_2 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound _root_.aux_sym_5167.aux_sym_7962.nestedBound_2
  rw [aux_eq_lem_11606.1]

theorem aux_eq_lem_8315 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightAt = @_root_.aux_sym_5167.aux_sym_7962.PointHeightAt2 := rfl

theorem aux_eq_lem_14632 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal = @_root_.aux_sym_5167.aux_sym_7962.PointHeightDiagonal2 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PointHeightDiagonal _root_.aux_sym_5167.aux_sym_7962.PointHeightDiagonal2
  rw [aux_eq_lem_15676, aux_eq_lem_8315]

theorem aux_eq_lem_5046 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.MarkedHeightAt = @_root_.aux_sym_5167.aux_sym_7962.MarkedHeightAt2 := rfl

theorem aux_eq_lem_6761 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.DivisorHeightAt = @_root_.aux_sym_5167.aux_sym_7962.DivisorHeightAt2 := rfl

theorem aux_eq_lem_8574 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightWith = @_root_.aux_sym_5167.aux_sym_7962.PairHeightWith2 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightWith _root_.aux_sym_5167.aux_sym_7962.PairHeightWith2
  rw [aux_eq_lem_5046, aux_eq_lem_6761]

theorem aux_eq_lem_15979 : @_root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal = @_root_.aux_sym_5167.aux_sym_7962.PairHeightDiagonal2 := by
  delta _root_.SharpMordellConjecture.Arithmetic.MilnorWood.PairHeightDiagonal _root_.aux_sym_5167.aux_sym_7962.PairHeightDiagonal2
  rw [aux_eq_lem_15676, aux_eq_lem_8574]

abbrev auxDef_7050 {F : Type} [Field F] (C : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve F) : _root_.aux_sym_5167.AuxNs2369 F :=
  @_root_.aux_sym_5167.AuxNs2369.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev auxDef_11575 {F : Type} [Field F] (C : _root_.aux_sym_5167.AuxNs2369 F) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve F :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.mk F _ C.X C.hom C.smooth C.proper C.integral

abbrev auxDef_1010 {F : Type} [Field F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) : _root_.aux_sym_5167.AuxNs2369.Pair F :=
  @_root_.aux_sym_5167.AuxNs2369.Pair.mk F _ (auxDef_7050 P.C) P.x P.Δ P.closed P.off

abbrev aux_decl_605 {F : Type} [Field F] (P : _root_.aux_sym_5167.AuxNs2369.Pair F) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.mk F _ (auxDef_11575 P.C) P.x P.Δ P.closed P.off

abbrev auxDef_9241 {F : Type} [Field F] {P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F} {E : Type} [Field E] [Algebra F E] {n : ℕ}
    (σ : P.Split E n) : (auxDef_1010 P).AuxStruct11 E n :=
  @_root_.aux_sym_5167.AuxNs2369.Pair.AuxStruct11.mk F _ (auxDef_1010 P) E _ _ n (auxDef_7050 σ.C) σ.p σ.x σ.y σ.change σ.point
    σ.injective σ.divisor

abbrev AuxNs3475 {F : Type} [Field F] {P : _root_.aux_sym_5167.AuxNs2369.Pair F} {E : Type} [Field E] [Algebra F E] {n : ℕ}
    (σ : P.AuxStruct11 E n) : (aux_decl_605 P).Split E n :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.Split.mk F _ (aux_decl_605 P) E _ _ n (auxDef_11575 σ.C) σ.p σ.x σ.y σ.change σ.point
    σ.injective σ.divisor

abbrev auxDef_4507 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily) : _root_.aux_sym_5167.AuxNs2369.AuxStruct314 :=
  @_root_.aux_sym_5167.AuxNs2369.AuxStruct314.mk Φ.X Φ.T Φ.π Φ.b Φ.integral Φ.proper Φ.properBase Φ.connected Φ.θ Φ.ne Φ.c
    Φ.chart

abbrev auxDef_2727 (Φ : _root_.aux_sym_5167.AuxNs2369.AuxStruct314) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.NodalFamily.mk Φ.X Φ.T Φ.π Φ.b Φ.integral Φ.proper Φ.scheme_alg_hom_of_number_field_lem Φ.connected Φ.θ Φ.ne Φ.c
    Φ.aux_sym_7565

abbrev auxDef_2725 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily) : _root_.aux_sym_5167.AuxNs2369.AuxStruct323 :=
  @_root_.aux_sym_5167.AuxNs2369.AuxStruct323.mk (auxDef_4507 Φ.toNodalFamily) Φ.Z Φ.z Φ.closed Φ.etale Φ.f Φ.equation

abbrev aux_decl_744 (Φ : _root_.aux_sym_5167.AuxNs2369.AuxStruct323) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily.mk (auxDef_2727 Φ.toAuxStruct314) Φ.Z Φ.z Φ.closed Φ.etale Φ.f Φ.aux_sym_4716

abbrev auxDef_11670 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily) : _root_.aux_sym_5167.AuxNs2369.AuxStruct308 :=
  @_root_.aux_sym_5167.AuxNs2369.AuxStruct308.mk (auxDef_2725 Φ.toPointedFamily) Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.ample Φ.pos Φ.presentation

abbrev auxDef_11469 (Φ : _root_.aux_sym_5167.AuxNs2369.AuxStruct308) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily :=
  @_root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily.mk (aux_decl_744 Φ.toAuxStruct323) Φ.ν Φ.ν' Φ.s Φ.r Φ.k Φ.aux_sym_7363 Φ.pos Φ.presentation

abbrev auxDef_11386 (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) : _root_.aux_sym_5167.AuxNs2369.numberFieldDef_179 :=
  fun F aux_sym_7635 aux_sym_4725 P => @h F aux_sym_7635 aux_sym_4725 (aux_decl_605 P)

abbrev aux_decl_1006 (h : _root_.aux_sym_5167.AuxNs2369.numberFieldDef_179) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction :=
  fun F aux_sym_7635 aux_sym_4725 P => @h F aux_sym_7635 aux_sym_4725 (auxDef_1010 P)

theorem aux_lem_26914 (Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedFamily) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) (w : ℝ)
    (H : Φ.HasHeight s r k n P w) : (auxDef_2725 Φ).schemeNumberFieldFinrankDef s r k n (auxDef_1010 P) w := by
  obtain ⟨E, aux_sym_7167, aux_sym_4350, aux_sym_725, σ, aux_sym_5108⟩ := H
  exact ⟨E, aux_sym_7167, aux_sym_4350, aux_sym_725, auxDef_9241 σ, aux_sym_5108⟩

theorem aux_lem_2584 (Φ : _root_.aux_sym_5167.AuxNs2369.AuxStruct323) {ν ν' : ℕ} (s : Fin ν → Φ.X.functionField)
    (r : Fin ν' → Φ.X.functionField) (k n : ℕ) {F : Type} [Field F] (P : _root_.aux_sym_5167.AuxNs2369.Pair F) (w : ℝ)
    (H : Φ.schemeNumberFieldFinrankDef s r k n P w) : (aux_decl_744 Φ).HasHeight s r k n (aux_decl_605 P) w := by
  obtain ⟨E, aux_sym_7167, aux_sym_4350, aux_sym_725, σ, aux_sym_5108⟩ := H
  exact ⟨E, aux_sym_7167, aux_sym_4350, aux_sym_725, AuxNs3475 σ, aux_sym_5108⟩

theorem aux_lem_23620 (γ n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsHeightOfPsi γ n h) :
    _root_.aux_sym_5167.AuxNs2369.numberFieldDef_109 γ n (auxDef_11386 h) := by
  intro Φ
  obtain ⟨c, hc⟩ := H (auxDef_11469 Φ)
  exact ⟨c, fun F aux_sym_7635 aux_sym_4725 P w hg hw =>
    @hc F aux_sym_7635 aux_sym_4725 (aux_decl_605 P) w hg (aux_lem_2584 Φ.toAuxStruct323 Φ.s Φ.r Φ.k (n - 1) P w hw)⟩

theorem aux_lem_17253 (γ n : ℕ) (h : _root_.aux_sym_5167.AuxNs2369.numberFieldDef_179) (H : _root_.aux_sym_5167.AuxNs2369.numberFieldDef_109 γ n h) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsHeightOfPsi γ n (aux_decl_1006 h) := by
  intro Φ
  obtain ⟨c, hc⟩ := H (auxDef_11670 Φ)
  exact ⟨c, fun F aux_sym_7635 aux_sym_4725 P w hg hw =>
    @hc F aux_sym_7635 aux_sym_4725 (auxDef_1010 P) w hg (aux_lem_26914 Φ.toPointedFamily Φ.s Φ.r Φ.k (n - 1) P w hw)⟩

theorem aux_lem_13908 (γ n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairFunction) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPsiHeight γ n h) :
    _root_.aux_sym_5167.AuxNs2369.numberFieldDef_196 γ n (auxDef_11386 h) := by
  obtain ⟨Φ, ν, ν', s, r, k, c, ha, hf, hk, hp, hw⟩ := H
  refine ⟨auxDef_2725 Φ, ν, ν', s, r, k, c, ha, fun K i C x y => @hf K i (auxDef_11575 C) x y, hk, hp, ?_⟩
  intro F aux_sym_7635 aux_sym_4725 P hg hd
  obtain ⟨w, ⟨E, aux_sym_7167, aux_sym_4350, aux_sym_725, σ, aux_sym_5108⟩, hc⟩ := @hw F aux_sym_7635 aux_sym_4725 (aux_decl_605 P) hg hd
  exact ⟨w, ⟨E, aux_sym_7167, aux_sym_4350, aux_sym_725, auxDef_9241 σ, aux_sym_5108⟩, hc⟩

theorem aux_decl_666 (γ n : ℕ) (h : _root_.aux_sym_5167.AuxNs2369.numberFieldDef_179) (H : _root_.aux_sym_5167.AuxNs2369.numberFieldDef_196 γ n h) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.IsPsiHeight γ n (aux_decl_1006 h) := by
  obtain ⟨Φ, ν, ν', s, r, k, c, ha, hf, hk, hp, hw⟩ := H
  refine ⟨aux_decl_744 Φ, ν, ν', s, r, k, c, ha, fun K i C x y => @hf K i (auxDef_7050 C) x y, hk, hp, ?_⟩
  intro F aux_sym_7635 aux_sym_4725 P hg hd
  obtain ⟨w, ⟨E, aux_sym_7167, aux_sym_4350, aux_sym_725, σ, aux_sym_5108⟩, hc⟩ := @hw F aux_sym_7635 aux_sym_4725 (auxDef_1010 P) hg hd
  exact ⟨w, ⟨E, aux_sym_7167, aux_sym_4350, aux_sym_725, AuxNs3475 σ, aux_sym_5108⟩, hc⟩

theorem aux_lem_12429 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists) : _root_.aux_sym_5167.AuxNs2369.numberFieldDef_171 := by
  intro γ n h1 h2
  obtain ⟨h, hh, hu⟩ := H γ n h1 h2
  refine ⟨auxDef_11386 h, aux_lem_23620 γ n h hh, fun h' => ⟨fun H' => ?_, fun H' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hu (aux_decl_1006 h')).1 (aux_lem_17253 γ n h' H')
    exact ⟨c, fun F aux_sym_7635 aux_sym_4725 P hg hd => @hc F aux_sym_7635 aux_sym_4725 (aux_decl_605 P) hg hd⟩
  · obtain ⟨c, hc⟩ := H'
    exact aux_lem_23620 γ n (aux_decl_1006 h') ((hu (aux_decl_1006 h')).2 ⟨c, fun F aux_sym_7635 aux_sym_4725 P hg hd => @hc F aux_sym_7635 aux_sym_4725 (auxDef_1010 P) hg hd⟩)

theorem aux_lem_23188 (H : _root_.aux_sym_5167.AuxNs2369.numberFieldDef_171) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiExists := by
  intro γ n h1 h2
  obtain ⟨h, hh, hu⟩ := H γ n h1 h2
  refine ⟨aux_decl_1006 h, aux_lem_17253 γ n h hh, fun h' => ⟨fun H' => ?_, fun H' => ?_⟩⟩
  · obtain ⟨c, hc⟩ := (hu (auxDef_11386 h')).1 (aux_lem_23620 γ n h' H')
    exact ⟨c, fun F aux_sym_7635 aux_sym_4725 P hg hd => @hc F aux_sym_7635 aux_sym_4725 (auxDef_1010 P) hg hd⟩
  · obtain ⟨c, hc⟩ := H'
    exact aux_lem_17253 γ n (auxDef_11386 h') ((hu (auxDef_11386 h')).2 ⟨c, fun F aux_sym_7635 aux_sym_4725 P hg hd => @hc F aux_sym_7635 aux_sym_4725 (aux_decl_605 P) hg hd⟩)

theorem aux_lem_4563 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll) : _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_9 := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (aux_decl_1006 h) (aux_lem_17253 γ n h hh)
  exact ⟨C, fun F aux_sym_7635 aux_sym_4725 hr P hg hd => @hC F aux_sym_7635 aux_sym_4725 hr (aux_decl_605 P) hg hd⟩

theorem aux_sym_7024 (H : _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_9) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAll := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (auxDef_11386 h) (aux_lem_23620 γ n h hh)
  exact ⟨C, fun F aux_sym_7635 aux_sym_4725 hr P hg hd => @hC F aux_sym_7635 aux_sym_4725 hr (auxDef_1010 P) hg hd⟩

theorem aux_lem_15834 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad) : _root_.aux_sym_5167.AuxNs2369.numberFieldDef_158 :=
  fun F aux_sym_7635 aux_sym_4725 P => @H F aux_sym_7635 aux_sym_4725 (aux_decl_605 P)

theorem aux_lem_24524 (H : _root_.aux_sym_5167.AuxNs2369.numberFieldDef_158) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.FiniteBad :=
  fun F aux_sym_7635 aux_sym_4725 P => @H F aux_sym_7635 aux_sym_4725 (auxDef_1010 P)

theorem aux_lem_21855 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Complete) : _root_.aux_sym_5167.AuxNs2369.AuxNs416 := by
  intro g m h
  obtain ⟨N, Φ, hΦ⟩ := H g m h
  refine ⟨N, fun i => auxDef_11670 (Φ i), fun F aux_sym_7635 aux_sym_4725 P hg hd => ?_⟩
  obtain ⟨i, w, hw⟩ := @hΦ F aux_sym_7635 aux_sym_4725 (aux_decl_605 P) hg hd
  exact ⟨i, w, aux_lem_26914 (Φ i).toPointedFamily (Φ i).s (Φ i).r (Φ i).k m (aux_decl_605 P) w hw⟩

theorem aux_lem_23600 (H : _root_.aux_sym_5167.AuxNs2369.AuxNs416) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Complete := by
  intro g m h
  obtain ⟨N, Φ, hΦ⟩ := H g m h
  refine ⟨N, fun i => auxDef_11469 (Φ i), fun F aux_sym_7635 aux_sym_4725 P hg hd => ?_⟩
  obtain ⟨i, w, hw⟩ := @hΦ F aux_sym_7635 aux_sym_4725 (auxDef_1010 P) hg hd
  exact ⟨i, w, aux_lem_2584 (Φ i).toAuxStruct323 (Φ i).s (Φ i).r (Φ i).k m (auxDef_1010 P) w hw⟩

theorem aux_lem_31465 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Comparable) : _root_.aux_sym_5167.AuxNs2369.numberFieldDef_6 := by
  intro Φ Ψ g m h
  obtain ⟨c, hc⟩ := H (auxDef_11469 Φ) (auxDef_11469 Ψ) g m h
  exact ⟨c, fun F aux_sym_7635 aux_sym_4725 P w w' hg hw hw' => @hc F aux_sym_7635 aux_sym_4725 (aux_decl_605 P) w w' hg
    (aux_lem_2584 Φ.toAuxStruct323 Φ.s Φ.r Φ.k m P w hw) (aux_lem_2584 Ψ.toAuxStruct323 Ψ.s Ψ.r Ψ.k m P w' hw')⟩

theorem aux_lem_11812 (H : _root_.aux_sym_5167.AuxNs2369.numberFieldDef_6) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Comparable := by
  intro Φ Ψ g m h
  obtain ⟨c, hc⟩ := H (auxDef_11670 Φ) (auxDef_11670 Ψ) g m h
  exact ⟨c, fun F aux_sym_7635 aux_sym_4725 P w w' hg hw hw' => @hc F aux_sym_7635 aux_sym_4725 (auxDef_1010 P) w w' hg
    (aux_lem_26914 Φ.toPointedFamily Φ.s Φ.r Φ.k m P w hw) (aux_lem_26914 Ψ.toPointedFamily Ψ.s Ψ.r Ψ.k m P w' hw')⟩

theorem aux_lem_14348 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiOfOne) : _root_.aux_sym_5167.AuxNs2369.auxDef_7545 := by
  intro γ n h1 h2 h hh
  exact aux_lem_23620 γ n (aux_decl_1006 h) (H γ n h1 h2 (aux_decl_1006 h) (aux_decl_666 γ n h hh))

theorem oneOf (H : _root_.aux_sym_5167.AuxNs2369.auxDef_7545) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiOfOne := by
  intro γ n h1 h2 h hh
  exact aux_lem_17253 γ n (auxDef_11386 h) (H γ n h1 h2 (auxDef_11386 h) (aux_lem_13908 γ n h hh))

theorem aux_lem_5681 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G) : _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_43 G := by
  intro γ n h1 h2 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h2 (aux_decl_1006 h) (aux_lem_17253 γ n h hh)
  exact ⟨c, fun s F aux_sym_7635 aux_sym_4725 hr hs P hg hd => @hc s F aux_sym_7635 aux_sym_4725 hr hs (aux_decl_605 P) hg hd⟩

theorem aux_lem_23299 (G : ℕ → ℕ) (H : _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_43 G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G := by
  intro γ n h1 h2 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h2 (auxDef_11386 h) (aux_lem_23620 γ n h hh)
  exact ⟨c, fun s F aux_sym_7635 aux_sym_4725 hr hs P hg hd => @hc s F aux_sym_7635 aux_sym_4725 hr hs (auxDef_1010 P) hg hd⟩

theorem eq_of_number_field_lem_49 {F : Type} [Field F] [NumberField F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) :
    _root_.aux_sym_5167.AuxNs2369.Pair.numberFieldPolyFinrankDef_55 (auxDef_1010 P) = _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.DiscLe P := rfl

theorem aux_sym_8564 {F : Type} [Field F] [NumberField F] (P : _root_.aux_sym_5167.AuxNs2369.Pair F) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair.DiscLe (aux_decl_605 P) = _root_.aux_sym_5167.AuxNs2369.Pair.numberFieldPolyFinrankDef_55 P := rfl

theorem eq_of_number_field_lem_34 {F : Type} [Field F] [NumberField F] (P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F) :
    _root_.aux_sym_5167.AuxNs2369.auxDef_2278 F (auxDef_1010 P) = _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.discHeight F P :=
  congrArg (fun Q : ℝ → Prop => sInf {h | Q h}) (eq_of_number_field_lem_49 P)

theorem valueOf {F : Type} [Field F] [NumberField F] (P : _root_.aux_sym_5167.AuxNs2369.Pair F) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.discHeight F (aux_decl_605 P) = _root_.aux_sym_5167.AuxNs2369.auxDef_2278 F P :=
  congrArg (fun Q : ℝ → Prop => sInf {h | Q h}) (aux_sym_8564 P)

theorem aux_lem_9407 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi) : _root_.aux_sym_5167.AuxNs2369.auxDef_4946 := by
  intro γ n h1 h2 Φ
  obtain ⟨c, hc⟩ := aux_lem_23620 γ n _ (H γ n h1 h2) Φ
  refine ⟨c, fun F aux_sym_7635 aux_sym_4725 P w hg hw => ?_⟩
  rw [← valueOf P]
  exact @hc F aux_sym_7635 aux_sym_4725 P w hg hw

theorem aux_lem_5530 (H : _root_.aux_sym_5167.AuxNs2369.auxDef_4946) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscIsPsi := by
  intro γ n h1 h2 Φ
  obtain ⟨c, hc⟩ := aux_lem_17253 γ n _ (H γ n h1 h2) Φ
  refine ⟨c, fun F aux_sym_7635 aux_sym_4725 P w hg hw => ?_⟩
  rw [← eq_of_number_field_lem_34 P]
  exact @hc F aux_sym_7635 aux_sym_4725 P w hg hw

theorem aux_lem_1461 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc G) : _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_107 G := by
  intro s F aux_sym_7635 aux_sym_4725 P hr hy hs
  rw [← valueOf P]
  exact @H s F aux_sym_7635 aux_sym_4725 (aux_decl_605 P) hr hy hs

theorem aux_lem_3401 (G : ℕ → ℕ) (H : _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_107 G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc G := by
  intro s F aux_sym_7635 aux_sym_4725 P hr hy hs
  rw [← eq_of_number_field_lem_34 P]
  exact @H s F aux_sym_7635 aux_sym_4725 (auxDef_1010 P) hr hy hs

theorem aux_lem_6869 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscsOfWeil) : _root_.aux_sym_5167.AuxNs2369.auxDef_5629 := by
  intro g n h Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n h (aux_decl_744 Φ) ν ν' s r k ha hk hp
  exact ⟨c, fun F aux_sym_7635 aux_sym_4725 P w hg hw =>
    (congrFun (aux_sym_8564 P) (w + c)).mp (@hc F aux_sym_7635 aux_sym_4725 (aux_decl_605 P) w hg (aux_lem_2584 Φ s r k n P w hw))⟩

theorem aux_lem_30652 (H : _root_.aux_sym_5167.AuxNs2369.auxDef_5629) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscsOfWeil := by
  intro g n h Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n h (auxDef_2725 Φ) ν ν' s r k ha hk hp
  exact ⟨c, fun F aux_sym_7635 aux_sym_4725 P w hg hw =>
    (congrFun (eq_of_number_field_lem_49 P) (w + c)).mp (@hc F aux_sym_7635 aux_sym_4725 (auxDef_1010 P) w hg (aux_lem_26914 Φ s r k n P w hw))⟩

theorem aux_lem_23240 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G) : _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_3 G := by
  intro γ n h1 h2
  obtain ⟨hp, hi⟩ := H γ n h1 h2
  refine ⟨?_, ?_⟩
  · intro Φ
    obtain ⟨c, hc⟩ := aux_lem_23620 γ n _ hp Φ
    refine ⟨c, fun F aux_sym_7635 aux_sym_4725 P w hg hw => ?_⟩
    rw [← valueOf P]
    exact @hc F aux_sym_7635 aux_sym_4725 P w hg hw
  · intro r s ε hr hs he F aux_sym_7635 aux_sym_4725 hd P hg hn
    rw [← valueOf P]
    exact @hi r s ε hr hs he F aux_sym_7635 aux_sym_4725 hd (aux_decl_605 P) hg hn

theorem aux_lem_4751 (G : ℕ → ℕ) (H : _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_3 G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G := by
  intro γ n h1 h2
  obtain ⟨hp, hi⟩ := H γ n h1 h2
  refine ⟨?_, ?_⟩
  · intro Φ
    obtain ⟨c, hc⟩ := aux_lem_17253 γ n _ hp Φ
    refine ⟨c, fun F aux_sym_7635 aux_sym_4725 P w hg hw => ?_⟩
    rw [← eq_of_number_field_lem_34 P]
    exact @hc F aux_sym_7635 aux_sym_4725 P w hg hw
  · intro r s ε hr hs he F aux_sym_7635 aux_sym_4725 hd P hg hn
    rw [← eq_of_number_field_lem_34 P]
    exact @hi r s ε hr hs he F aux_sym_7635 aux_sym_4725 hd (auxDef_1010 P) hg hn

theorem aux_lem_17914 (G : ℕ → ℕ) (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G) : _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_48 G := by
  intro γ n h1 h3 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h3 (aux_decl_1006 h) (aux_decl_666 γ n h hh)
  exact ⟨c, fun s F aux_sym_7635 aux_sym_4725 hr hs P hg hd => @hc s F aux_sym_7635 aux_sym_4725 hr hs (aux_decl_605 P) hg hd⟩

theorem aux_lem_7294 (G : ℕ → ℕ) (H : _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_48 G) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G := by
  intro γ n h1 h3 h hh
  obtain ⟨c, hc⟩ := H γ n h1 h3 (auxDef_11386 h) (aux_lem_13908 γ n h hh)
  exact ⟨c, fun s F aux_sym_7635 aux_sym_4725 hr hs P hg hd => @hc s F aux_sym_7635 aux_sym_4725 hr hs (auxDef_1010 P) hg hd⟩

theorem aux_lem_22419 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilOfDiscs) : _root_.aux_sym_5167.AuxNs2369.auxDef_12521 := by
  intro g n hgn Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n hgn (aux_decl_744 Φ) ν ν' s r k ha hk hp
  refine ⟨c, ?_⟩
  intro F aux_sym_7635 aux_sym_4725 P w hg hw
  obtain ⟨E, aux_sym_7167, aux_sym_4350, aux_sym_725, σ, aux_sym_5108⟩ := hw
  exact @hc F aux_sym_7635 aux_sym_4725 (aux_decl_605 P) w hg ⟨E, aux_sym_7167, aux_sym_4350, aux_sym_725, AuxNs3475 σ, aux_sym_5108⟩

theorem aux_lem_23494 (H : _root_.aux_sym_5167.AuxNs2369.auxDef_12521) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilOfDiscs := by
  intro g n hgn Φ ν ν' s r k ha hk hp
  obtain ⟨c, hc⟩ := H g n hgn (auxDef_2725 Φ) ν ν' s r k ha hk hp
  refine ⟨c, ?_⟩
  intro F aux_sym_7635 aux_sym_4725 P w hg hw
  obtain ⟨E, aux_sym_7167, aux_sym_4350, aux_sym_725, σ, aux_sym_5108⟩ := hw
  exact @hc F aux_sym_7635 aux_sym_4725 (auxDef_1010 P) w hg ⟨E, aux_sym_7167, aux_sym_4350, aux_sym_725, auxDef_9241 σ, aux_sym_5108⟩

theorem aux_lem_21232 (H : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordell) : _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_110 := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (aux_decl_1006 h) (aux_decl_666 γ n h hh)
  exact ⟨C, fun F aux_sym_7635 aux_sym_4725 hr P hg hd => @hC F aux_sym_7635 aux_sym_4725 hr (aux_decl_605 P) hg hd⟩

theorem aux_lem_18313 (H : _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_110) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordell := by
  intro γ n r h1 h2 h3 ε hε h hh
  obtain ⟨C, hC⟩ := H γ n r h1 h2 h3 ε hε (auxDef_11386 h) (aux_lem_13908 γ n h hh)
  exact ⟨C, fun F aux_sym_7635 aux_sym_4725 hr P hg hd => @hC F aux_sym_7635 aux_sym_4725 hr (auxDef_1010 P) hg hd⟩

theorem aux_lem_6100 (g n : ℕ) (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedHeight g n) : _root_.aux_sym_5167.AuxNs2369.auxDef_8303 g n := by
  intro Φ ν ν' s r k ha hf hk hp d ε hε
  obtain ⟨B, hB⟩ := h (aux_decl_744 Φ) ν ν' s r k ha (fun K i C x y => @hf K i (auxDef_7050 C) x y) hk hp d ε hε
  refine ⟨B, ?_⟩
  intro F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 P σ S
  exact @hB F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 (aux_decl_605 P) (AuxNs3475 σ) S

theorem aux_lem_16284 (g n : ℕ) (h : _root_.aux_sym_5167.AuxNs2369.auxDef_8303 g n) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PointedHeight g n := by
  intro Φ ν ν' s r k ha hf hk hp d ε hε
  obtain ⟨B, hB⟩ := h (auxDef_2725 Φ) ν ν' s r k ha (fun K i C x y => @hf K i (auxDef_11575 C) x y) hk hp d ε hε
  refine ⟨B, ?_⟩
  intro F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 P σ S
  exact @hB F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 (auxDef_1010 P) (auxDef_9241 σ) S

theorem aux_lem_11410 (h : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SplittingProperties) : _root_.aux_sym_5167.AuxNs2369.numberFieldDef_155 := by
  intro F aux_sym_7635 aux_sym_4725 P E aux_sym_5959 aux_sym_6145 aux_sym_8537
  obtain ⟨h1, E', aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151, h_step_51152, ⟨σ⟩⟩ := @h F aux_sym_7635 aux_sym_4725 (aux_decl_605 P) E aux_sym_5959 aux_sym_6145 aux_sym_8537
  exact ⟨fun n τ => h1 n (AuxNs3475 τ), E', aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151, h_step_51152, ⟨auxDef_9241 σ⟩⟩

theorem aux_decl_616 (h : _root_.aux_sym_5167.AuxNs2369.numberFieldDef_155) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SplittingProperties := by
  intro F aux_sym_7635 aux_sym_4725 P E aux_sym_5959 aux_sym_6145 aux_sym_8537
  obtain ⟨h1, E', aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151, h_step_51152, ⟨σ⟩⟩ := @h F aux_sym_7635 aux_sym_4725 (auxDef_1010 P) E aux_sym_5959 aux_sym_6145 aux_sym_8537
  exact ⟨fun n τ => h1 n (auxDef_9241 τ), E', aux_sym_7167, aux_sym_4350, aux_sym_725, aux_sym_5151, h_step_51152, ⟨AuxNs3475 σ⟩⟩

theorem inverse {F : Type} [Field F] [NumberField F] :
    (∀ P : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.Pair F, aux_decl_605 (auxDef_1010 P) = P ∧ (auxDef_1010 P).C.aux_sym_2928 = P.C.genus ∧
      (auxDef_1010 P).aux_sym_327 = P.degree ∧ (auxDef_1010 P).aux_decl_261 = P.conductor) ∧
    (∀ P : _root_.aux_sym_5167.AuxNs2369.Pair F, auxDef_1010 (aux_decl_605 P) = P) ∧
    (∀ Φ : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.WeilFamily, auxDef_11469 (auxDef_11670 Φ) = Φ) ∧ ∀ Φ : _root_.aux_sym_5167.AuxNs2369.AuxStruct308, auxDef_11670 (auxDef_11469 Φ) = Φ :=
  ⟨fun _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ => rfl, fun _ => rfl, fun _ => rfl⟩

theorem aux_sym_7950 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith (_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound 24) ↔
    _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_43 (_root_.aux_sym_5167.aux_sym_7962.nestedBound_2 24) := by
  rw [aux_eq_lem_15676]
  exact ⟨aux_lem_5681 _, aux_lem_23299 _⟩

theorem aux_iff_lem_244 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellDisc (_root_.SharpMordellConjecture.Arithmetic.MilnorWood.nestedBound 24) ↔
    _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_107 (_root_.aux_sym_5167.aux_sym_7962.nestedBound_2 24) := by
  rw [aux_eq_lem_15676]
  exact ⟨aux_lem_1461 _, aux_lem_3401 _⟩

theorem least : _root_.SharpMordellConjecture.Least ↔ ∀ (F : Type) [Field F] [NumberField F] (P : _root_.aux_sym_5167.AuxNs2369.Pair F),
    2 < 2 * P.C.aux_sym_2928 + P.aux_sym_327 → IsGLB {h | P.numberFieldPolyFinrankDef_55 h} (_root_.aux_sym_5167.AuxNs2369.auxDef_2278 F P) :=
  ⟨fun H F aux_sym_7635 aux_sym_4725 P hy => @H F aux_sym_7635 aux_sym_4725 (aux_decl_605 P) hy, fun H F aux_sym_7635 aux_sym_4725 P hy => @H F aux_sym_7635 aux_sym_4725 (auxDef_1010 P) hy⟩

theorem aux_sym_8326 (G : ℕ → ℕ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscMordell G ↔ _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_37 G := by
  constructor
  · intro h s F aux_sym_7635 aux_sym_4725 P
    exact @h s F aux_sym_7635 aux_sym_4725 (aux_decl_605 P)
  · intro h s F aux_sym_7635 aux_sym_4725 P
    exact @h s F aux_sym_7635 aux_sym_4725 (auxDef_1010 P)

theorem line (n r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.LineHeightWith n r a b B ↔ _root_.aux_sym_5167.AuxNs2369.numberFieldPolyFinrankDef_21 n r a b B := by
  constructor
  · intro h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 P
    exact @h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 (aux_decl_605 P)
  · intro h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 P
    exact @h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 (auxDef_1010 P)

theorem point (g r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DiscHeightAt g r ε B ↔ _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_30 g r ε B := by
  constructor
  · intro h F aux_sym_7635 aux_sym_4725 C
    exact @h F aux_sym_7635 aux_sym_4725 (auxDef_11575 C)
  · intro h F aux_sym_7635 aux_sym_4725 C
    exact @h F aux_sym_7635 aux_sym_4725 (auxDef_7050 C)

theorem aux_sym_10313 (g r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightWith g r a b B ↔ _root_.aux_sym_5167.AuxNs2369.numberFieldLaurentFinrankDef_4 g r a b B := by
  constructor
  · intro h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 C
    exact @h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 (auxDef_11575 C)
  · intro h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 C
    exact @h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 (auxDef_7050 C)

theorem pair (g n r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PairHeightAt g n r ε B ↔ _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_27 g n r ε B := by
  constructor
  · intro h F aux_sym_7635 aux_sym_4725 P
    exact @h F aux_sym_7635 aux_sym_4725 (aux_decl_605 P)
  · intro h F aux_sym_7635 aux_sym_4725 P
    exact @h F aux_sym_7635 aux_sym_4725 (auxDef_1010 P)

theorem pole (g n r : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PoleHeightAt g n r ε B ↔ _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankAlgHomDef_2 g n r ε B := by
  constructor
  · intro h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 P
    exact @h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 (aux_decl_605 P)
  · intro h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 P
    exact @h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 (auxDef_1010 P)

theorem canonical (g n r : ℕ) (a b B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalHeightWith g n r a b B ↔ _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankCardDef_4 g n r a b B := by
  constructor
  · intro h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 P C
    exact @h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 (aux_decl_605 P) (auxDef_11575 C)
  · intro h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 P C
    exact @h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 (auxDef_1010 P) (auxDef_7050 C)

theorem forms (g n d : ℕ) (ε B : ℝ) :
    _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorFormsAt g n d ε B ↔ _root_.aux_sym_5167.AuxNs2369.finrankDef_22 g n d ε B := by
  constructor
  · intro h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 P σ S
    exact @h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 (aux_decl_605 P) (AuxNs3475 σ) S
  · intro h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 P σ S
    exact @h F E aux_sym_7635 aux_sym_4725 aux_sym_5959 aux_sym_6145 aux_sym_8537 (auxDef_1010 P) (auxDef_9241 σ) S

theorem aux_sym_7810 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.PsiFibre ↔ _root_.aux_sym_5167.AuxNs2369.auxDef_1826 :=
  ⟨fun ⟨h, H⟩ => ⟨_, aux_lem_13908 0 4 h H⟩, fun ⟨h, H⟩ => ⟨_, aux_decl_666 0 4 h H⟩⟩

theorem aux_lem_22832 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds ↔ _root_.aux_sym_5167.AuxNs2369.auxDef_9872 := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.HeightAckermannBounds _root_.aux_sym_5167.AuxNs2369.auxDef_9872
  exact forall_congr' fun s => and_congr (forall_congr' fun n => imp_congr_right fun _ => line _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => and_congr
      (imp_congr_right fun _ => and_congr (point _ _ _ _) (aux_sym_10313 _ _ _ _ _))
      (forall_congr' fun n => imp_congr_right fun _ => and_congr (pair _ _ _ _ _) (pole _ _ _ _ _)))

theorem aux_lem_9980 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalAckermannBounds ↔ _root_.aux_sym_5167.AuxNs2369.auxDef_2100 := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.CanonicalAckermannBounds _root_.aux_sym_5167.AuxNs2369.auxDef_2100
  exact forall_congr' fun s => forall_congr' fun g => forall_congr' fun n =>
    imp_congr_right fun _ => imp_congr_right fun _ => canonical _ _ _ _ _ _

theorem aux_lem_7505 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorAckermannBounds ↔ _root_.aux_sym_5167.AuxNs2369.auxDef_6722 := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorAckermannBounds _root_.aux_sym_5167.AuxNs2369.auxDef_6722
  exact forall_congr' fun s => forall_congr' fun n => and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)

theorem named (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellExplicit G ↔ _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_3 G :=
  ⟨aux_lem_23240 G, aux_lem_4751 G⟩

theorem aux_lem_31927 (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellAllWith G ↔ _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_43 G :=
  ⟨aux_lem_5681 G, aux_lem_23299 G⟩

theorem aux_decl_925 (G : ℕ → ℕ) : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.SharpMordellWith G ↔ _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_48 G :=
  ⟨aux_lem_17914 G, aux_lem_7294 G⟩

theorem aux_lem_32685 : _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorForms ↔ _root_.aux_sym_5167.AuxNs2369.auxDef_1869 := by
  unfold _root_.SharpMordellConjecture.Arithmetic.SmoothCurve.DivisorForms _root_.aux_sym_5167.AuxNs2369.auxDef_1869
  rw [aux_eq_lem_15676]
  exact forall_congr' fun s => forall_congr' fun n => and_congr
    (imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)
    (forall_congr' fun g => imp_congr_right fun _ => imp_congr_right fun _ => forms _ _ _ _ _)

theorem aux_iff_lem_703 : _root_.SharpMordellConjecture.ExplicitInequalities ↔
    ((_root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_3 fun s => ack 19 (s + 5)) ∧
      _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_43 fun s => ack 19 (s + 5)) := by
  unfold _root_.SharpMordellConjecture.ExplicitInequalities
  rw [named, aux_lem_31927]

theorem aux_iff_lem_1938 : _root_.SharpMordellConjecture.SharpInequality ↔
    (_root_.aux_sym_5167.AuxNs2369.numberFieldDef_171 ∧ _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_9 ∧ _root_.aux_sym_5167.AuxNs2369.numberFieldDef_158) :=
  and_congr ⟨aux_lem_12429, aux_lem_23188⟩ (and_congr ⟨aux_lem_4563, aux_sym_7024⟩ ⟨aux_lem_15834, aux_lem_24524⟩)

theorem aux_iff_lem_154 : _root_.SharpMordellConjecture.Comparisons ↔
    (_root_.aux_sym_5167.AuxNs2369.AuxNs416 ∧ _root_.aux_sym_5167.AuxNs2369.numberFieldDef_6 ∧ _root_.aux_sym_5167.AuxNs2369.auxDef_7545 ∧
      _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_43 (_root_.aux_sym_5167.aux_sym_7962.nestedBound_2 24)) :=
  and_congr ⟨aux_lem_21855, aux_lem_23600⟩ (and_congr ⟨aux_lem_31465, aux_lem_11812⟩ (and_congr ⟨aux_lem_14348, oneOf⟩ aux_sym_7950))

theorem number_field_iff_lem : _root_.SharpMordellConjecture.ExplicitConstantsForm ↔
    (_root_.aux_sym_5167.AuxNs2369.auxDef_4946 ∧ _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_107 (_root_.aux_sym_5167.aux_sym_7962.nestedBound_2 24) ∧
      _root_.aux_sym_5167.AuxNs2369.auxDef_5629 ∧ ∀ (F : Type) [Field F] [NumberField F] (P : _root_.aux_sym_5167.AuxNs2369.Pair F),
        2 < 2 * P.C.aux_sym_2928 + P.aux_sym_327 → IsGLB {h | P.numberFieldPolyFinrankDef_55 h} (_root_.aux_sym_5167.AuxNs2369.auxDef_2278 F P)) :=
  and_congr ⟨aux_lem_9407, aux_lem_5530⟩ (and_congr aux_iff_lem_244 (and_congr ⟨aux_lem_6869, aux_lem_30652⟩ least))

theorem aux_iff_lem_823 : _root_.SharpMordellConjecture.AckermannBounds ↔
    ((_root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_48 fun s => ack 19 (s + 5)) ∧
      (_root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_37 fun s => ack 19 (s + 5)) ∧
      _root_.aux_sym_5167.AuxNs2369.auxDef_9872 ∧ _root_.aux_sym_5167.AuxNs2369.auxDef_2100 ∧ _root_.aux_sym_5167.AuxNs2369.auxDef_6722) := by
  unfold _root_.SharpMordellConjecture.AckermannBounds
  rw [aux_decl_925, aux_sym_8326, aux_lem_22832, aux_lem_9980, aux_lem_7505]

theorem aux_iff_lem_1566 : _root_.SharpMordellConjecture.AuxiliaryInequalities ↔
    (_root_.aux_sym_5167.AuxNs2369.auxDef_12521 ∧ _root_.aux_sym_5167.AuxNs2369.auxDef_1826 ∧ _root_.aux_sym_5167.AuxNs2369.numberFieldFinrankDef_110) :=
  and_congr ⟨aux_lem_22419, aux_lem_23494⟩ (and_congr aux_sym_7810 ⟨aux_lem_21232, aux_lem_18313⟩)

theorem aux_iff_lem_618 : _root_.SharpMordellConjecture.Families ↔
    ((∀ g n : ℕ, 2 < 2 * g + n → _root_.aux_sym_5167.AuxNs2369.auxDef_8303 g n) ∧
      _root_.aux_sym_5167.AuxNs2369.auxDef_1869 ∧ _root_.aux_sym_5167.AuxNs2369.numberFieldDef_155) :=
  and_congr (forall_congr' fun g => forall_congr' fun n => imp_congr_right fun _ => ⟨aux_lem_6100 g n, aux_lem_16284 g n⟩)
    (and_congr aux_lem_32685 ⟨aux_lem_11410, aux_decl_616⟩)

theorem aux_iff_lem_241 : _root_.SharpMordellConjecture.Rings ↔
    (_root_.aux_sym_5167.aux_sym_7962.PointHeightDiagonal2 ∧ _root_.aux_sym_5167.aux_sym_7962.PairHeightDiagonal2) :=
  Iff.of_eq (congrArg₂ And aux_eq_lem_14632 aux_eq_lem_15979)

end NumberFieldNs3

end
