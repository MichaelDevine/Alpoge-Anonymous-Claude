module
public import Proofs.WittSubspace.DivisorialModelsExistsPred56
public import Proofs.CoreArithmetic.CoreArithmeticNs2554CoreArithmeticStruct252

@[expose] public section

namespace Arithmetic2.DivisorialModels
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.SchemeSetting Arithmetic2.CompleteVarieties

structure PolynomialRingsStruct232 : Prop where
  core_arithmetic_prop_lem_1492 : CoreArithmeticNs144.ArtinGaloisStruct72
  closure : CoreArithmeticNs144.ArtinGaloisStruct676
  dual : AbelianHeightsStruct214
  monic : Field.ArtinGaloisAlgebraNs
  count : WittSubspaceNs1084.IsFinrankAbsSumExistsPred2
  trdeg : SchemesCurvesStruct278
  basis : SchemesCurvesStruct112
  evaluation : MatrixDetInjStruct2

structure WittSubspaceNs1034 : Prop where
  sizes : ConvexMeasureNs2232
  val_fld_3950 : PolynomialRingsNs1742
  fraction : PolynomialRingsNs76
  coreArithmeticDef_992 : WittSubspaceNs1140
  descend : PolynomialRingsNs920
  val_fld_1906 : PolynomialRingsNs1984
  val_fld_1438 : PolynomialRingsNs1320
  conductor : PolynomialRingsNs22
  discr_log_prime_le_lem : PolynomialRingsNs2116
  val_fld_3738 : PolynomialRingsNs1184
  val_fld_5574 : MatrixLinearNs2156
  core_arithmetic_prop_lem_1400 : PolynomialRingsNs720
  generator : PolynomialRingsNs626
  val_fld_6268 : PolynomialRingsNs1064
  schemes_curves_eq_lem_248 : PolynomialRingsNs2064
  val_fld_22 : PolynomialRingsNs1686
  shadow : PolynomialRingsNs1128
  round : WittSubspaceNs1068
  combinatorics_graph_le_lem_1572 : WittSubspaceNs1040
  val_fld_5338 : IsWittSubspaceEqPred222
  val_fld_6312 : PolynomialRingsNs422
  generic : IsWittSubspaceEqPred310
  val_fld_3874 : AbelianHeightsNs226
  val_fld_2078 : AbelianHeightsNs416
  core_arithmetic_eq_of_log_lem_2 : AbelianHeightsNs390
  lang : AbelianHeightsNs368
  core_arithmetic_eq_lem_15902 : PolynomialRingsNs1572

theorem core_arithmetic_eq_lem_22660 (k : CompleteVarieties.CoreArithmeticStruct526) (s : CoreArithmeticNs908) (a : PolynomialRingsStruct232) (p : WittSubspaceNs1034) {G : ℕ → ℕ} (h₀ : CoreArithmeticNs3170 G)
    (IsMatrixLinearExistsPred212 : CoreArithmeticNs3494 G CoreArithmeticStruct370) : CoreArithmeticNs3494 (jump (jump G))^[99 ^ 0] fun H => IsCombinatoricsGraphExistsPred2 H fun _ => True := by
  replace IsMatrixLinearExistsPred212 : CoreArithmeticNs3494 G^[99 ^ 0] CoreArithmeticStruct370 := IsMatrixLinearExistsPred212
  have witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ i, PolynomialRingsNs10.CoreArithmeticNs134 G^[99 ^ i] := fun i => (IsMatrixLinearExistsPred212.at h₀ i (Nat.zero_le i)).core_arithmetic_eq_lem_13418.1
  have un := p.discr_log_prime_le_lem p.sizes p.fraction p.coreArithmeticDef_992 (p.val_fld_1438 a.core_arithmetic_prop_lem_1492 a.closure) p.conductor
  have ce := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => k.combinatorics_graph_eq_lem_5172 _ _ h
  have witt_subspace_prop_lem_328 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => k.transfer _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 0) (IsMatrixLinearExistsPred212.at h₀ 0).core_arithmetic_eq_lem_13418.2.2.2.2.2.2.1
  have mvpolyPolyDef_182 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => a.monic _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 0)
  have re := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => p.core_arithmetic_prop_lem_1400 p.sizes _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 0)
  have pt := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => s.val_fld_4324 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 1) (witt_subspace_prop_lem_328.at h₀ 1)
  have ge := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => p.generator p.sizes a.dual _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 1) (mvpolyPolyDef_182.at h₀ 1)
  have sh := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => p.shadow _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 2) (ce.at h₀ 2) (pt.at h₀ 2)
  have polynomialRingsDef_692 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => p.val_fld_6268 p.sizes p.val_fld_3950 p.fraction p.coreArithmeticDef_992 p.descend
    p.val_fld_1906 un p.val_fld_3738 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 2) (ge.at h₀ 2)
  have st := h₀.core_arithmetic_eq_lem_22326 3 fun _ h => p.schemes_curves_eq_lem_248 p.val_fld_3950 p.val_fld_5574 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 3) (re.at h₀ 3) (polynomialRingsDef_692.at h₀ 3)
  have galois_mem_lem := h₀.core_arithmetic_eq_lem_22326 4 fun _ h => p.val_fld_22 p.val_fld_5574 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 4) (re.at h₀ 4) (st.at h₀ 4)
  have convexMeasureDef_652 := h₀.core_arithmetic_eq_lem_22326 (P := fun H => IsCombinatoricsGraphExistsPred2 H (· = 1)) 5 fun _ h =>
    p.round _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 5) (sh.at h₀ 5) (galois_mem_lem.at h₀ 5)
  exact h₀.jump.core_arithmetic_eq_lem_1572 fun _ h => p.combinatorics_graph_le_lem_1572 s.card_le_lem_860 _ _ h ((convexMeasureDef_652.next h₀).at h₀.jump 0)

theorem core_arithmetic_prop_lem_260 (k : CompleteVarieties.CoreArithmeticStruct526) (s : CoreArithmeticNs908) (q : CoreArithmeticNs2554.CoreArithmeticStruct252) (a : PolynomialRingsStruct232) (p : WittSubspaceNs1034) {H : ℕ → ℕ} (h₁ : CoreArithmeticNs3170 H)
    (IsMatrixLinearExistsPred212 : CoreArithmeticNs3494 H^[99 ^ 0] CoreArithmeticStruct370) (fr : CoreArithmeticNs3494 H^[99 ^ 1] CoreArithmeticNs2554.IsValExistsPred16)
    (convexMeasureDef_652 : CoreArithmeticNs3494 H^[99 ^ 0] fun H => IsCombinatoricsGraphExistsPred2 H fun _ => True) :
    (IsWittSubspaceEqPred666 (jump H) ∧ LangVojtaWith (jump H) ∧ SchemeSetting.BombieriLangWith (jump H)) ∧
      (CoreArithmeticNs3494 H^[99 ^ 0] TensorLiouvilleTellNs.IsFinrankExistsPred64 → DivisorialModels.IsMvpolyPolyLogHeightLePred6 (jump H) ∧ IsWittSubspaceEqPred1030 (jump H)) := by
  have witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ i, PolynomialRingsNs10.CoreArithmeticNs134 H^[99 ^ i] := fun i => (IsMatrixLinearExistsPred212.at h₁ i (Nat.zero_le i)).core_arithmetic_eq_lem_13418.1
  have ce := h₁.core_arithmetic_eq_lem_22326 0 fun _ h => k.combinatorics_graph_eq_lem_5172 _ _ h
  have witt_subspace_prop_lem_328 := h₁.core_arithmetic_eq_lem_22326 0 fun _ h => k.transfer _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 0) (IsMatrixLinearExistsPred212.at h₁ 0).core_arithmetic_eq_lem_13418.2.2.2.2.2.2.1
  have hs := h₁.core_arithmetic_eq_lem_22326 0 fun _ h =>
    k.sections _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 0) (IsMatrixLinearExistsPred212.at h₁ 0).core_arithmetic_eq_lem_13418.2.2.2.2.2.2.2.1 (IsMatrixLinearExistsPred212.at h₁ 0).sumDef_416
  have mvpolyPolyIdealDef_138 := h₁.core_arithmetic_eq_lem_22326 0 fun _ h => p.val_fld_3874 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 0) (IsMatrixLinearExistsPred212.at h₁ 0).core_arithmetic_eq_lem_13418.2.2.1
  have pt := h₁.core_arithmetic_eq_lem_22326 1 fun _ h => s.val_fld_4324 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 1) (witt_subspace_prop_lem_328.at h₁ 1)
  have gp := h₁.core_arithmetic_eq_lem_22326 1 fun _ h => p.generic _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 1) (ce.at h₁ 1) (IsMatrixLinearExistsPred212.at h₁ 1).core_arithmetic_eq_lem_13418.2.2.2.2.2.2.2.1
  have IsProdLePred14 := h₁.core_arithmetic_eq_lem_22326 1 fun _ h => (s.infPlaceFinPlaceDef_4 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 1) (ce.at h₁ 1)).2 (IsMatrixLinearExistsPred212.at h₁ 1).core_arithmetic_eq_lem_18852
  have pa := h₁.core_arithmetic_eq_lem_22326 2 fun _ h => q.val_fld_1858 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 2) (ce.at h₁ 2) (pt.at h₁ 2) (fr.at h₁ 2)
  have mvpoly_poly_tot_deg_exists_lem_18 := h₁.core_arithmetic_eq_lem_22326 3 fun _ h => p.val_fld_5338 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 3) (pa.at h₁ 3) (convexMeasureDef_652.at h₁ 3)
  have fa := h₁.core_arithmetic_eq_lem_22326 4 fun _ h => p.val_fld_6312 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 4) (mvpolyPolyIdealDef_138.at h₁ 4) (pa.at h₁ 4) (mvpoly_poly_tot_deg_exists_lem_18.at h₁ 4)
  have hg := h₁.core_arithmetic_eq_lem_22326 5 fun _ h => p.val_fld_2078 s.card_le_lem_860 a.count _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 5) (mvpolyPolyIdealDef_138.at h₁ 5) (fa.at h₁ 5)
  have core_arithmetic_eq_lem_9548 := h₁.core_arithmetic_eq_lem_22326 6 fun _ h => (p.core_arithmetic_eq_of_log_lem_2 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 6) (mvpolyPolyIdealDef_138.at h₁ 6) (gp.at h₁ 6) (hg.at h₁ 6)).1 (IsProdLePred14.at h₁ 6)
  have lv := h₁.core_arithmetic_eq_lem_22326 7 fun _ h => (p.lang _ _ h (hs.at h₁ 7)).1 (core_arithmetic_eq_lem_9548.at h₁ 7)
  have matrixLinearDef_486 := h₁.core_arithmetic_eq_lem_22326 8 fun _ h => p.core_arithmetic_eq_lem_15902 a.trdeg a.basis a.evaluation q.base _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 8) (lv.at h₁ 8)
  have top : ∀ {i P}, i ≤ 99 → CoreArithmeticNs3494 H^[99 ^ i] P → P (jump H) := fun hi h => h _ (h₁.core_arithmetic_le_lem_926 hi)
  refine ⟨⟨top (by norm_num) core_arithmetic_eq_lem_9548, top (by norm_num) lv, top (by norm_num) matrixLinearDef_486⟩, fun core_arithmetic_eq_lem_20108 => ?_⟩
  have fs := h₁.core_arithmetic_eq_lem_22326 1 fun _ h => (s.infPlaceFinPlaceDef_4 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 1) (ce.at h₁ 1)).1 (core_arithmetic_eq_lem_20108.at h₁ 1)
  have witt_subspace_prop_lem_328 := h₁.core_arithmetic_eq_lem_22326 6 fun _ h => (p.core_arithmetic_eq_of_log_lem_2 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 6) (mvpolyPolyIdealDef_138.at h₁ 6) (gp.at h₁ 6) (hg.at h₁ 6)).2 (fs.at h₁ 6)
  have lt := h₁.core_arithmetic_eq_lem_22326 7 fun _ h => (p.lang _ _ h (hs.at h₁ 7)).2 (witt_subspace_prop_lem_328.at h₁ 7)
  exact ⟨top (by norm_num) witt_subspace_prop_lem_328, top (by norm_num) lt⟩

theorem core_arithmetic_prop_lem_242 (k : CompleteVarieties.CoreArithmeticStruct526) (k' : PolynomialRingsNs858.CoreArithmeticStruct526) (l : PolynomialRingsNs858.WittSubspaceNs1034) (s : CoreArithmeticNs908) (q : CoreArithmeticNs2554.CoreArithmeticStruct252)
    (a : PolynomialRingsStruct232) (p : WittSubspaceNs1034) (w : IsComputableEqPred30) (e : IsComputableEqPred54) : ExplicitInequalities := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  have up : ∀ {G P}, CoreArithmeticNs3170 G → CoreArithmeticNs3494 G P → CoreArithmeticNs3494 (jump (jump G))^[99 ^ 0] P := fun h₀ h _ h' =>
    h _ fun b => ((h₀.core_arithmetic_le_lem_3312 b).trans (h₀.jump.core_arithmetic_le_lem_3312 b)).trans (h' b)
  have weak := core_arithmetic_prop_lem_260 k s q a p w.1.jump.jump (up w.1 w.2.2)
    (CoreArithmeticNs2554.core_arithmetic_prop_lem_3766 k' l q w.1 fun _ h => (w.2.2 _ h).core_arithmetic_eq_lem_13418.1) (core_arithmetic_eq_lem_22660 k s a p w.1 w.2.2)
  have core_arithmetic_eq_lem_20108 := core_arithmetic_prop_lem_260 k s q a p e.1.jump.jump (up e.1 fun _ h => (e.2.2 _ h).weak)
    (CoreArithmeticNs2554.core_arithmetic_prop_lem_3766 k' l q e.1 fun _ h => (e.2.2 _ h).weak.core_arithmetic_eq_lem_13418.1)
    (core_arithmetic_eq_lem_22660 k s a p e.1 fun _ h => (e.2.2 _ h).weak)
  unfold ExplicitInequalities DivisorialModels.linearRecurrenceDef_166 DivisorialModels.coreArithmeticDef_2840
  rw [three, three]
  exact ⟨⟨k.prime_eq_of_computable_lem_2 _ (k.prime_eq_of_computable_lem_2 _ (k.prime_eq_of_computable_lem_2 _ w.2.1)), weak.1⟩,
    k.prime_eq_of_computable_lem_2 _ (k.prime_eq_of_computable_lem_2 _ (k.prime_eq_of_computable_lem_2 _ e.2.1)), core_arithmetic_eq_lem_20108.2 (up e.1 fun _ h => (e.2.2 _ h).core_arithmetic_eq_lem_18852)⟩

end Arithmetic2.DivisorialModels
