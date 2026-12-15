module
public import Proofs.ArtinGalois.CoreArithmeticNs2554MvpolyPolyEq
public import Proofs.CoreArithmetic.CompleteVarietiesCoreArithmeticStruct526

@[expose] public section

namespace Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 Arithmetic2.V.SchemeSetting

structure CoreArithmeticStruct252 : Prop where
  val_fld_6736 : SchemesCurvesNs816
  comap : PolynomialRingsComapNs
  base : PolynomialRingsNs346
  val_fld_6606 : PolynomialRingsNs1562
  val_fld_368 : SchemesCurvesNs320
  generators : SchemesCurvesNs508
  core_arithmetic_eq_lem_3552 : CoreArithmeticNs1116
  val_fld_4574 : ArtinGaloisNs2334
  val_fld_1858 : MatrixLinearNs2284
  core_arithmetic_eq_lem_10550 : CoreArithmeticNs3132
  val_fld_982 : CoreArithmeticNs2308
  absDef_100 : SchemesCurvesNs858

theorem core_arithmetic_prop_lem_3766 (k : PolynomialRingsNs858.CoreArithmeticStruct526) (l : PolynomialRingsNs858.WittSubspaceNs1034) (p : CoreArithmeticStruct252) {G : ℕ → ℕ} (h₀ : CoreArithmeticNs3170 G)
    (witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs3494 G PolynomialRingsNs10.CoreArithmeticNs134) : CoreArithmeticNs3494 (jump (jump G))^[99 ^ 1] IsValExistsPred16 := by
  replace witt_subspace_eq_of_mvpoly_poly_lem_350 : CoreArithmeticNs3494 G^[99 ^ 0] PolynomialRingsNs10.CoreArithmeticNs134 := witt_subspace_eq_of_mvpoly_poly_lem_350
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have polynomial_rings_exists_of_coeff_lem_6 := l.pole (l.finite k.pole l.place)
  have ce := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => k.combinatorics_graph_eq_lem_5172 _ _ h
  have convexMeasureDef_652 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => k.root _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0)
  have polynomial_rings_eq_lem := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => k.minpoly _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0)
  have fa := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => k.factor _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 1) (convexMeasureDef_652.at h₀ 1)
  have al := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => l.core_arithmetic_prop_lem_1492 polynomial_rings_exists_of_coeff_lem_6 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 1) (ce.at h₀ 1) (polynomial_rings_eq_lem.at h₀ 1)
  have sum_eq_lem_636 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => l.simple _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 2) (ce.at h₀ 2) (fa.at h₀ 2)
  have mvpolyPolyDef_182 := h₁.core_arithmetic_eq_lem_1572 fun _ h => l.model _ _ h ((witt_subspace_eq_of_mvpoly_poly_lem_350.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0) ((sum_eq_lem_636.next h₀).at h₁ 0)
  have matrixLinearDef_184 := h₁.core_arithmetic_eq_lem_1572 fun _ h => k.core_arithmetic_prop_lem_1492 _ _ h ((witt_subspace_eq_of_mvpoly_poly_lem_350.next h₀).at h₁ 0) ((convexMeasureDef_652.next h₀).at h₁ 0)
    ((polynomial_rings_eq_lem.next h₀).at h₁ 0)
  exact h₂.core_arithmetic_eq_lem_22326 0 fun _ h => p.val_fld_4574 k.dual k.ext (p.val_fld_6606 k.pole l.place p.comap) _ _ h
    (((witt_subspace_eq_of_mvpoly_poly_lem_350.next h₀).next h₁).at h₂ 0) (((ce.next h₀).next h₁).at h₂ 0) (matrixLinearDef_184.at h₂ 0) (mvpolyPolyDef_182.at h₂ 0)

theorem core_arithmetic_prop_lem_260 (k : CoreArithmeticStruct526) (s : CoreArithmeticNs908) (p : CoreArithmeticStruct252) {H : ℕ → ℕ} (h₁ : CoreArithmeticNs3170 H) (IsMatrixLinearExistsPred212 : CoreArithmeticNs3494 H^[99 ^ 0] CoreArithmeticStruct370)
    (fr : CoreArithmeticNs3494 H^[99 ^ 1] IsValExistsPred16) :
    IsSchemesCurvesEqPred322 (jump H) ∧ (CoreArithmeticNs3494 H^[99 ^ 0] TensorLiouvilleTellNs.IsFinrankExistsPred64 → IsSchemesCurvesEqPred234 (jump H)) := by
  have witt_subspace_eq_of_mvpoly_poly_lem_350 : ∀ i, PolynomialRingsNs10.CoreArithmeticNs134 H^[99 ^ i] := fun i => (IsMatrixLinearExistsPred212.at h₁ i (Nat.zero_le i)).core_arithmetic_eq_lem_13418.1
  have ce := h₁.core_arithmetic_eq_lem_22326 0 fun _ h => k.combinatorics_graph_eq_lem_5172 _ _ h
  have witt_subspace_prop_lem_328 := h₁.core_arithmetic_eq_lem_22326 0 fun _ h => k.transfer _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 0) (IsMatrixLinearExistsPred212.at h₁ 0).core_arithmetic_eq_lem_13418.2.2.2.2.2.2.1
  have hs := h₁.core_arithmetic_eq_lem_22326 0 fun _ h =>
    k.sections _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 0) (IsMatrixLinearExistsPred212.at h₁ 0).core_arithmetic_eq_lem_13418.2.2.2.2.2.2.2.1 (IsMatrixLinearExistsPred212.at h₁ 0).sumDef_416
  have gp := h₁.core_arithmetic_eq_lem_22326 0 fun _ h => s.genericPoint _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 0)
  have pt := h₁.core_arithmetic_eq_lem_22326 1 fun _ h => s.val_fld_4324 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 1) (witt_subspace_prop_lem_328.at h₁ 1)
  have IsProdLePred14 := h₁.core_arithmetic_eq_lem_22326 1 fun _ h => (s.infPlaceFinPlaceDef_4 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 1) (ce.at h₁ 1)).2 (IsMatrixLinearExistsPred212.at h₁ 1).core_arithmetic_eq_lem_18852
  have pa := h₁.core_arithmetic_eq_lem_22326 2 fun _ h => p.val_fld_1858 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 2) (ce.at h₁ 2) (pt.at h₁ 2) (fr.at h₁ 2)
  have matrixLinearDef_96 := h₁.core_arithmetic_eq_lem_22326 2 fun _ h => s.val_fld_916 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 2) (pt.at h₁ 2)
  have hb := h₁.core_arithmetic_eq_lem_22326 2 fun _ h => s.val_fld_1578 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 2) (pt.at h₁ 2) (hs.at h₁ 2)
  have complexAnalyticDef_134 := h₁.core_arithmetic_eq_lem_22326 2 fun _ h => s.val_fld_5280 s.card_le_lem_860 s.centre _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 2) (pt.at h₁ 2) (gp.at h₁ 2)
  have top := p.core_arithmetic_eq_lem_10550 s.card_le_lem_860 (s.dualBasis s.rank k.basis k.dual) s.rank k.evaluation
    (s.val_fld_2318 s.val_fld_5276 (s.val_fld_1754 s.schemesCurvesDef_644) k.wedge)
    (p.val_fld_368 p.val_fld_6736 s.rank k.evaluation p.base) _ _ (h₁.core_arithmetic_le_lem_572 3 (h₁.core_arithmetic_le_lem_926 (by norm_num)))
    (witt_subspace_eq_of_mvpoly_poly_lem_350 3) (gp.at h₁ 3) (complexAnalyticDef_134.at h₁ 3) (pa.at h₁ 3) (matrixLinearDef_96.at h₁ 3) (hb.at h₁ 3)
  refine ⟨top.2 (IsProdLePred14.at h₁ 3), fun core_arithmetic_eq_lem_20108 => top.1 ?_⟩
  exact (h₁.core_arithmetic_eq_lem_22326 1 fun _ h => (s.infPlaceFinPlaceDef_4 s.card_le_lem_860 _ _ h (witt_subspace_eq_of_mvpoly_poly_lem_350 1) (ce.at h₁ 1)).1 (core_arithmetic_eq_lem_20108.at h₁ 1)).at h₁ 3

theorem core_arithmetic_prop_lem_242 (k : CoreArithmeticStruct526) (k' : PolynomialRingsNs858.CoreArithmeticStruct526) (l : PolynomialRingsNs858.WittSubspaceNs1034) (s : CoreArithmeticNs908) (p : CoreArithmeticStruct252) (w : IsComputableEqPred30)
    (e : IsComputableEqPred54) : ExplicitInequalities := by
  have three : ∀ (f : (ℕ → ℕ) → ℕ → ℕ) G, f^[3] G = f (f (f G)) := fun _ _ => rfl
  have up : ∀ {G P}, CoreArithmeticNs3170 G → CoreArithmeticNs3494 G P → CoreArithmeticNs3494 (jump (jump G))^[99 ^ 0] P := fun h₀ h _ h' =>
    h _ fun b => ((h₀.core_arithmetic_le_lem_3312 b).trans (h₀.jump.core_arithmetic_le_lem_3312 b)).trans (h' b)
  have a := core_arithmetic_prop_lem_260 k s p w.1.jump.jump (up w.1 w.2.2) (core_arithmetic_prop_lem_3766 k' l p w.1 fun _ h => (w.2.2 _ h).core_arithmetic_eq_lem_13418.1)
  have b := core_arithmetic_prop_lem_260 k s p e.1.jump.jump (up e.1 fun _ h => (e.2.2 _ h).weak)
    (core_arithmetic_prop_lem_3766 k' l p e.1 fun _ h => (e.2.2 _ h).weak.core_arithmetic_eq_lem_13418.1)
  unfold ExplicitInequalities linearRecurrenceDef_166 coreArithmeticDef_2840
  rw [three, three]
  exact ⟨⟨k.prime_eq_of_computable_lem_2 _ (k.prime_eq_of_computable_lem_2 _ (k.prime_eq_of_computable_lem_2 _ e.2.1)), b.2 (up e.1 fun _ h => (e.2.2 _ h).core_arithmetic_eq_lem_18852)⟩,
    k.prime_eq_of_computable_lem_2 _ (k.prime_eq_of_computable_lem_2 _ (k.prime_eq_of_computable_lem_2 _ w.2.1)), a.1⟩

theorem core_arithmetic_prop_lem_120 (k : CoreArithmeticStruct526) (s : CoreArithmeticNs908) (p : CoreArithmeticStruct252) (h₀ : CompleteVarieties.ExplicitInequalities) (h : ExplicitInequalities) :
    IdealStruct84 ∧ IdealStruct86 ∧ IdealStruct54 := by
  have atlas := s.atlas k.contDef_14 s.mvpolyPolyDef_1202 s.schemesCurvesDef_644 (s.val_fld_1754 s.schemesCurvesDef_644)
  have dual := s.dualBasis s.rank k.basis k.dual
  have poly := s.core_arithmetic_eq_lem_10078 s.card_le_lem_860
  have of := p.val_fld_982 s.card_le_lem_860 atlas
    (s.val_fld_2672 (s.val_fld_5890 s.val_fld_6300 s.val_fld_5260) atlas dual s.centre) dual s.rank k.evaluation poly
    (s.core_arithmetic_eq_lem_3552 s.card_le_lem_860 poly s.val_fld_2234) s.val_fld_2268 p.generators
    (p.core_arithmetic_eq_lem_3552 s.card_le_lem_860 poly s.val_fld_2234) _ h₀.2.2.2
  exact ⟨(of _).1 h.1.2, (of _).2 h.2.2, p.absDef_100 s.card_le_lem_860 s.mvpolyPolyDef_1202 ((of _).1 h.1.2)⟩

end Arithmetic2.CompleteVarieties.CoreArithmeticNs2554
