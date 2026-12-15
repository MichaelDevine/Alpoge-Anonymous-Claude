import Proofs.WittSubspace.ConeConvexMeasureNs16
import Proofs.CoreArithmetic.PolynomialRingsNs966PolynomialRingsNs54

namespace Arithmetic2.MilnorWood.Cone
open Arithmetic2.V Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768 PolynomialRingsNs966

def IsCoreArithmeticEqPred598 : Prop := ArtinGaloisNs2168 → MatrixLinearNs2526.PolynomialRingsStruct130 → MatrixLinearNs2526.PolynomialRingsStruct226 → CompleteVarieties.CoreArithmeticNs2554.IsMvpolyPolyEqPred96 →
  ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → NcardAbsStruct10 G → HeightTransfer.IsAbsMemPred12 G → PolynomialRingsNs858.IsCardExistsPred66 G → IsPolynomialRingsExistsPred320 G'
def IsCoreArithmeticEqPred192 : Prop := ArtinGaloisNs2168 → WittSubspaceNs188 → ∀ G G', Lift G G' → PolynomialRingsNs10.CoreArithmeticNs134 G → SchemesCurvesNs258 G →
  CompleteVarieties.CoreArithmeticNs2554.IsValExistsPred82 G → DivisorialModels.IsSumExistsPred82 G → IsArtinGaloisExistsPred240 G'
def IsCoreArithmeticEqPred568 : Prop := ∀ G, CompleteVarieties.IsAbelianHeightsEqPred954 G → IsLogHeightDiscrFinrankExistsPred34 G

structure WittSubspaceNs1034 : Prop where
  present : ArtinGaloisNs2168
  maps : IsPolynomialRingsEqPred428
  divisors : IsPolynomialRingsEqPred1164
  power : IsPolynomialRingsEqPred1522
  polynomial_rings_prop_of_finrank_lem : IsPolynomialRingsEqPred336
  clear : PolynomialRingsNs836
  subfield : IsPolynomialRingsEqPred1632
  space : IsPolynomialRingsEqPred1342
  val_fld_6432 : IsPolynomialRingsEqPred504
  round : IsPolynomialRingsEqPred436
  val_fld_2260 : IsPolynomialRingsEqPred470
  step : AbelianHeightsNs58
  steps : IsPolynomialRingsEqPred1562
  small : IsPolynomialRingsEqPred1622
  convex_measure_eq_lem_4730 : IsArtinGaloisEqPred826
  matrix_linear_dvd_of_ideal_prime_lem : ArtinGaloisNs2006
  artin_galois_eq_lem_5300 : ArtinGaloisNs3092
  frames : IsArtinGaloisEqPred396
  polynomialRingsDef_674 : IsArtinGaloisEqPred1472
  val_fld_5524 : IsValMemPred
  laurent : PolyCoeffNatDegStruct
  scale : PolynomialRingsStruct76
  cone : IsArtinGaloisEqPred378
  slice : IsArtinGaloisEqPred918
  restrict : CoreArithmeticNs102
  core_arithmetic_eq_lem_23980 : IsArtinGaloisEqPred196
  sum_le_lem_506 : IsArtinGaloisEqPred1814
  values : IsCoreArithmeticEqPred1970
  combinatoricsGraphDef_72 : IsArtinGaloisEqPred1312
  val_fld_4402 : IsArtinGaloisEqPred714
  integral : IsArtinGaloisEqPred1794
  val_fld_1604 : IsArtinGaloisEqPred326
  val_fld_3278 : IsArtinGaloisEqPred624
  score : IsArtinGaloisEqPred1184
  core_arithmetic_eq_of_log_lem_2 : IsArtinGaloisEqPred2236
  val_fld_5502 : IsWittSubspaceEqPred286
  val_fld_3496 : IsWittSubspaceEqPred550
  primeSpectrumIdealPrimeSpectrumDef_6 : IsWittSubspaceExistsPred246
  free : IsWittSubspaceEqPred144
  field : IsWittSubspaceEqPred1354
  solutions : IsWittSubspaceEqPred510
  forms : IsWittSubspaceEqPred828
  model : ArtinGaloisNs198
  root : IsWittSubspaceEqPred1284
  val_fld_3332 : IsWittSubspaceEqPred418
  choice : IsWittSubspaceEqPred394
  val_fld_3150 : IsWittSubspaceEqPred844
  height : IsWittSubspaceEqPred1136
  val_fld_4574 : IsCoreArithmeticEqPred598
  val_fld_272 : IsCoreArithmeticEqPred192
  infPlaceFinPlaceDef_4 : IsCoreArithmeticEqPred568

structure CoreArithmeticStruct76 (G : ℕ → ℕ) : Prop where
  card_le_lem_860 : WittSubspaceNs188
  sums : MatrixLinearNs110.FinPlaceInjStruct4
  sumDef_50 : MatrixLinearNs110.FinPlaceGaloisIdealStruct2
  val_fld_744 : Curves.FinPlaceFinrankLogStruct6
  pair : CoreArithmeticNs3494 G^[99 ^ 0] CompleteVarieties.CoreArithmeticNs2554.IsValExistsPred82
  regular : CoreArithmeticNs3494 G^[99 ^ 0] DivisorialModels.IsSumExistsPred82
  infPlaceFinPlaceDef_4 : CoreArithmeticNs3494 G^[99 ^ 0] CompleteVarieties.IsAbelianHeightsEqPred954

variable {G : ℕ → ℕ}

theorem core_arithmetic_prop_lem_238 (t : PolynomialRingsNs54 G) (e : PolynomialRingsNs966.WittSubspaceNs1034) (p : WittSubspaceNs1034) :
    CoreArithmeticNs3494 (jump (jump (jump (jump G))))^[99 ^ 1] IsPolynomialRingsExistsPred74 := by
  have h₀ := t.good
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have h₃ := h₂.jump
  have h₄ := h₃.jump
  have matrix_eq_lem_2602 := p.maps t.dual t.ext
  have matrixDetMatrixDef_20 := p.divisors p.present (e.val_fld_3480 t.val_fld_1906 t.val_fld_1438 t.val_fld_5574)
    (e.val_fld_4202 t.val_fld_1438 t.dual t.ext)
  have ul := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => e.val_fld_1480 t.conductor _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0) (t.generator.at h₀ 0)
  have mvpolyPolyIdealDef_138 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => e.IsSubmoduleCoeffWittLtPred t.pole _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0) (t.generator.at h₀ 0)
  have matrix_linear_eq_lem_2250 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => e.cut _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0)
  have cl := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => p.clear _ _ h
  have core_arithmetic_eq_lem_13698 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => p.polynomial_rings_prop_of_finrank_lem p.present _ _ h (ul.at h₀ 1) (mvpolyPolyIdealDef_138.at h₀ 1)
    (e.val_fld_1584 t.pole _ (t.matrix_linear_eq_lem_6808.at h₀ 1)) (matrix_linear_eq_lem_2250.at h₀ 1)
  have sp := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => p.space t.pole matrix_eq_lem_2602 matrixDetMatrixDef_20 _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 2) (core_arithmetic_eq_lem_13698.at h₀ 2) (cl.at h₀ 2)
  have convexMeasureDef_652 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => p.round t.val_fld_5574 (e.val_fld_4014 t.val_fld_3950) _ _ h (t.witt_subspace_eq_of_mvpoly_poly_lem_350.at h₀ 0)
    (t.core_arithmetic_prop_lem_1400.at h₀ 0) (t.schemes_curves_eq_lem_248.at h₀ 0)
  have l₁ := t.witt_subspace_eq_of_mvpoly_poly_lem_350.next h₀
  have fr := h₁.core_arithmetic_eq_lem_22326 0 fun _ h => p.val_fld_4574 p.present t.dual t.ext t.val_fld_6606 _ _ h (l₁.at h₁ 0)
    ((t.combinatorics_graph_eq_lem_5172.next h₀).at h₁ 0) (t.core_arithmetic_prop_lem_1492.at h₁ 0) (t.model.at h₁ 0)
  have artin_galois_le_lem_820 := h₁.core_arithmetic_eq_lem_22326 1 fun _ h => p.val_fld_6432 _ _ h (l₁.at h₁ 1) ((t.combinatorics_graph_eq_lem_5172.next h₀).at h₁ 1)
    ((core_arithmetic_eq_lem_13698.next h₀).at h₁ 1) (fr.at h₁ 1)
  have matrixLinearDef_666 := h₁.core_arithmetic_eq_lem_1572 fun _ h => p.val_fld_2260 _ _ h ((convexMeasureDef_652.next h₀).at h₁ 0)
  have l₂ := l₁.next h₁
  have st := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => p.step matrix_eq_lem_2602 _ _ h (l₂.at h₂ 0) (((core_arithmetic_eq_lem_13698.next h₀).next h₁).at h₂ 0)
    ((artin_galois_le_lem_820.next h₁).at h₂ 0) (matrixLinearDef_666.at h₂ 0)
  have al := h₃.core_arithmetic_eq_lem_1572 fun _ h => p.steps _ _ h ((st.next h₂).at h₃ 0)
  exact h₄.core_arithmetic_eq_lem_22326 0 fun _ h => p.small matrix_eq_lem_2602 (p.power matrixDetMatrixDef_20) _ _ h (((l₂.next h₂).next h₃).at h₄ 0)
    (((((cl.next h₀).next h₁).next h₂).next h₃).at h₄ 0) (((((sp.next h₀).next h₁).next h₂).next h₃).at h₄ 0)
    (al.at h₄ 0)

theorem core_arithmetic_prop_lem_88 (t : PolynomialRingsNs54 G) (p : WittSubspaceNs1034) {H : ℕ → ℕ} (h₀ : CoreArithmeticNs3170 H) (le : ∀ b, G b ≤ H b)
    (q : CoreArithmeticStruct76 H) (small : CoreArithmeticNs3494 H^[99 ^ 1] IsPolynomialRingsExistsPred74) : CoreArithmeticNs3494 (jump (jump H)) IsArtinGaloisEqPred2244 := by
  have up : ∀ {P}, CoreArithmeticNs3494 G^[99 ^ 0] P → CoreArithmeticNs3494 H^[99 ^ 0] P := fun f _ h => f _ fun b => (le b).trans (h b)
  have la := up t.witt_subspace_eq_of_mvpoly_poly_lem_350
  have ce := up t.combinatorics_graph_eq_lem_5172
  have ge := up t.generator
  have matrix_eq_lem_2602 := p.maps t.dual t.ext
  have sr := p.core_arithmetic_eq_lem_23980 p.restrict
  have sl := p.slice matrix_eq_lem_2602 (p.convex_measure_eq_lem_4730 t.dual t.ext) p.matrix_linear_dvd_of_ideal_prime_lem (p.polynomialRingsDef_674 matrix_eq_lem_2602 (p.frames t.val_fld_1438 t.dual p.artin_galois_eq_lem_5300))
    p.val_fld_5524 p.laurent p.scale (p.cone t.dual t.ext p.scale)
  have va := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => p.values _ _ h (la.at h₀ 0)
  have cl := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => p.clear _ _ h
  have mvpoly_poly_ideal_mem_lem_34 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => p.subfield matrix_eq_lem_2602 _ _ h (la.at h₀ 0) (ge.at h₀ 0)
  have matrix_linear_le_lem_1054 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => p.solutions _ _ h (la.at h₀ 0)
  have convexMeasureDef_652 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => p.root _ _ h (la.at h₀ 0)
  have core_arithmetic_eq_lem_16174 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => p.combinatoricsGraphDef_72 q.card_le_lem_860 _ _ h (cl.at h₀ 1) (va.at h₀ 1)
  have im := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => p.val_fld_4402 t.val_fld_5574 _ _ h (la.at h₀ 1) (va.at h₀ 1)
  have polynomial_rings_eq_lem_3548 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => p.integral sr _ _ h (la.at h₀ 1) (ge.at h₀ 1) (va.at h₀ 1)
  have fa := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => p.val_fld_272 p.present q.card_le_lem_860 _ _ h (la.at h₀ 1) (va.at h₀ 1) (q.pair.at h₀ 1)
    (q.regular.at h₀ 1)
  have artin_galois_mem_lem_526 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => p.field t.dual t.ext p.primeSpectrumIdealPrimeSpectrumDef_6 _ _ h (la.at h₀ 1) (ce.at h₀ 1) (va.at h₀ 1)
  have polynomial_rings_eq_lem_4466 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => p.forms _ _ h (la.at h₀ 1) (ce.at h₀ 1) (va.at h₀ 1) (matrix_linear_le_lem_1054.at h₀ 1)
  have polynomial_rings_eq_lem_2330 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => p.val_fld_3332 matrix_eq_lem_2602 p.scale sl _ _ h (la.at h₀ 1) (mvpoly_poly_ideal_mem_lem_34.at h₀ 1) (convexMeasureDef_652.at h₀ 1)
    (small.at h₀ 1)
  have ch := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => p.choice matrix_eq_lem_2602 _ _ h (la.at h₀ 1) (va.at h₀ 1) (convexMeasureDef_652.at h₀ 1)
  have mvpolyPolyDef_182 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => p.model p.scale _ _ h (la.at h₀ 2) (va.at h₀ 2) (artin_galois_mem_lem_526.at h₀ 2) (polynomial_rings_eq_lem_4466.at h₀ 2)
  have sf := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => p.val_fld_1604 matrix_eq_lem_2602 p.restrict _ _ h (la.at h₀ 2) (va.at h₀ 2) (fa.at h₀ 2)
  have sc := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => p.score q.card_le_lem_860 p.present _ _ h (va.at h₀ 2) (core_arithmetic_eq_lem_16174.at h₀ 2)
    (p.infPlaceFinPlaceDef_4 _ (q.infPlaceFinPlaceDef_4.at h₀ 2))
  have gp := h₀.core_arithmetic_eq_lem_22326 3 fun _ h => p.val_fld_3278 q.card_le_lem_860 _ _ h (la.at h₀ 3) (va.at h₀ 3) (im.at h₀ 3) (polynomial_rings_eq_lem_3548.at h₀ 3)
    (sf.at h₀ 3)
  have polynomial_rings_exists_lem_180 := h₀.core_arithmetic_eq_lem_22326 4 fun _ h => p.core_arithmetic_eq_of_log_lem_2 q.card_le_lem_860 matrix_eq_lem_2602 (p.sum_le_lem_506 q.sums q.sumDef_50 q.val_fld_744 p.restrict) _ _ h
    (core_arithmetic_eq_lem_16174.at h₀ 4) (fa.at h₀ 4) (gp.at h₀ 4) (sc.at h₀ 4)
  have log_height_discr_finrank_exists_lem := h₀.core_arithmetic_eq_lem_22326 5 fun _ h => p.val_fld_3150 q.card_le_lem_860 q.sums _ _ h (la.at h₀ 5) (ce.at h₀ 5) (va.at h₀ 5)
    (polynomial_rings_eq_lem_2330.at h₀ 5) (ch.at h₀ 5) (polynomial_rings_exists_lem_180.at h₀ 5)
  intro G' h
  refine p.height q.sums (p.val_fld_5502 q.sums p.scale p.restrict sr) (p.val_fld_3496 q.card_le_lem_860 q.sums p.scale p.restrict)
    _ _ h₀.jump (fun g N F _ _ y hN => ?_) (mvpolyPolyDef_182 _ (h₀.core_arithmetic_le_lem_926 (by norm_num))) (log_height_discr_finrank_exists_lem _ (h₀.core_arithmetic_le_lem_926 (by norm_num)))
  obtain ⟨s, n, T, a, b, c, d⟩ := p.free _ h₀.jump g N F y hN
  exact ⟨s, n, T, a, b, c.trans (h g), d⟩

end Arithmetic2.MilnorWood.Cone
