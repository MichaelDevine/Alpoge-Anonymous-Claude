import Proofs.CoreArithmetic.EffectiveFormNext
import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceExists

namespace Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
open Arithmetic2.V
open Arithmetic2.V.EffectiveForm (CoreArithmeticNs3170 jump Lift CoreArithmeticNs78 CoreArithmeticNs3494 IsCardExistsPred100 AbelianHeightsNs30 CombinatoricsGraphQuotientsNs)

def IsWittSubspaceEqPred24 : Prop := ∀ G G', CoreArithmeticNs78 3 G G' → IsWittSubspaceEqPred1580 G → IsMvpolyPolyIdealExistsPred148 G'
def IsWittSubspaceEqPred1566 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → CoreArithmeticNs3494 G EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 → CoreArithmeticNs3494 G IsMvpolyPolyIdealExistsPred148 → IsMvpolyPolyCardLePred14 G'
def IsWittSubspaceEqPred1380 : Prop := ∀ G G', CoreArithmeticNs78 2 G G' → IsCardExistsPred100 G → IsMvpolyPolyCardLePred14 G → IsMvpolyPolyCardLePred4 G'
def IsWittSubspaceEqPred592 : Prop := ∀ G G', CoreArithmeticNs78 1 G G' → CoreArithmeticNs3494 G EffectiveForm.PolynomialRingsNs10.CoreArithmeticNs134 → CoreArithmeticNs3494 G IsMvpolyPolyCardLePred4 → PolynomialRingsNs2120 G'

structure ArtinGaloisNs2138 : Prop where
  IsLogPrimeEqPred : WittSubspaceStruct50
  remainder : InfPlaceStruct2
  denominator : WittSubspaceNs136
  cancel : WittSubspaceStruct234
  sumDef_50 : WittSubspaceStruct220
  idealDef_40 : InfPlaceFinPlaceFinrankStruct12
  schemes_curves_prop_of_inj_lem_12 : InfPlaceCardSumStruct
  place : FinPlaceCardSumStruct
  choice : CoreArithmeticNs3694

open EffectiveForm.PolynomialRingsNs52 in
theorem core_arithmetic_prop_of_prime_lem_92 (f : ArtinGaloisNs2138) (core_arithmetic_eq_lem_14920 : WittSubspaceWeightNs10.WittSubspaceNs42.PolynomialRingsNs54) (generic : CombinatoricsGraphNs30.ArtinGaloisNs2880) (fixed : WittSubspaceNs48.ComplexAnalyticNs4)
    (nat_deg_eq_lem_72 : WittSubspaceNs48.WittSubspaceNs704) (clear : WittSubspaceNs48.IsWittPrimeCoeffExistsPred2) (h_step_hyp_27002 : CoreArithmeticNs174.WittMvpolyPolyStruct30)
    (prime_eq_lem_156 : ∀ (p : ℕ) [Fact p.Prime], WittSubspaceWeightNs10.WittSubspaceWeightsNs4.IsWittCardExistsPred p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) (height : AbelianHeightsNs30)
    (mvpolyPolyDef_276 : PolynomialRingsNs778) (witt_mvpoly_poly_le_lem_6 : WittSubspaceNs818) (mvpolyPolyDef_368 : PolynomialRingsNs2276)
    (input : IsWittSubspaceEqPred610) (IsAbsExistsPred204 : WittSubspaceNs502) (trace : IsWittSubspaceEqPred968) (weights : MatrixLinearNs156)
    (base : CombinatoricsGraphNs44) (core_arithmetic_eq_lem_21702 : IsWittSubspaceEqPred212) (wittWittDef_4 : WittSubspaceNs1128) (taylor : WittSubspaceNs924)
    (combinatorics_graph_eq_lem_238 : WittSubspaceNs642) (family : PolynomialRingsNs1284) (mvpolyPolyDef_1390 : PolynomialRingsFrameNs)
    (classes : WittSubspaceNs434) (count : CombinatoricsGraphNs346) (forms : IsPrimeEqPred104) (wide : IsWittSubspaceEqPred410)
    (short : MatrixLinearNs1376) (algebra : ExplicitInequalities.IsWittSubspaceEqPred822) (core_arithmetic_prop_lem_2590 : ExplicitInequalities.IsWittSubspaceEqPred898)
    (computable_eq_lem_998 : PolynomialRingsNs270) (merge : ExplicitInequalities.WittSubspaceNs678) (norm_sum_exists_of_diff_on_diff_lem : ExplicitInequalities.WittSubspaceHeightNs2)
    (lifts : ExplicitInequalities.IsMvpolyPolyIdealLtPred4) (cover : ExplicitInequalities.PolynomialRingsNs1570) (formula : ExplicitInequalities.WittSubspaceNs438)
    (gate : IsWittSubspaceEqPred1120) : IsWittSubspaceEqPred24 := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have wi := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => wide f.IsLogPrimeEqPred _ _ h hc
  have al := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => algebra core_arithmetic_eq_lem_14920 _ _ h
  have sp := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => mvpolyPolyDef_276 _ _ h
  have sh := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => short f.sumDef_50 f.remainder _ _ h
  have st := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => core_arithmetic_prop_lem_2590 f.IsLogPrimeEqPred f.cancel _ _ h (wi.at h₀ 1) (al.at h₀ 1) (sh.at h₀ 1) (sp.at h₀ 1)
  replace st := (st.next h₀).next h₁
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.core_arithmetic_eq_lem_1572 fun _ h => IsAbsExistsPred204 _ _ h
  have ws := h₁.core_arithmetic_eq_lem_1572 fun _ h => weights _ _ h
  have el := h₁.core_arithmetic_eq_lem_1572 fun _ h => combinatorics_graph_eq_lem_238 clear _ _ h
  have he := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => height _ _ h
  have matrix_linear_eq_lem_7212 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => witt_mvpoly_poly_le_lem_6 core_arithmetic_eq_lem_14920 _ _ h
  have matrix_eq_lem_2602 := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => computable_eq_lem_998 f.IsLogPrimeEqPred _ _ h (matrix_linear_eq_lem_7212.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have polynomial_rings_mem_lem_312 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => merge f.idealDef_40 f.schemes_curves_prop_of_inj_lem_12 f.place _ _ h
  have IsMatrixSumEqPred2 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => mvpolyPolyDef_368 _ _ h
  have tensorLiouvilleDef_126 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => input core_arithmetic_eq_lem_14920 _ _ h (sp.at h₂ 0)
  have mvpoly_poly_tot_deg_exists_lem_18 := h₂.core_arithmetic_eq_lem_22326 2 fun _ h =>
    norm_sum_exists_of_diff_on_diff_lem f.IsLogPrimeEqPred f.denominator _ _ h (matrix_eq_lem_2602.at h₂ 2) (polynomial_rings_mem_lem_312.at h₂ 2) (IsMatrixSumEqPred2.at h₂ 2) (tensorLiouvilleDef_126.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have poly_prop_of_coeff_lem_4 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => base _ _ h
  have fd := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => core_arithmetic_eq_lem_21702 generic _ _ h (tr.at h₂ 1)
  have pf := h₂.core_arithmetic_eq_lem_22326 3 fun _ h => cover f.IsLogPrimeEqPred lifts _ _ h (ws.at h₂ 3) (poly_prop_of_coeff_lem_4.at h₂ 3) (fd.at h₂ 3) (mvpoly_poly_tot_deg_exists_lem_18.at h₂ 3)
  have polynomial_rings_prop_lem_664 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => wittWittDef_4 fixed nat_deg_eq_lem_72 _ _ h
  have ta := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => taylor clear _ _ h (polynomial_rings_prop_lem_664.at h₂ 1)
  have fa := h₂.core_arithmetic_eq_lem_22326 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => mvpolyPolyDef_1390 _ _ h
  have cc := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => classes _ _ h
  have cn := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => count _ _ h
  have polynomial_rings_eq_lem_4466 := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => forms h_step_hyp_27002 prime_eq_lem_156 _ _ h (un.at h₂ 1)
  have cf := h₂.core_arithmetic_eq_lem_22326 4 fun _ h => formula f.IsLogPrimeEqPred _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.core_arithmetic_eq_lem_22326 5 fun _ h => gate f.IsLogPrimeEqPred f.choice _ _ h (polynomial_rings_eq_lem_4466.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open EffectiveForm.Field in
theorem core_arithmetic_prop_of_deriv_lem_6 (witt_subspace_eq_of_mvpoly_poly_lem_350 : FinrankLogStruct6) (IsLogPrimeEqPred : WittSubspaceStruct50) (dual : AbelianHeightsStruct214) (core_arithmetic_eq_lem_14346 : MatrixLinearNs2526.PolynomialRingsStruct130)
    (ext : MatrixLinearNs2526.PolynomialRingsStruct226) (h_step_hyp_19878 : MatrixLinearNs2526.SubmoduleStruct4) (minor : MatrixLinearNs2526.PolynomialRingsStruct286)
    (matrixDef_68 : ArtinGaloisNs3096.MatrixDetStruct20) (free : ArtinGaloisNs3096.ArtinGaloisStruct378) (covers : ArtinGaloisNs3096.IsMvpolyPolyEqZeroPred8)
    (identities : ArtinGaloisNs3096.IsArtinGaloisEqPred1004) (compare : ArtinGaloisNs60.IsFinrankExistsPred114) (height : AbelianHeightsNs30)
    (tangent : CombinatoricsGraphQuotientsNs) (lift : ArtinGaloisMainNs4) (etale : PolynomialRingsNs2248) (polynomialRingsDef_506 : PolynomialRingsBoundsNs10)
    (basis : PolynomialRingsNs1944) (point : ArtinGaloisNs3112) (nat_deg_ne_zero_of_coeff_lem : PolynomialRingsNs2132) (deriv : PolynomialRingsNs1012)
    (generator : ArtinGaloisAlgebraNs) (exchange : ArtinGaloisNs2290) (tree : IsPolynomialRingsEqPred592)
    (model : ArtinGaloisNs532) (choice : MatrixLinearNs410) (root : PolynomialRingsNs1752) (contraction : IsPolynomialRingsEqPred14)
    (gate : ExplicitInequalities.IsWittSubspaceEqPred168) (relation : ExplicitInequalities.IsWittSubspaceEqPred932) (step : ExplicitInequalities.IsWittSubspaceEqPred450) : IsWittSubspaceEqPred1566 := by
  intro G G' hG (la : CoreArithmeticNs3494 G^[99 ^ 0] _) (coreArithmeticDef_2634 : CoreArithmeticNs3494 G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => height _ _ h
  have ta := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => tangent _ _ h
  have artin_galois_mem_lem_526 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => polynomialRingsDef_506 dual lift etale _ _ h (la.at h₀ 0)
  have core_arithmetic_eq_lem_16174 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => point _ _ h (la.at h₀ 0)
  have matrixLinearDef_284 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => nat_deg_ne_zero_of_coeff_lem _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have de := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => deriv _ _ h (la.at h₀ 0)
  have ge := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => generator _ _ h (la.at h₀ 0)
  have ex := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => exchange _ _ h (la.at h₀ 0)
  have mvpolyPolyDef_182 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h =>
    model free covers identities (tree matrixDef_68) _ _ h (la.at h₀ 1) (de.at h₀ 1) (ge.at h₀ 1) (ex.at h₀ 1)
  have ga := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => gate IsLogPrimeEqPred _ _ h (la.at h₀ 2) (mvpolyPolyDef_182.at h₀ 2) (coreArithmeticDef_2634.at h₀ 2)
  have convexMeasureDef_652 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.core_arithmetic_eq_lem_22326 1 fun _ h =>
    contraction (choice core_arithmetic_eq_lem_14346 ext) h_step_hyp_19878 minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (convexMeasureDef_652.at h₀ 1)
  have sr := h₀.core_arithmetic_eq_lem_22326 3 fun _ h => relation witt_subspace_eq_of_mvpoly_poly_lem_350 compare _ _ h (la.at h₀ 3) (matrixLinearDef_284.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.core_arithmetic_eq_lem_22326 4 fun _ h => step witt_subspace_eq_of_mvpoly_poly_lem_350 (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (artin_galois_mem_lem_526.at h₀ 4) (core_arithmetic_eq_lem_16174.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

theorem polynomial_rings_eq_lem_5774 (witt_subspace_eq_of_mvpoly_poly_lem_350 : FinrankLogStruct6) (polynomial_rings_prop_of_finrank_lem : EffectiveForm.IsPolynomialRingsLePred138) (level : IsCoreArithmeticEqPred1928) (final : IsWittSubspaceEqPred384) :
    IsWittSubspaceEqPred1380 := fun G _ h next step =>
  final witt_subspace_eq_of_mvpoly_poly_lem_350 _ _ ((polynomial_rings_prop_of_finrank_lem G h.1).2.2.2.2.2.2.2.2.2.2 1 _ h).2 (level witt_subspace_eq_of_mvpoly_poly_lem_350 G _ ⟨h.1, fun _ => le_rfl⟩ next step)

theorem core_arithmetic_prop_lem_548 (witt_subspace_eq_of_mvpoly_poly_lem_350 : FinrankLogStruct6) (dual : AbelianHeightsStruct214) (ext : MatrixLinearNs2526.PolynomialRingsStruct226) (le : ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4)
    (euler : PolynomialRingsNs106.IsWittSubspaceEqZeroPred10) (sum : WittSubspaceNs1084.CombinatoricsGraphNs824) (count : WittSubspaceNs1084.IsFinrankAbsSumExistsPred2)
    (height : AbelianHeightsNs30) (tangent : CombinatoricsGraphQuotientsNs) (point : EffectiveForm.Field.ArtinGaloisNs3112)
    (nat_deg_ne_zero_of_coeff_lem : EffectiveForm.Field.PolynomialRingsNs2132) (card_le_lem_860 : EffectiveForm.CoreArithmeticNs3310.IsWittSubspaceEqPred174)
    (mvpolyPolySuppDef_58 : EffectiveForm.CoreArithmeticNs3310.IsWittSubspaceEqPred1250) (zero : EffectiveForm.CoreArithmeticNs3310.IsWittSubspaceEqPred1118) (forms : EffectiveForm.CoreArithmeticNs3310.IsWittSubspaceEqPred1372)
    (polynomial_rings_prop_of_finrank_lem : EffectiveForm.CoreArithmeticNs3310.IsWittSubspaceEqPred1298) (frames : IsWittSubspaceEqPred562) (quot : IsWittSubspaceEqPred1148) (normal : AbelianHeightsNs76)
    (matrix_linear_dvd_of_ideal_prime_lem : AbelianHeightsNs478) (sum_eq_lem_2612 : IsWittSubspaceEqPred70) (ideal_exists_of_mvpoly_poly_lem_16 : AbelianHeightsNs486) (field : ArtinGaloisNs2356)
    (val_fld_930 : AbelianHeightsNs66) (core_arithmetic_eq_of_log_lem_2 : IsWittSubspaceEqPred1370) : IsWittSubspaceEqPred592 := by
  intro G G' hG (la : CoreArithmeticNs3494 G^[99 ^ 0] _) (matrixDef_726 : CoreArithmeticNs3494 G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => height _ _ h
  have ta := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => tangent _ _ h
  have core_arithmetic_eq_lem_16174 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => point _ _ h (la.at h₀ 0)
  have matrixLinearDef_284 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => nat_deg_ne_zero_of_coeff_lem _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => frames witt_subspace_eq_of_mvpoly_poly_lem_350 le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (matrixDef_726.at h₀ 1)
  have matrixMatrixDef_250 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => quot witt_subspace_eq_of_mvpoly_poly_lem_350 _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => card_le_lem_860 _ _ h
  have ho := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => mvpolyPolySuppDef_58 _ _ h
  have nb := h₀.core_arithmetic_eq_lem_22326 3 fun _ h => normal witt_subspace_eq_of_mvpoly_poly_lem_350 euler _ _ h (matrixMatrixDef_250.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.core_arithmetic_eq_lem_22326 4 fun _ h => matrix_linear_dvd_of_ideal_prime_lem witt_subspace_eq_of_mvpoly_poly_lem_350 _ _ h (nb.at h₀ 4)
  have core_arithmetic_eq_lem_17194 := h₀.core_arithmetic_eq_lem_22326 3 fun _ h => sum_eq_lem_2612 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _ h (matrixMatrixDef_250.at h₀ 3)
  have nz := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have sum_exists_lem_330 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => forms _ _ h (nz.at h₀ 1)
  have hy := h₀.core_arithmetic_eq_lem_22326 5 fun _ h => ideal_exists_of_mvpoly_poly_lem_16 witt_subspace_eq_of_mvpoly_poly_lem_350 _ _ h (sum_exists_lem_330.at h₀ 5) (ga.at h₀ 5)
  have artin_galois_prop_of_ideal_lem_22 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => field witt_subspace_eq_of_mvpoly_poly_lem_350 _ _ h (la.at h₀ 2) (matrixLinearDef_284.at h₀ 2) (fr.at h₀ 2)
  have complexAnalyticDef_134 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => polynomial_rings_prop_of_finrank_lem _ _ h (la.at h₀ 0)
  have matrix_det_le_of_prod_lem_2 := h₀.core_arithmetic_eq_lem_22326 3 fun _ h =>
    val_fld_930 witt_subspace_eq_of_mvpoly_poly_lem_350 sum count _ _ h (la.at h₀ 3) (core_arithmetic_eq_lem_16174.at h₀ 3) (complexAnalyticDef_134.at h₀ 3) (artin_galois_prop_of_ideal_lem_22.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (core_arithmetic_eq_lem_17194.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    core_arithmetic_eq_of_log_lem_2 dual ext _ ((matrix_det_le_of_prod_lem_2.next h₀) _ hG.2)⟩

theorem witt_subspace_prop_lem_322 (witt_subspace_eq_of_mvpoly_poly_lem_350 : FinrankLogStruct6) (polynomial_rings_prop_of_finrank_lem : EffectiveForm.IsPolynomialRingsLePred138) (base : CoreArithmeticNs2410) (next : EffectiveForm.IsWittSubspaceEqPred1272)
    (size : EffectiveForm.IsWittSubspaceEqPred966) (gate : IsWittSubspaceEqPred24) (step : IsWittSubspaceEqPred1566) (core_arithmetic_eq_lem_18102 : IsWittSubspaceEqPred1380) (core_arithmetic_eq_lem_2052 : IsWittSubspaceEqPred592) {B : ℕ → ℕ}
    (abelian_heights_prop_lem_146 : IsWittSubspaceEqPred1580 B) : PolynomialRingsNs2120 (vojtaBound B) := by
  obtain ⟨h₀, hc⟩ := base witt_subspace_eq_of_mvpoly_poly_lem_350 B abelian_heights_prop_lem_146
  unfold vojtaBound
  generalize baseBound B = G at h₀ hc
  have up : ∀ i j, CoreArithmeticNs78 i G (jump^[i + j] G) := (polynomial_rings_prop_of_finrank_lem _ h₀).2.2.2.2.2.2.2.2.2.1
  have good : ∀ i, CoreArithmeticNs3170 (jump^[i] G) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact (polynomial_rings_prop_of_finrank_lem _ ih).2.2.1
  have mid : ∀ i j, CoreArithmeticNs78 j (jump^[i] G) (jump^[j + i] G) := fun i j =>
    ⟨good i, fun b => by rw [Function.iterate_add_apply]⟩
  have hs : IsMvpolyPolyCardLePred14 (jump^[4] G) :=
    step _ _ (mid 3 1) (fun _ h => size _ _ ⟨h₀, h⟩) fun _ h => gate _ _ ⟨h₀, h⟩ hc
  have hn : IsCardExistsPred100 (jump^[4] G) := next _ _ ((polynomial_rings_prop_of_finrank_lem _ h₀).2.2.2.2.2.2.2.2.2.2 0 _ (up 1 3)).1
  exact core_arithmetic_eq_lem_2052 _ _ (mid 6 1) (fun _ h => size _ _ ⟨h₀, fun b => ((up 3 3).2 b).trans (h b)⟩)
    fun _ h => core_arithmetic_eq_lem_18102 _ _ ⟨good 4, fun b => ((mid 4 2).2 b).trans (h b)⟩ hn hs

end Arithmetic2.AllDegreesForm.WittSubspaceNs612.ExplicitInequalities
