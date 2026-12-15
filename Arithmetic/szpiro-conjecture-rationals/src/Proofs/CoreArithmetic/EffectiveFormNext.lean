module
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe
public import Proofs.WittSubspace.CoreArithmeticNs3310MvpolyPolyLe
public import Proofs.WittSubspace.PolynomialRingsNs52CoversWittTeichmullerDeriv

@[expose] public section

namespace Arithmetic2.V.EffectiveForm
variable {G : ℕ → ℕ} {P : (ℕ → ℕ) → Prop}

theorem CoreArithmeticNs3494.at {i : ℕ} (h : CoreArithmeticNs3494 G^[99 ^ i] P) (hG : CoreArithmeticNs3170 G) (j : ℕ) (hij : i ≤ j := by norm_num) : P G^[99 ^ j] :=
  h _ (hG.discr_log_abs_le_lem_54 hij)

theorem CoreArithmeticNs3494.next {i : ℕ} (h : CoreArithmeticNs3494 G^[99 ^ i] P) (hG : CoreArithmeticNs3170 G) (hi : i ≤ 99 := by norm_num) :
    CoreArithmeticNs3494 (jump G)^[99 ^ 0] P := fun _ h' => h _ fun b => (hG.core_arithmetic_le_lem_926 hi b).trans (h' b)

theorem CoreArithmeticNs3170.core_arithmetic_eq_lem_22326 (hG : CoreArithmeticNs3170 G) (i : ℕ) (h : ∀ G', Lift G^[99 ^ i] G' → P G') : CoreArithmeticNs3494 G^[99 ^ (i + 1)] P :=
  fun _ h' => h _ (hG.core_arithmetic_le_lem_572 i h')

theorem CoreArithmeticNs3170.core_arithmetic_eq_lem_1572 (hG : CoreArithmeticNs3170 G) (h : ∀ G', CoreArithmeticNs78 1 G^[99 ^ 0] G' → P G') : CoreArithmeticNs3494 (EffectiveForm.jump G)^[99 ^ 0] P :=
  fun _ h' => h _ ⟨hG, h'⟩

open PolynomialRingsNs10 in
theorem deriv_eq_lem_582 : IsArtinGaloisEqPred2006 := by
  intro core_arithmetic_eq_lem_13166 nat_deg_ne_zero_of_coeff_lem count dependent relative root base cramer above quot span simple deriv norm relation h_step_hyp_47236 etale
    normal minpoly integral contDef_14 G G' hG
  have h₀ := hG.1
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have am := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => core_arithmetic_eq_lem_13166 _ _ h
  have co := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => count _ _ h
  have de := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => dependent _ _ h (am.at h₀ 1) (co.at h₀ 1)
  have matrix_linear_eventually_lem_124 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => relative _ _ h (de.at h₀ 2)
  have mvpoly_poly_tot_deg_exists_lem_18 := h₁.core_arithmetic_eq_lem_1572 fun _ h => nat_deg_ne_zero_of_coeff_lem _ _ h ((am.next h₀).at h₁ 0)
  have no := h₁.core_arithmetic_eq_lem_1572 fun _ h => normal _ _ h ((am.next h₀).at h₁ 0) ((matrix_linear_eventually_lem_124.next h₀).at h₁ 0)
  replace am := (am.next h₀).next h₁
  replace co := (co.next h₀).next h₁
  replace de := (de.next h₀).next h₁
  replace matrix_linear_eventually_lem_124 := (matrix_linear_eventually_lem_124.next h₀).next h₁
  have convexMeasureDef_652 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => root _ _ h
  have poly_prop_of_coeff_lem_4 := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => base _ _ h (convexMeasureDef_652.at h₂ 1)
  have cr := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => cramer _ _ h (am.at h₂ 0) (mvpoly_poly_tot_deg_exists_lem_18.at h₂ 0)
  have matrixLinearDef_184 := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => above _ _ h (am.at h₂ 1) (cr.at h₂ 1)
  have artin_galois_le_lem_2710 := h₂.core_arithmetic_eq_lem_22326 2 fun _ h => quot _ _ h (mvpoly_poly_tot_deg_exists_lem_18.at h₂ 2) (de.at h₂ 2) (poly_prop_of_coeff_lem_4.at h₂ 2) (matrixLinearDef_184.at h₂ 2)
  have sp := h₂.core_arithmetic_eq_lem_22326 3 fun _ h =>
    span _ _ h (am.at h₂ 3) (mvpoly_poly_tot_deg_exists_lem_18.at h₂ 3) (de.at h₂ 3) (cr.at h₂ 3) (matrixLinearDef_184.at h₂ 3) (artin_galois_le_lem_2710.at h₂ 3)
  have sum_eq_lem_636 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => simple _ _ h
  have val_iff_lem_160 := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => deriv _ _ h (am.at h₂ 1) (mvpoly_poly_tot_deg_exists_lem_18.at h₂ 1) (sum_eq_lem_636.at h₂ 1)
  have nm := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => norm _ _ h (mvpoly_poly_tot_deg_exists_lem_18.at h₂ 0)
  have re := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => relation _ _ h (co.at h₂ 0)
  have measurableDef_2 := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => etale _ _ h h_step_hyp_47236 (re.at h₂ 1)
  have it := h₂.core_arithmetic_eq_lem_22326 4 fun _ h => integral _ _ h minpoly (mvpoly_poly_tot_deg_exists_lem_18.at h₂ 4) (matrix_linear_eventually_lem_124.at h₂ 4) (sp.at h₂ 4) (no.at h₂ 4)
  have pr := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => contDef_14 _ _ h (mvpoly_poly_tot_deg_exists_lem_18.at h₂ 0) (matrix_linear_eventually_lem_124.at h₂ 0)
  exact ⟨(am.next h₂) _ hG.2, (mvpoly_poly_tot_deg_exists_lem_18.next h₂) _ hG.2, (de.next h₂) _ hG.2, (matrix_linear_eventually_lem_124.next h₂) _ hG.2, (artin_galois_le_lem_2710.next h₂) _ hG.2,
    (sp.next h₂) _ hG.2, (sum_eq_lem_636.next h₂) _ hG.2, (val_iff_lem_160.next h₂) _ hG.2, (nm.next h₂) _ hG.2, (measurableDef_2.next h₂) _ hG.2,
    (it.next h₂) _ hG.2, (pr.next h₂) _ hG.2⟩

open PolynomialRingsNs52 in
theorem core_arithmetic_prop_of_prime_lem_92 (core_arithmetic_eq_lem_14920 : WittSubspaceWeightNs10.WittSubspaceNs42.PolynomialRingsNs54) (lattice : WittSubspaceWeightNs10.Core.MatrixDetCardStruct)
    (finrank_lt_lem_48 : WittSubspaceNs60.WittSubspaceNs124) (denominator : WittSubspaceNs60.FinrankLogSumStruct) (generic : CombinatoricsGraphNs30.ArtinGaloisNs2880)
    (fixed : WittSubspaceNs48.ComplexAnalyticNs4) (nat_deg_eq_lem_72 : WittSubspaceNs48.WittSubspaceNs704) (clear : WittSubspaceNs48.IsWittPrimeCoeffExistsPred2) (h_step_hyp_27002 : CoreArithmeticNs174.WittMvpolyPolyStruct30)
    (prime_eq_lem_156 : ∀ (p : ℕ) [Fact p.Prime], WittSubspaceWeightNs10.WittSubspaceWeightsNs4.IsWittCardExistsPred p (PlacedTensorLiouville.MatrixLinearNs370.AlgClosureLoc6 p)) (choice : CoreArithmeticNs174.CoreArithmeticNs3694)
    (height : AbelianHeightsNs30) (wide : IsWittSubspaceEqPred1278) (core_arithmetic_eq_lem_18102 : IsWittSubspaceEqPred716) (algebra : IsWittSubspaceEqPred822)
    (mvpolyPolyDef_276 : PolynomialRingsNs778) (val_fld_1182 : IsWittSubspaceEqPred916) (core_arithmetic_prop_lem_2590 : IsWittSubspaceEqPred898)
    (witt_mvpoly_poly_le_lem_6 : WittSubspaceNs818) (computable_eq_lem_998 : WittSubspaceNs168) (merge : WittSubspaceNs678) (mvpolyPolyDef_368 : PolynomialRingsNs2276)
    (input : IsWittSubspaceEqPred610) (norm_sum_exists_of_diff_on_diff_lem : WittSubspaceHeightNs2) (IsAbsExistsPred204 : WittSubspaceNs502) (trace : IsWittSubspaceEqPred968)
    (weights : MatrixLinearNs156) (base : CombinatoricsGraphNs44) (core_arithmetic_eq_lem_21702 : IsWittSubspaceEqPred212) (lifts : IsMvpolyPolyIdealLtPred4)
    (cover : PolynomialRingsNs1570) (wittWittDef_4 : WittSubspaceNs1128) (taylor : WittSubspaceNs924)
    (combinatorics_graph_eq_lem_238 : WittSubspaceNs642) (family : PolynomialRingsNs1284) (mvpolyPolyDef_1390 : PolynomialRingsFrameNs)
    (classes : WittSubspaceNs434) (count : CombinatoricsGraphNs346) (forms : IsPrimeEqPred104) (formula : WittSubspaceNs438)
    (gate : IsWittSubspaceEqPred1428) : IsWittSubspaceEqPred24 := by
  intro G G' hG hc
  have h₀ := hG.1
  have h₁ := h₀.jump
  have h₂ := h₁.jump
  have wi := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => wide _ _ h hc
  have core_arithmetic_eq_lem_10620 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => core_arithmetic_eq_lem_18102 _ _ h
  have al := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => algebra core_arithmetic_eq_lem_14920 _ _ h (core_arithmetic_eq_lem_10620.at h₀ 1)
  have sp := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => mvpolyPolyDef_276 _ _ h
  have sh := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => (val_fld_1182 lattice _ _ h).2
  have st := h₁.core_arithmetic_eq_lem_1572 fun _ h => core_arithmetic_prop_lem_2590 finrank_lt_lem_48 _ _ h ((wi.next h₀).at h₁ 0) ((al.next h₀).at h₁ 0)
    ((sh.next h₀).at h₁ 0) ((sp.next h₀).at h₁ 0)
  replace sp := (sp.next h₀).next h₁
  have rj := h₁.core_arithmetic_eq_lem_1572 fun _ h => IsAbsExistsPred204 _ _ h
  have ws := h₁.core_arithmetic_eq_lem_1572 fun _ h => weights _ _ h
  have el := h₁.core_arithmetic_eq_lem_1572 fun _ h => combinatorics_graph_eq_lem_238 clear _ _ h
  have he := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => height _ _ h
  have re := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => (val_fld_1182 lattice _ _ h).1
  have matrix_linear_eq_lem_7212 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => witt_mvpoly_poly_le_lem_6 core_arithmetic_eq_lem_14920 _ _ h
  have matrix_eq_lem_2602 := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => computable_eq_lem_998 _ _ h (matrix_linear_eq_lem_7212.at h₂ 1) (sp.at h₂ 1) (st.at h₂ 1)
  have polynomial_rings_mem_lem_312 := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => merge finrank_lt_lem_48 denominator _ _ h (re.at h₂ 1)
  have IsMatrixSumEqPred2 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => mvpolyPolyDef_368 _ _ h
  have tensorLiouvilleDef_126 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => input core_arithmetic_eq_lem_14920 _ _ h (sp.at h₂ 0)
  have mvpoly_poly_tot_deg_exists_lem_18 := h₂.core_arithmetic_eq_lem_22326 2 fun _ h => norm_sum_exists_of_diff_on_diff_lem denominator _ _ h (matrix_eq_lem_2602.at h₂ 2) (polynomial_rings_mem_lem_312.at h₂ 2) (IsMatrixSumEqPred2.at h₂ 2) (tensorLiouvilleDef_126.at h₂ 2)
    (sp.at h₂ 2) (he.at h₂ 2)
  have tr := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => trace _ _ h (rj.at h₂ 0)
  have poly_prop_of_coeff_lem_4 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => base _ _ h
  have fd := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => core_arithmetic_eq_lem_21702 generic _ _ h (tr.at h₂ 1)
  have pf := h₂.core_arithmetic_eq_lem_22326 3 fun _ h => cover lifts _ _ h (ws.at h₂ 3) (poly_prop_of_coeff_lem_4.at h₂ 3) (fd.at h₂ 3) (mvpoly_poly_tot_deg_exists_lem_18.at h₂ 3)
  have polynomial_rings_prop_lem_664 := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => wittWittDef_4 fixed nat_deg_eq_lem_72 _ _ h
  have ta := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => taylor clear _ _ h (polynomial_rings_prop_lem_664.at h₂ 1)
  have fa := h₂.core_arithmetic_eq_lem_22326 2 fun _ h => family _ _ h (ta.at h₂ 2) (el.at h₂ 2)
  have un := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => mvpolyPolyDef_1390 _ _ h
  have cc := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => classes _ _ h
  have cn := h₂.core_arithmetic_eq_lem_22326 0 fun _ h => count _ _ h
  have polynomial_rings_eq_lem_4466 := h₂.core_arithmetic_eq_lem_22326 1 fun _ h => forms h_step_hyp_27002 prime_eq_lem_156 _ _ h (un.at h₂ 1)
  have cf := h₂.core_arithmetic_eq_lem_22326 4 fun _ h => formula _ _ h (fa.at h₂ 4) (cc.at h₂ 4) (cn.at h₂ 4) (pf.at h₂ 4)
  exact ((h₂.core_arithmetic_eq_lem_22326 5 fun _ h => gate choice _ _ h (polynomial_rings_eq_lem_4466.at h₂ 5) (cf.at h₂ 5)).next h₂) _ hG.2

open Field in
theorem core_arithmetic_prop_of_deriv_lem_6 (dual : AbelianHeightsStruct214) (core_arithmetic_eq_lem_14346 : MatrixLinearNs2526.PolynomialRingsStruct130) (ext : MatrixLinearNs2526.PolynomialRingsStruct226)
    (h_step_hyp_19878 : MatrixLinearNs2526.SubmoduleStruct4) (minor : MatrixLinearNs2526.PolynomialRingsStruct286) (matrixDef_68 : ArtinGaloisNs3096.MatrixDetStruct20)
    (free : ArtinGaloisNs3096.ArtinGaloisStruct378) (covers : ArtinGaloisNs3096.IsMvpolyPolyEqZeroPred8)
    (identities : ArtinGaloisNs3096.IsArtinGaloisEqPred1004) (compare : ArtinGaloisNs60.IsFinrankExistsPred114) (height : AbelianHeightsNs30)
    (tangent : CombinatoricsGraphQuotientsNs) (lift : ArtinGaloisMainNs4) (etale : PolynomialRingsNs2248) (polynomialRingsDef_506 : PolynomialRingsBoundsNs10)
    (basis : PolynomialRingsNs1944) (point : ArtinGaloisNs3112) (nat_deg_ne_zero_of_coeff_lem : PolynomialRingsNs2132) (deriv : PolynomialRingsNs1012)
    (generator : ArtinGaloisAlgebraNs) (exchange : ArtinGaloisNs2290) (tree : IsPolynomialRingsEqPred592)
    (model : ArtinGaloisNs532) (gate : IsWittSubspaceEqPred168) (choice : MatrixLinearNs410) (root : PolynomialRingsNs1752)
    (contraction : IsPolynomialRingsEqPred14) (relation : IsWittSubspaceEqPred932) (step : IsWittSubspaceEqPred450) : IsWittSubspaceEqPred1566 := by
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
  have ga := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => gate _ _ h (la.at h₀ 2) (mvpolyPolyDef_182.at h₀ 2) (coreArithmeticDef_2634.at h₀ 2)
  have convexMeasureDef_652 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => root _ _ h (la.at h₀ 0)
  have co := h₀.core_arithmetic_eq_lem_22326 1 fun _ h =>
    contraction (choice core_arithmetic_eq_lem_14346 ext) h_step_hyp_19878 minor ext _ _ h (la.at h₀ 1) (de.at h₀ 1) (convexMeasureDef_652.at h₀ 1)
  have sr := h₀.core_arithmetic_eq_lem_22326 3 fun _ h => relation compare _ _ h (la.at h₀ 3) (matrixLinearDef_284.at h₀ 3) (co.at h₀ 3) (ga.at h₀ 3)
  exact ((h₀.core_arithmetic_eq_lem_22326 4 fun _ h => step (basis dual ext) _ _ h (la.at h₀ 4) (ta.at h₀ 4) (artin_galois_mem_lem_526.at h₀ 4) (core_arithmetic_eq_lem_16174.at h₀ 4)
    (sr.at h₀ 4)).next h₀) _ hG.2

open CoreArithmeticNs3310 in
theorem core_arithmetic_prop_lem_548 (dual : AbelianHeightsStruct214) (ext : MatrixLinearNs2526.PolynomialRingsStruct226) (le : ArtinGaloisNs60.InfPlaceFinPlaceLogHeightStruct4)
    (euler : PolynomialRingsNs106.IsWittSubspaceEqZeroPred10) (sum : WittSubspaceNs1084.CombinatoricsGraphNs824) (count : WittSubspaceNs1084.IsFinrankAbsSumExistsPred2)
    (height : AbelianHeightsNs30) (tangent : CombinatoricsGraphQuotientsNs) (point : Field.ArtinGaloisNs3112)
    (nat_deg_ne_zero_of_coeff_lem : Field.PolynomialRingsNs2132) (frames : IsWittSubspaceEqPred562) (quot : IsWittSubspaceEqPred1148)
    (card_le_lem_860 : IsWittSubspaceEqPred174) (mvpolyPolySuppDef_58 : IsWittSubspaceEqPred1250) (normal : AbelianHeightsNs76) (polynomial_rings_prop_lem_2038 : AbelianHeightsNs134)
    (matrix_linear_dvd_of_ideal_prime_lem : AbelianHeightsNs478) (sum_eq_lem_2612 : IsWittSubspaceEqPred70) (integers : IsWittSubspaceEqPred1394) (zero : IsWittSubspaceEqPred1118)
    (forms : IsWittSubspaceEqPred1372) (ideal_exists_of_mvpoly_poly_lem_16 : AbelianHeightsNs486) (field : ArtinGaloisNs2356)
    (polynomial_rings_prop_of_finrank_lem : IsWittSubspaceEqPred1298) (val_fld_930 : AbelianHeightsNs66) (core_arithmetic_eq_of_log_lem_2 : IsWittSubspaceEqPred1370) : IsWittSubspaceEqPred592 := by
  intro G G' hG (la : CoreArithmeticNs3494 G^[99 ^ 0] _) (matrixDef_726 : CoreArithmeticNs3494 G^[99 ^ 0] _)
  have h₀ := hG.1
  have he := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => height _ _ h
  have ta := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => tangent _ _ h
  have core_arithmetic_eq_lem_16174 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => point _ _ h (la.at h₀ 0)
  have matrixLinearDef_284 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => nat_deg_ne_zero_of_coeff_lem _ _ h (la.at h₀ 1) (he.at h₀ 1)
  have fr := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => frames le _ _ h (he.at h₀ 1) (ta.at h₀ 1) (matrixDef_726.at h₀ 1)
  have matrixMatrixDef_250 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => quot _ _ h (he.at h₀ 2) (fr.at h₀ 2)
  have pl := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => card_le_lem_860 _ _ h
  have ho := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => mvpolyPolySuppDef_58 _ _ h
  have nb := h₀.core_arithmetic_eq_lem_22326 3 fun _ h => normal euler _ _ h (matrixMatrixDef_250.at h₀ 3) (pl.at h₀ 3) (ho.at h₀ 3)
  have ga := h₀.core_arithmetic_eq_lem_22326 4 fun _ h => matrix_linear_dvd_of_ideal_prime_lem polynomial_rings_prop_lem_2038 _ _ h (nb.at h₀ 4)
  have core_arithmetic_eq_lem_17194 := h₀.core_arithmetic_eq_lem_22326 3 fun _ h => sum_eq_lem_2612 _ _ h (matrixMatrixDef_250.at h₀ 3)
  have it := h₀.core_arithmetic_eq_lem_22326 4 fun _ h => integers _ _ h (core_arithmetic_eq_lem_17194.at h₀ 4)
  have nz := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => zero _ _ h (la.at h₀ 0)
  have sum_exists_lem_330 := h₀.core_arithmetic_eq_lem_22326 1 fun _ h => forms _ _ h (nz.at h₀ 1)
  have hy := h₀.core_arithmetic_eq_lem_22326 5 fun _ h => ideal_exists_of_mvpoly_poly_lem_16 _ _ h (sum_exists_lem_330.at h₀ 5) (ga.at h₀ 5)
  have artin_galois_prop_of_ideal_lem_22 := h₀.core_arithmetic_eq_lem_22326 2 fun _ h => field _ _ h (la.at h₀ 2) (matrixLinearDef_284.at h₀ 2) (fr.at h₀ 2)
  have complexAnalyticDef_134 := h₀.core_arithmetic_eq_lem_22326 0 fun _ h => polynomial_rings_prop_of_finrank_lem _ _ h (la.at h₀ 0)
  have matrix_det_le_of_prod_lem_2 := h₀.core_arithmetic_eq_lem_22326 3 fun _ h => val_fld_930 sum count _ _ h (la.at h₀ 3) (core_arithmetic_eq_lem_16174.at h₀ 3) (complexAnalyticDef_134.at h₀ 3) (artin_galois_prop_of_ideal_lem_22.at h₀ 3)
  exact ⟨(fr.next h₀) _ hG.2, (ga.next h₀) _ hG.2, (core_arithmetic_eq_lem_17194.next h₀) _ hG.2, (it.next h₀) _ hG.2, (hy.next h₀) _ hG.2,
    core_arithmetic_eq_of_log_lem_2 dual ext _ ((matrix_det_le_of_prod_lem_2.next h₀) _ hG.2)⟩

end Arithmetic2.V.EffectiveForm
