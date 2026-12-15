import Proofs.CoreArithmetic.CoreArithmeticNs3364CoreArithmeticStruct360
import Proofs.CoreArithmetic.CoreArithmeticNs2322CoreArithmeticLePart2
import Proofs.CoreArithmetic.ConvexMeasureNs1788CoreArithmeticEq
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasure624
import Proofs.CoreArithmetic.MatrixLinearNs1650CoreArithmeticPrimePart2

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.E.CoreArithmeticNs3364
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 Arithmetic2.E.CoreArithmeticNs42 Arithmetic2.E.PolynomialRingsNs34
open Arithmetic2.G (WittSubspaceNs122 MatrixLinearNs1586)

theorem core_arithmetic_prop_lem_1478 (h_step_hyp_58596 : IsCoreArithmeticEqPred2832) (ref : IsCoreArithmeticEqPred2534) (good : CombinatoricsGraphNs148) (polynomial_rings_ne_zero_of_matrix_abs_lem : CoreArithmeticNs3910) (top : CoreArithmeticNs2804)
    (wittSubspaceDef_534 : IsPrimeEqPred66) (small : IsPrimeEqPred110) (convex_measure_eq_lem_4730 : IsPrimeEqZeroPred4) (wittSubspaceDef_454 : IsLogPrimeEqZeroPred6) (core_arithmetic_exists_lem_1016 : IsLogPrimeExistsPred4) :
    IsExpAbsExistsPred8 := by
  intro A d n ι _ _ K dep τ hK sh abs_ne_zero_lem_284 M hc hM hM'
  obtain ⟨R⟩ := ref K dep τ hK sh
  obtain ⟨q, m, hq, ideal_dvd_lem_2, clean⟩ := good K dep τ hK sh R abs_ne_zero_lem_284 M hc hM hM'
  obtain ⟨IsMatrixLinearLePred76, mv, matrix_linear_lt_lem_128, off⟩ := core_arithmetic_exists_lem_1016 K dep τ hK.num sh R q m hq
  have r := h_step_hyp_58596 K dep τ hK.num sh
  have abelian_heights_eq_lem_3072 : ∀ β, (matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ) (β, true) + K.val_fld_6270 ≤ (matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ) (β, false) := fun β => by
    have e := r.prop_fld_2016 β _ (r.combinatorics_graph_mem_of_ideal_lem_6 (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)).2.1
    have matrix_eq_zero_lem_168 : 0 ≤ K.J := le_trans (by positivity) hK.num.combinatorics_graph_le_lem_480
    have h₁ : 0 ≤ K.J / (K.Q : ℝ) ^ 12 := by positivity
    have h₂ : 0 ≤ (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β) : ℝ) * K.L := by unfold CoreArithmeticNs104.L; positivity
    change K.val_fld_6270 + K.val_fld_6270 ≤ matrix_linear_le_lem_4 K dep (IsConvexMeasureEqZeroPred14 K dep β (core_arithmetic_le_lem_14 K τ (G.WittSubspaceNs122.core_arithmetic_mem_lem_6 β)))
    linarith [hK.num.IsSchemesCurvesNeZeroPred10.2.2.2.1]
  refine ⟨⟨q, R.IsConvexMeasureExistsPred2 q m, R.F, matrix_linear_le_lem_4 K dep ∘ ArtinGaloisStruct12 K dep τ, fun l => m * core_arithmetic_le_lem_14 K τ l, mv, hq.mem,
    ((A.pl q).abs_eq_zero_lem_218 _ 0).2.1, R.val_fld_3420, fun α => r.size _, abelian_heights_eq_lem_3072, IsMatrixLinearLePred76, matrix_linear_lt_lem_128, fun z hz => (off z hz).2,
    (polynomial_rings_ne_zero_of_matrix_abs_lem K dep τ hK.num sh R q m hq).2.2, top K dep τ hK.num sh R q m hq, wittSubspaceDef_534 K dep τ hK.num sh R q m hq,
    small K dep τ hK.num sh R q m hq⟩, ideal_dvd_lem_2, fun ω hω hτ => ⟨R.primePrimeDef_28 q m ω, ((A.pl q).abs_eq_zero_lem_218 _ 0).2.1,
    convex_measure_eq_lem_4730 K dep τ hK.num sh R q m hq ω hτ (clean ω hω), fun z hz supp =>
      wittSubspaceDef_454 K dep τ hK.num sh R q m hq ω z _ supp (off z hz).1⟩⟩

theorem core_arithmetic_prop_lem_1310 (core_arithmetic_prop_lem_3032 : CoreArithmeticStruct360) (st : WittSubspaceNs1034) {A : MatrixLinearNs110} {d : ConvexMeasureNs62 A} {T : WittSubspaceNs848} {S : ConvexMeasureNs412 d T.n} {b C m Q' : ℕ}
    {J t : ℝ} {s : MatrixLinearNs1650.CoreArithmeticNs3364} (pre : CoreArithmeticNs228 S b C J t (100 * m ^ 3)) (hyp : CoreArithmeticNs2322.MatrixLinearNs104 T s m)
    (tol : (100 * m ^ 3) ^ 12 ≤ Q') : CoreArithmeticNs2322.IsPrimeExistsPred106 T s m Q' J := by
  have val_fld_5556 : IsExpLePred20 := st.val_fld_5556 core_arithmetic_prop_lem_3032
  have val_fld_5218 : IsCoreArithmeticEqPred1612 := st.val_fld_5218 core_arithmetic_prop_lem_3032 val_fld_5556
  have val_fld_4362 : IsCoreArithmeticEqPred662 := st.val_fld_4362 core_arithmetic_prop_lem_3032 val_fld_5556 val_fld_5218
  have val_fld_4578 : IsCoreArithmeticEqPred610 := st.val_fld_4578 core_arithmetic_prop_lem_3032 val_fld_5556 val_fld_5218
  have val_fld_4350 : IsCoreArithmeticEqPred746 := st.val_fld_4350 core_arithmetic_prop_lem_3032 val_fld_5556 val_fld_5218
  have core_arithmetic_eq_lem_6156 : CoreArithmeticNs1654 := st.core_arithmetic_eq_lem_6156 core_arithmetic_prop_lem_3032
  have val_fld_5506 : WittSubspaceNs928 := st.val_fld_5506 core_arithmetic_prop_lem_3032 core_arithmetic_eq_lem_6156
  have val_fld_4764 : IsCardLePred58 := st.val_fld_4764 core_arithmetic_prop_lem_3032
  have val_fld_2834 : IsAbsEqZeroPred4 := st.val_fld_2834 core_arithmetic_prop_lem_3032 core_arithmetic_eq_lem_6156
  have val_fld_3010 : IsExpCardAbsExistsPred2 := st.val_fld_3010 core_arithmetic_prop_lem_3032
  have val_fld_4668 : IsCoreArithmeticIffPred62 := st.val_fld_4668 core_arithmetic_prop_lem_3032
  have val_fld_1808 : IsCoreArithmeticIffPred46 := st.val_fld_1808 core_arithmetic_prop_lem_3032 val_fld_4668
  have val_fld_2424 : IsPrimeLePred4 := st.val_fld_2424 core_arithmetic_prop_lem_3032
  have val_fld_5904 : CoreArithmeticNs2080 := st.val_fld_5904 core_arithmetic_prop_lem_3032 val_fld_5506 val_fld_4764 val_fld_2834
  have upperBound : IsLogPrimeEqZeroPred := st.upperBound core_arithmetic_prop_lem_3032
  have lin_indep_eq_lem_20 : IsLogPrimeEqZeroPred2 := st.lin_indep_eq_lem_20 core_arithmetic_prop_lem_3032
  have val_fld_5784 : IsCoreArithmeticEqPred2832 := st.val_fld_5784 core_arithmetic_prop_lem_3032
  have val_fld_3430 : CoreArithmeticNs600 := st.val_fld_3430 core_arithmetic_prop_lem_3032 val_fld_5784
  have val_fld_3550 : IsCoreArithmeticEqPred3006 := st.val_fld_3550 core_arithmetic_prop_lem_3032 val_fld_5784
  have val_fld_2290 : IsCoreArithmeticExistsPred104 := st.val_fld_2290 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550
  have val_fld_6220 : IsCoreArithmeticEqPred2534 := st.val_fld_6220 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_5506
  have matrix_linear_eq_lem_9562 : CombinatoricsGraphNs148 := st.matrix_linear_eq_lem_9562 core_arithmetic_prop_lem_3032 val_fld_5784 core_arithmetic_eq_lem_6156 val_fld_5904
  have val_fld_3934 : CoreArithmeticNs376 := st.val_fld_3934 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_2424
  have val_fld_4674 : CoreArithmeticNs3910 := st.val_fld_4674 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550 val_fld_5506 val_fld_4764 val_fld_2834 val_fld_2424 val_fld_3934
  have val_fld_1302 : ConvexMeasureNs1380 := st.val_fld_1302 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3430 val_fld_4764
  have val_fld_4844 : CoreArithmeticNs3960 := st.val_fld_4844 core_arithmetic_prop_lem_3032 val_fld_4674
  have val_fld_4268 : CoreArithmeticNs2804 := st.val_fld_4268 core_arithmetic_prop_lem_3032 core_arithmetic_eq_lem_6156 val_fld_4674 val_fld_1302 val_fld_4844
  have val_fld_6326 : IsPrimeEqPred66 := st.val_fld_6326 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550 val_fld_2290 val_fld_5506 val_fld_4764 val_fld_2834
  have val_fld_2708 : IsPrimeEqPred110 := st.val_fld_2708 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3430 val_fld_3010 val_fld_4674
  have val_fld_1636 : IsPrimeEqZeroPred4 := st.val_fld_1636 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550 val_fld_5506 val_fld_4764 val_fld_2834
  have val_fld_3966 : IsLogPrimeEqZeroPred6 := st.val_fld_3966 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_5506 val_fld_4764 val_fld_2834 val_fld_4668
  have val_fld_2994 : IsLogPrimeExistsPred4 := st.val_fld_2994 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3430 val_fld_3010
  have val_fld_3298 : IsCoreArithmeticEqPred1248 := st.val_fld_3298 core_arithmetic_prop_lem_3032
  have val_fld_4408 : WittSubspaceNs246 := st.val_fld_4408 core_arithmetic_prop_lem_3032
  have val_fld_1210 : IsCoreArithmeticEqPred2492 := st.val_fld_1210 core_arithmetic_prop_lem_3032 val_fld_4408
  have val_fld_2398 : IsCoreArithmeticLePred252 := st.val_fld_2398 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550 core_arithmetic_eq_lem_6156 val_fld_5506 val_fld_4764 val_fld_2834
  have val_fld_1332 : IsCoreArithmeticExistsPred324 := st.val_fld_1332 core_arithmetic_prop_lem_3032 core_arithmetic_eq_lem_6156 val_fld_5506
  have val_fld_408 : IsCoreArithmeticEqPred652 := st.val_fld_408 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550 val_fld_5506 val_fld_4764 val_fld_2834 core_arithmetic_eq_lem_6156 val_fld_1332
  have val_fld_4656 : IsAbsLePred196 := st.val_fld_4656 core_arithmetic_prop_lem_3032 val_fld_3550 core_arithmetic_eq_lem_6156 val_fld_4408
  have val_fld_1890 : IsCoreArithmeticLePred462 := st.val_fld_1890 core_arithmetic_prop_lem_3032
  have val_fld_5810 : CoreArithmeticNs3946 := st.val_fld_5810 core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_4764 val_fld_1890
  have val_fld_5406 : IsCoreArithmeticLePred316 := st.val_fld_5406 core_arithmetic_prop_lem_3032 val_fld_5506 val_fld_1808 val_fld_4656 val_fld_1890
  have val_fld_6156 : CoreArithmeticNs2574 := st.val_fld_6156 core_arithmetic_prop_lem_3032 val_fld_1210 val_fld_5810 val_fld_5406
  have val_fld_402 : IsCoreArithmeticEqZeroPred16 := st.val_fld_402 core_arithmetic_prop_lem_3032 core_arithmetic_eq_lem_6156 val_fld_5506 val_fld_6156 upperBound
  have corner : IsCoreArithmeticExistsPred8 := st.corner core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_5506 val_fld_4764 val_fld_2834
  have val_fld_2090 : CoreArithmeticNs964 := st.val_fld_2090 core_arithmetic_prop_lem_3032 core_arithmetic_eq_lem_6156 val_fld_3298 val_fld_6156
  have val_fld_5162 : IsCoreArithmeticEqPred2654 := st.val_fld_5162 core_arithmetic_prop_lem_3032 val_fld_5810 val_fld_5406
  have congruence : CoreArithmeticNs122 := st.congruence core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_3550 core_arithmetic_eq_lem_6156 val_fld_5506 val_fld_1808 val_fld_2398 val_fld_4656 val_fld_5810 val_fld_5406
  have liouville : Liouville := st.liouville core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_5506 val_fld_1808 val_fld_4764 val_fld_2834 lin_indep_eq_lem_20 val_fld_6156 val_fld_402 corner
  have reduction : MatrixLinearNs112 := st.reduction core_arithmetic_prop_lem_3032 val_fld_5784 val_fld_4764 val_fld_5810 val_fld_5406
  have val_fld_6580 : CoreArithmeticNs2742 := st.val_fld_6580 core_arithmetic_prop_lem_3032
  have val_fld_4702 : CoreArithmeticNs648 := st.val_fld_4702 core_arithmetic_prop_lem_3032
  have val_fld_3388 : CoreArithmeticLawsNs6 := st.val_fld_3388 core_arithmetic_prop_lem_3032 val_fld_6580 val_fld_4702
  have h_step_hyp_37960 : IsExpAbsExistsPred8 := core_arithmetic_prop_lem_1478 val_fld_5784 val_fld_6220 matrix_linear_eq_lem_9562 val_fld_4674 val_fld_4268 val_fld_6326
    val_fld_2708 val_fld_1636 val_fld_3966 val_fld_2994
  have val_fld_1788 : WittSubspaceNs478 := st.val_fld_1788 core_arithmetic_prop_lem_3032 val_fld_6580 val_fld_4702 val_fld_4408 h_step_hyp_37960 val_fld_408 val_fld_2090 val_fld_5162 congruence liouville reduction val_fld_3388
  exact val_fld_1788 T (coreArithmeticDef_2936 S b J t (100 * m ^ 3)) s m Q' ⟨val_fld_5218 _ _ _ _ _ _ pre, val_fld_4362 _ _ _ _ _ _ pre,
    val_fld_4578 _ _ _ _ _ _ pre, val_fld_4350 _ _ _ _ _ _ pre⟩ hyp rfl tol

theorem core_arithmetic_le_lem_5446 {T : WittSubspaceNs848} {s : MatrixLinearNs1650.CoreArithmeticNs3364} {m : ℕ} (hyp : CoreArithmeticNs2322.MatrixLinearNs104 T s m) :
    T.n ≤ m ∧ 0 < T.n ∧ 100 ≤ 100 * m ^ 3 ∧ T.n ≤ 100 * m ^ 3 := by
  have nm : T.n ≤ m := hyp.wf.card.2.1.trans hyp.k
  have m1 : 1 ≤ m := hyp.wf.card.2.2.trans_le hyp.k
  have n0 : 0 < T.n := let ⟨l⟩ := hyp.wf.ne; (hyp.wf.dep l).1.trans_le (hyp.wf.dep l).2
  have abelian_heights_eq_lem_2914 : m ≤ m ^ 3 := Nat.le_self_pow (by norm_num) m
  exact ⟨nm, n0, by omega, by omega⟩

theorem core_arithmetic_eq_lem_15816 (model : IsConvexMeasureExistsPred10) (core_arithmetic_prop_lem_3032 : CoreArithmeticStruct360) (st : WittSubspaceNs1034) : CoreArithmeticNs2322.IsCoreArithmeticLePred238 auxiliaryConstant := by
  obtain ⟨mvpolyPolyDef_182⟩ := model
  obtain ⟨A⟩ := convex_measure_eq_lem_6288 mvpolyPolyDef_182
  obtain ⟨d⟩ := convex_measure_eq_lem_2980 A
  intro T s m wf tau hk hA he hN hmN J matrix_eq_zero_lem_168
  have hyp : CoreArithmeticNs2322.MatrixLinearNs104 T s m := ⟨wf, tau, hk, hA, he, hN, hmN⟩
  obtain ⟨nm, n0, hQ, h_eq_hyp_8096⟩ := core_arithmetic_le_lem_5446 hyp
  obtain ⟨t₁, t₂, t₃⟩ := st.core_arithmetic_lt_lem_836 core_arithmetic_prop_lem_3032 T.n m J nm matrix_eq_zero_lem_168
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, artin_galois_eq_lem_2630, core_arithmetic_eq_of_matrix_lem_476, -⟩ := core_arithmetic_prop_lem_3032.coprimeDef_2
  obtain ⟨W, rfl, -⟩ := artin_galois_eq_lem_2630 d 2000 2000 (ConvexMeasureNs1788.core_arithmetic_eq_lem_5412 d) (by norm_num) T.n J t₁
  obtain ⟨s₁, s₂⟩ := st.val_fld_1744 core_arithmetic_prop_lem_3032 T.n W.b W.C _ W.c₀ W.J W.t W.val_fld_6034 hQ h_eq_hyp_8096 t₂
  obtain ⟨S, num, sizes, c₀, -⟩ := core_arithmetic_eq_of_matrix_lem_476 W _ s₁ s₂
  exact core_arithmetic_prop_lem_1310 core_arithmetic_prop_lem_3032 st ⟨num, c₀ ▸ W.val_fld_6034, hQ, n0, h_eq_hyp_8096, t₂, sizes⟩ hyp t₃

end Arithmetic2.E.CoreArithmeticNs3364
