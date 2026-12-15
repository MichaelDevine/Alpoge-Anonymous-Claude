module
public import Proofs.CoreArithmetic.FieldCoreArithmetic2102
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleConvexMeasure4
public import Proofs.MatrixLinear.PlacedTensorLiouvilleDirectedCoreArithmeticEq
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart3
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleDetNeZeroPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleBlocksMatrixLinearIff

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

section General
open Polynomial

theorem abs_ne_zero_lem_254 {K : Type} [Field K] (s : OnePoint K) : IsConvexMeasureExistsPred2 s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [IsConvexMeasureExistsPred2]
  | coe a => simp [IsConvexMeasureExistsPred2]

theorem core_arithmetic_eq_lem_23356 {K : Type} [Field K] (α β : K) (n : ℕ) :
    matrixCoeffDef_6 (C α * X + C β) n (n + 1) = matrixDef_328 α β n := by
  ext i j
  simp only [matrixCoeffDef_6, matrixDef_328, add_mul, mul_assoc, ← pow_succ', coeff_add, coeff_C_mul, coeff_X_pow,
    mul_ite, mul_one, mul_zero]

theorem IsSaturated.prod_eq_lem_528 {K : Type} [Field K] {N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1988 N} (h : a.IsSaturated) :
    ∀ (m : ℕ) (l : Fin m → K × K), (∀ i, l i ≠ 0) → ∀ e : ℕ,
      (a (e + m)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (∏ i, (C (l i).1 * X + C (l i).2)) e (e + m)) = a e := by
  intro m
  induction m with
  | zero =>
    intro l _ e
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    show (a e).tensorLiouvilleDef_10 (matrixCoeffDef_6 (1 : K[X]) e e) = a e
    rw [MatrixLinearNs254.matrix_coeff_nat_deg_lt_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
  | succ m ih =>
    intro l hl e
    have IsPolyCoeffNatDegLePred6 : (∏ i : Fin m, (C (l i.succ).1 * X + C (l i.succ).2)).natDegree + e ≤ e + m := by
      have := (CoreArithmeticDirectedNs.prod_prop_lem_34 (fun i : Fin m => l i.succ) fun i => hl _).nat_deg_abs_le_lem_2
      omega
    rw [Fin.prod_univ_succ, ← MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 _ IsPolyCoeffNatDegLePred6, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
    show ((a (e + m + 1)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (C (l 0).1 * X + C (l 0).2) (e + m) (e + m + 1))).tensorLiouvilleDef_10 _ = a e
    rw [core_arithmetic_eq_lem_23356, h _ _ _ (hl 0)]
    exact ih _ (fun i => hl _) e

theorem IsSaturated.core_arithmetic_ne_zero_lem_722 {K : Type} [Field K] {N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1988 N} (h : a.IsSaturated) : a.IsMatrixProdNeZeroPred = a := by
  funext e
  refine le_antisymm ?_ (CoreArithmeticDirectedNs.core_arithmetic_le_lem_6840 a e)
  exact iSup_le fun m => iSup_le fun l => iSup_le fun hl => (IsSaturated.prod_eq_lem_528 h m l hl e).le


theorem core_arithmetic_prop_lem_2726 {K : Type} [Field K] {N : ConvexMeasureNs826.{0} K} {a : ConvexMeasureNs1988 N} (h : a.ConvexMeasureNs82) {ρ : ℝ}
    (hlg : ∀ e : ℕ, ConvexMeasureNs826.matrixLinearDef_900 (a e) ≤ e * ρ) {p : K × K} (hp : p ≠ 0) (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := N) ((a e).map (matrixDef_770 p e)) ≤ ρ := by
  set L := ConvexMeasureNs826.matrixLinearDef_900 (M := N) ((a e).map (matrixDef_770 p e))
  have step : ∀ j : ℕ, ConvexMeasureNs826.matrixLinearDef_900 (a (e + j)) + L ≤ ConvexMeasureNs826.matrixLinearDef_900 (a (e + j + 1)) := by
    intro j
    have h1 := CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_3868 (M := N) hp (a (e + j + 1))
    have h2 : a (e + j) ≤ (a (e + j + 1)).tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) (e + j)) :=
      CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (h _ _ _)
    have h3 : (a e).map (matrixDef_770 p e) ≤ (a (e + j + 1)).map (matrixDef_770 p (e + j + 1)) :=
      CoreArithmeticDirectedNs.coeff_eq_lem_284 h hp (by omega)
    have h4 := ConvexMeasureNs826.core_arithmetic_le_lem_1328 h2
    have h5 := ConvexMeasureNs826.core_arithmetic_le_lem_1328 h3
    linarith
  have ind : ∀ j : ℕ, j * L + ConvexMeasureNs826.matrixLinearDef_900 (a e) ≤ ConvexMeasureNs826.matrixLinearDef_900 (a (e + j)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := step j
      have h' : ConvexMeasureNs826.matrixLinearDef_900 (a (e + (j + 1))) = ConvexMeasureNs826.matrixLinearDef_900 (a (e + j + 1)) := rfl
      push_cast
      linarith
  have hj : ∀ j : ℕ, (j : ℝ) * L ≤ (e + j) * ρ := by
    intro j
    have := ind j
    have := hlg (e + j)
    have := ConvexMeasureNs826.matrix_le_lem_220 (a e)
    push_cast at *
    linarith
  by_contra hc
  rw [not_le] at hc
  obtain ⟨j, hj'⟩ := exists_nat_gt ((e * ρ) / (L - ρ))
  have hpos : 0 < L - ρ := by linarith
  have := hj j
  rw [div_lt_iff₀ hpos] at hj'
  nlinarith

end General


namespace CoreArithmeticNs2216
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} {B : TensorLiouvilleNs6 𝔽 O M P 𝔓} {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)}
  (Z : CoreArithmeticNs2216 B ι R)

theorem matrix_le_lem_152 {κ : Type} [Fintype κ] : Z.red (⊥ : M.Sub κ) = ⊥ := by
  refine (eq_of_le_of_not_lt bot_le fun hlt => ?_).symm
  have h := ConvexMeasureNs826.tendsto_mono_exists_lem_2 hlt
  rw [Z.convex_measure_eq_lem_6836, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at h
  exact lt_irrefl _ h

theorem core_arithmetic_le_of_matrix_lem_54 {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O) (S : M.Sub κ') :
    Z.red (S.tensorLiouvilleDef_10 (toF t)) ≤ (Z.red S).tensorLiouvilleDef_10 (t.map ι) :=
  CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ((Z.convex_measure_le_of_matrix_lem_34 t _).trans (Z.red.monotone (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 le_rfl)))

theorem core_arithmetic_eq_lem_4896 {J : Type} [Fintype J] (U : J → M.Sub Unit) :
    Z.red (sum_eq_of_has_deriv_lem U) = sum_eq_of_has_deriv_lem fun j => Z.red (U j) := by
  classical
  have hle : Z.red (sum_eq_of_has_deriv_lem U) ≤ sum_eq_of_has_deriv_lem fun j => Z.red (U j) := by
    refine le_iInf fun j => ?_
    let t : Matrix Unit J O := Matrix.of fun _ i => if i = j then 1 else 0
    have ht : toF t = (fun (_ : Unit) i => if i = j then (1 : 𝔽) else 0) := by
      ext _ i; simp only [t, toF, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    have ht' : t.map ι = (fun (_ : Unit) i => if i = j then (1 : PrimeZmodPrimeStruct P) else 0) := by
      ext _ i; simp only [t, Matrix.map_apply, Matrix.of_apply]; split_ifs <;> simp
    refine (Z.red.monotone (iInf_le _ j)).trans ?_
    have := Z.core_arithmetic_le_of_matrix_lem_54 t (U j)
    rw [ht, ht'] at this
    exact this
  refine MatrixLinearNs254.matrix_linear_eq_lem_3872 hle (le_of_eq ?_)
  rw [Z.convex_measure_eq_lem_6836, sum_eq_lem_2432, sum_eq_lem_2432]
  exact Finset.sum_congr rfl fun j _ => Z.convex_measure_eq_lem_6836 _

theorem core_arithmetic_le_lem_3686 {𝔟 : MatrixLinearNs1896 M} (h : 𝔟.ConvexMeasureNs128) :
    (Z.coreArithmeticDef_2102 𝔟).ConvexMeasureNs128 ∧ (Z.coreArithmeticDef_2102 𝔟).artinGaloisDef_56 = 𝔟.artinGaloisDef_56 ∧ (Z.coreArithmeticDef_2102 𝔟).matrix_linear_le_lem_12 ≤ 𝔟.matrix_linear_le_lem_12 ∧
      ∀ e, Z.coreArithmeticDef_2066 𝔟 e ≤ (Z.coreArithmeticDef_2102 𝔟).b e := by
  have h0 : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b 0) = 0 := CoreArithmeticDirectedNs.card_sum_eq_zero_lem_2 _
  have hle : ∀ e : ℕ, ConvexMeasureNs826.matrixLinearDef_900 (Z.coreArithmeticDef_2066 𝔟 e) ≤ e * 𝔟.artinGaloisDef_56 := by
    intro e
    have := 𝔟.convex_measure_eq_of_mono_lem_38 (Nat.zero_le e)
    simp only [coreArithmeticDef_2066, Z.convex_measure_eq_lem_6836]
    simp only [Nat.cast_zero, zero_mul, h0] at this
    linarith
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ s e, ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((Z.coreArithmeticDef_2066 𝔟 e).map (matrixDef_770 (IsConvexMeasureExistsPred2 s) e)) ≤ 𝔟.artinGaloisDef_56 :=
    fun s e => core_arithmetic_prop_lem_2726 (Z.core_arithmetic_le_lem_3256 𝔟) hle (abs_ne_zero_lem_254 s) e
  have hlg : ∀ e : ℕ, e * 𝔟.artinGaloisDef_56 - 𝔟.matrix_linear_le_lem_12 ≤ ConvexMeasureNs826.matrixLinearDef_900 (Z.coreArithmeticDef_2066 𝔟 e) := by
    intro e
    simp only [coreArithmeticDef_2066, Z.convex_measure_eq_lem_6836]
    have := le_ciSup h e
    unfold MatrixLinearNs1896.matrix_linear_le_lem_12
    linarith
  obtain ⟨h1, h2, h3, h4, -⟩ := MatrixLinearNs1896.coeff_tot_deg_le_of_mvpoly_poly_lem_32 (Z.core_arithmetic_le_lem_3256 𝔟) 𝔟.artinGaloisDef_56 𝔟.matrix_linear_le_lem_12 matrix_linear_eq_of_mvpoly_poly_lem_12 hlg
  exact ⟨h1, h2, h3, h4⟩

theorem core_arithmetic_le_lem_832 {𝔟 h_step_hyp_22880 : MatrixLinearNs1896 M} (h : 𝔟 ≤ h_step_hyp_22880) : Z.coreArithmeticDef_2102 𝔟 ≤ Z.coreArithmeticDef_2102 h_step_hyp_22880 := by
  rw [MatrixLinearNs1896.convex_measure_iff_lem]
  intro e
  show (Z.coreArithmeticDef_2066 𝔟).IsMatrixProdNeZeroPred e ≤ (Z.coreArithmeticDef_2066 h_step_hyp_22880).IsMatrixProdNeZeroPred e
  rw [CoreArithmeticDirectedNs.core_arithmetic_eq_lem_14254, CoreArithmeticDirectedNs.core_arithmetic_eq_lem_14254]
  refine iSup_mono fun x => ?_
  exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (Z.red.monotone (MatrixLinearNs1896.convex_measure_iff_lem.1 h _))

theorem core_arithmetic_eq_lem_2242 (S : M.Sub Unit) : Z.coreArithmeticDef_2102 (MatrixLinearNs1896.const S) = MatrixLinearNs1896.const (Z.red S) := by
  have sumDef_588 : Z.coreArithmeticDef_2066 (MatrixLinearNs1896.const S) = (MatrixLinearNs1896.const (Z.red S)).b := by
    funext e
    exact Z.core_arithmetic_eq_lem_4896 _
  apply MatrixLinearNs1896.ext
  show (Z.coreArithmeticDef_2066 (MatrixLinearNs1896.const S)).IsMatrixProdNeZeroPred = _
  rw [sumDef_588]
  exact IsSaturated.core_arithmetic_ne_zero_lem_722 (MatrixLinearNs1896.const (Z.red S)).sat

end CoreArithmeticNs2216

end AnalyticZeroFree.Field
