module
public import Proofs.CoreArithmetic.FieldCoreArithmetic198
public import Proofs.CoreArithmetic.FieldCoreArithmetic1148
public import Proofs.CoreArithmetic.FieldConvexMeasureLe
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart14
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart5
public import Proofs.WittSubspace.FieldMatrix96
public import Proofs.WittSubspace.TensorLiouvilleNs6WittSubspaceEq
public import Proofs.MatrixLinear.TensorLiouvilleNs6CoreArithmeticEq
public import Proofs.CoreArithmetic.TensorLiouvilleNs6MatrixEq1188
public import Proofs.CoreArithmetic.FieldCoreArithmeticEqPart12
public import Proofs.WittSubspace.WittSubspaceNs806MatrixSumLePart2

@[expose] public section

noncomputable section
namespace AnalyticZeroFree.Field
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

theorem matrix_linear_eq_of_matrix_prime_lem_4 {O : Type} [CommRing O] {P : Nat.Primes} {ι : O →+* PrimeZmodPrimeStruct P} (u : O) {q e : ℕ} {IsDegAbsExistsPred : Matrix (Fin q) (Fin e) O}
    (h_iff_hyp_102 : ∀ i j, ((P : ℕ) : O) ∣ IsDegAbsExistsPred i j -
      (toCoreArithmeticNs16 (trunc ℤ q e) * matrixDef_736 !![(1 : O), u; 0, 1] e : Matrix (Fin q) (Fin e) O) i j) :
    IsDegAbsExistsPred.map ι = matrixMatrixDef_86 (matrixDef_26 ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) q e := by
  have diff_det_eq_of_matrix_lem_6 : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).det = 1 := by
    simp [Matrix.det_fin_two]
  rw [← matrix_eq_lem_118 ι u, core_arithmetic_eq_of_matrix_det_lem_18 ι diff_det_eq_of_matrix_lem_6 q e]
  have hadj : (!![(1 : O), -u; 0, 1] : Matrix (Fin 2) (Fin 2) O).adjugate = !![(1 : O), u; 0, 1] := by
    rw [Matrix.adjugate_fin_two]; ext i j; fin_cases i <;> fin_cases j <;> simp
  have matrix_linear_mem_lem_1702 : (toCoreArithmeticNs16 (trunc ℤ q e) : Matrix (Fin q) (Fin e) O) = trunc O q e := by
    ext i j; simp [trunc]
  rw [hadj, ← matrix_linear_mem_lem_1702]
  have hP : ι ((P : ℕ) : O) = 0 := by
    rw [map_natCast]; exact CharP.cast_eq_zero (PrimeZmodPrimeStruct P) (P : ℕ)
  ext i j
  simp only [Matrix.map_apply]
  obtain ⟨c, hc⟩ := h_iff_hyp_102 i j
  have := congrArg ι hc
  rw [map_sub, map_mul, hP, zero_mul] at this
  exact sub_eq_zero.1 this

namespace TensorLiouvilleNs6
variable {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽] {M : ConvexMeasureNs826.{0} 𝔽}
  {P : Nat.Primes} {𝔓 : Ideal O} (B : TensorLiouvilleNs6 𝔽 O M P 𝔓)

theorem matrix_linear_eq_of_matrix_sum_lem_2 (T : Closed2) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
    (PolynomialRingsNs1928 : Matrix (Fin q) (Fin e) ℤ) :
    T.rel S ((U.pow (Fin q)).tensorLiouvilleDef_10 PolynomialRingsNs1928) ≤
      ∑ i : Fin q, T.rel S (U.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ (fun _ : Unit => i) * PolynomialRingsNs1928)) := by
  classical
  rw [CoreArithmeticNs170.Sub.submodule_le_lem_2]
  have key : ∀ s : Finset (Fin q), T.rel S ((s.inf fun i => U.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ fun _ : Unit => i)).tensorLiouvilleDef_10 PolynomialRingsNs1928) ≤
      ∑ i ∈ s, T.rel S (U.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ (fun _ : Unit => i) * PolynomialRingsNs1928)) := by
    intro s
    refine Finset.induction_on s ?_ ?_
    · simp only [Finset.inf_empty, CoreArithmeticNs170.Sub.matrix_mem_lem, Finset.sum_empty]
      exact le_of_eq (T.convex_measure_eq_zero_lem_766 le_top)
    · intro a s ha ih
      rw [Finset.inf_insert, CoreArithmeticNs170.Sub.matrix_eq_lem_32, Finset.sum_insert ha, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
      set MatrixLinearNs2294 := U.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ (fun _ : Unit => a) * PolynomialRingsNs1928) with h_step_hyp_5936
      set IsMvpolyPolyLePred38 := (s.inf fun i => U.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ fun _ : Unit => i)).tensorLiouvilleDef_10 PolynomialRingsNs1928 with h_le_hyp_1480
      refine (CoreArithmeticNs3730.convex_measure_le_lem_2974 T.toCoreArithmeticNs3730 S (S ⊓ MatrixLinearNs2294) (MatrixLinearNs2294 ⊓ IsMvpolyPolyLePred38)).trans ?_
      rw [T.prop_fld_2318]
      refine add_le_add le_rfl (le_trans ?_ ih)
      rw [inf_comm MatrixLinearNs2294 IsMvpolyPolyLePred38]
      exact CoreArithmeticNs3730.convex_measure_le_lem_3536 T.toCoreArithmeticNs3730 S IsMvpolyPolyLePred38 MatrixLinearNs2294
  exact key Finset.univ

theorem matrix_linear_le_of_matrix_lem_58 (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : T.Sub ι}
    (ho : S ≤ T.o.pow ι) : S.map g ≤ T.o.pow κ := by
  refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 g ho).trans ?_
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro y hy
  rw [CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6] at hy
  obtain ⟨x, hx, rfl⟩ := hy
  rw [CoreArithmeticNs170.Sub.submodule_iff_lem_6] at hx ⊢
  intro k
  have hsum : (∑ i, fun _ : Unit => g k i • x i) ∈ T.o.1 :=
    Submodule.sum_mem _ fun i _ => by
      have h1 := Submodule.smul_mem _ (g k i) (hx i)
      convert h1 using 1
      all_goals (try (funext u; exact (int_smul_eq_zsmul T.mod _ _).symm))
  convert hsum using 1
  funext u
  simp only [Finset.sum_apply, matrix_sum_iff_lem_12]
  exact Finset.sum_congr rfl fun c _ => by
    exact int_smul_eq_zsmul T.mod _ _

theorem padic_val_le_of_sum_lem {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)} (Z : CoreArithmeticNs2216 B ι R) (𝔟 : MatrixLinearNs1896 M)
    (u : O) {q : ℕ} (hq : 1 ≤ q) (E e : ℕ)
    (h_step_hyp_60436 : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, B.IsConvexMeasureLePred90 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      q * E * 𝔟.artinGaloisDef_56 - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((Z.coreArithmeticDef_2066 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) q e)) := by
  classical
  obtain ⟨IsDegAbsExistsPred, V, L, h_step_hyp_61088, h_step_hyp_53104, h_iff_hyp_102, -⟩ := padic_val_matrix_exists_of_prime_lem (P : ℕ) P.2 u hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := B.IsPolynomialRingsExistsPred102 (𝔟.b e) with h_step_hyp_43226
  have hSP : B.T.ConvexMeasureNs26 S := (B.prop_fld_224 (𝔟.b e)).1
  set X := B.polynomial_rings_le_of_nat_deg_lem IsDegAbsExistsPred S with h_step_hyp_53260
  have h_step_hyp_12022 : ∀ (κ : Type) [Fintype κ], B.T.o.pow κ ∈ B.T.C κ := fun κ _ => B.T.prop_fld_1106 κ (B.T.matrix_mem_lem_52 κ)
  set U : B.T.Sub Unit := B.T.tensorPower (E : ℝ) (B.T.o.pow Unit) with hU
  have h_step_hyp_6808 : ∀ i : Fin q, B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S =
      X.map (IsCoreArithmeticExistsPred526 ℤ (fun _ : Unit => i) * V) := by
    intro i
    rw [← B.matrix_eq_lem_1188, B.core_arithmetic_eq_of_matrix_prime_lem_16]
    congr 1
    ext k j
    have hij := congrFun (congrFun h_step_hyp_61088 i) j
    simp only [matrixDef_96] at hij
    simp only [matrixDef_770, one_pow, mul_one]
    rw [hij]
    simp [Matrix.mul_apply, IsCoreArithmeticExistsPred526]
    rfl
  have matrix_linear_exists_lem_288 : ∀ i : Fin q, B.IsConvexMeasureLePred90 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      (B.T.rel (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤ E * 𝔟.artinGaloisDef_56 ∧
      B.T.rel (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ := by
    intro i
    set s : O := u + ((P : ℕ) : O) * ((i : ℕ) : O) with hs
    set I := B.IsPolynomialRingsExistsPred102 (𝔟.convex_measure_eq_lem_120 (algebraMap O 𝔽 s, 1)) with h_step_hyp_26416
    have hIP : B.T.ConvexMeasureNs26 I := (B.prop_fld_224 _).1
    have h_eq_hyp_9756 : B.T.artinGaloisDef_56 I = 𝔟.artinGaloisDef_56 := by
      rw [h_step_hyp_26416, (B.prop_fld_224 _).2, 𝔟.convex_measure_ne_zero_lem_90 (p := (algebraMap O 𝔽 s, 1)) (by simp)]
    have hρ : 0 ≤ 𝔟.artinGaloisDef_56 := h_eq_hyp_9756 ▸ ENNReal.toReal_nonneg
    have hY : B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (s, 1) e) S ≤ I := by
      refine (B.convex_measure_eq_of_matrix_lem_88 (matrixDef_770 (s, 1) e) (𝔟.b e)).trans (B.IsPolynomialRingsExistsPred102.monotone ?_)
      have artin_galois_le_lem_3434 : (toF (𝔽 := 𝔽) (matrixDef_770 (s, 1) e) : Matrix Unit (Fin e) 𝔽) = matrixDef_770 (algebraMap O 𝔽 s, 1) e := by
        rw [toF, matrix_linear_eq_lem_11462, map_one]
      rw [artin_galois_le_lem_3434]
      exact le_iSup (fun e => (𝔟.b e).map (matrixDef_770 (algebraMap O 𝔽 s, 1) e)) e
    have hsum := PlacedTensorLiouville.WittSubspaceNs806.witt_subspace_eq_lem_1408 (T := B.T) hIP hY (Nat.cast_nonneg (α := ℝ) E)
    rw [h_eq_hyp_9756] at hsum
    have coeff_ne_zero_of_val_lem : B.T.rel I (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (s, 1) e) S ⊔ B.T.tensorPower (E : ℝ) I) +
        B.T.rel (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (s, 1) e) S) U ≠ ⊤ := by
      rw [hsum]; exact ENNReal.ofReal_ne_top
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 coeff_ne_zero_of_val_lem
    refine ⟨?_, h2⟩
    have h_eq_hyp_2204 := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) hρ)] at h_eq_hyp_2204
    have hle : B.IsConvexMeasureLePred90 𝔟 s E ≤ (B.T.rel I (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (s, 1) e) S ⊔ B.T.tensorPower (E : ℝ) I)).toReal := by
      unfold IsConvexMeasureLePred90
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact ENNReal.toReal_nonneg⟩ e
    linarith
  have artin_galois_le_lem_3434 : ∀ i : Fin q, B.T.rel (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U =
      B.T.rel X (U.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ (fun _ : Unit => i) * V)) := by
    intro i
    rw [h_step_hyp_6808 i, CoreArithmeticNs3730.matrix_linear_eq_of_matrix_lem_10 B.T.toCoreArithmeticNs3730]
  set MatrixLinearNs1248 := B.T.tensorPower (E : ℝ) (B.T.o.pow (Fin q)) with h_step_hyp_21066
  set C' := B.T.tensorPower ((E : ℝ) - w) (B.T.o.pow (Fin q)) with h_step_hyp_33144
  have h_step_hyp_6948 : U.pow (Fin q) = MatrixLinearNs1248 := by
    rw [hU, h_step_hyp_21066, Closed2.matrix_mem_lem_262, Closed2.convex_measure_eq_lem_7308 (T := B.T) _ (by simpa [Closed2.matrix_mem_lem_262] using h_step_hyp_12022 Unit)]
  have hBC : MatrixLinearNs1248 ∈ B.T.C (Fin q) := B.T.submodule_lt_lem_10 _ _ (h_step_hyp_12022 _)
  have hXC : X ∈ B.T.C (Fin q) := B.prop_fld_2064 IsDegAbsExistsPred S hSP.1
  have IsConvexMeasureExistsPred82 : X ⊓ MatrixLinearNs1248.tensorLiouvilleDef_10 V ≤ C' := by
    set PolynomialRingsNs988 := X ⊓ MatrixLinearNs1248.tensorLiouvilleDef_10 V with h_step_hyp_32496
    have hZC : PolynomialRingsNs988 ∈ B.T.C (Fin q) := B.T.convex_measure_prop_of_matrix_lem_4 V X hXC MatrixLinearNs1248 hBC
    have h_step_hyp_16490 : PolynomialRingsNs988.map V ≤ MatrixLinearNs1248 := CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 inf_le_right
    have hc0 : ((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')
    have h_step_hyp_22396 : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      have log_height_abs_le_lem : (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) =
          (((P : ℕ) ^ (q - 1) * (q - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      rw [log_height_abs_le_lem, padicValInt.of_nat]
    have hell : CoreArithmeticNs170.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        PolynomialRingsNs988 = B.T.tensorPower (w : ℝ) PolynomialRingsNs988 := by
      rw [B.witt_subspace_eq_zero_of_prime_lem_2 PolynomialRingsNs988 hZC _ hc0, h_step_hyp_22396]
    have h_eq_hyp_6708 : B.T.tensorPower (w : ℝ) PolynomialRingsNs988 ≤ MatrixLinearNs1248 := by
      rw [← hell, ← h_step_hyp_53104, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46 L V PolynomialRingsNs988]
      refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 L h_step_hyp_16490).trans ?_
      rw [h_step_hyp_21066, ← Closed2.convex_measure_eq_of_matrix_lem_154 (T := B.T) _ L (h_step_hyp_12022 _)]
      exact (Closed2.submodule_abs_le_lem_32 (T := B.T) _ (B.T.matrix_mem_fld_2 L _ (h_step_hyp_12022 _)) (h_step_hyp_12022 _)).2
        (matrix_linear_le_of_matrix_lem_58 B.T L le_rfl)
    have h2 : B.T.tensorPower (w : ℝ) C' = MatrixLinearNs1248 := by
      rw [h_step_hyp_33144, h_step_hyp_21066, ← Closed2.core_arithmetic_eq_lem_15122 (T := B.T) _ _ (h_step_hyp_12022 _)]; congr 1; ring
    refine (Closed2.submodule_abs_le_lem_32 (T := B.T) (w : ℝ) hZC (B.T.submodule_lt_lem_10 _ _ (h_step_hyp_12022 _))).1 ?_
    rw [h2]; exact h_eq_hyp_6708
  have hrel : B.T.rel X C' ≤ B.T.rel X (MatrixLinearNs1248.tensorLiouvilleDef_10 V) := by
    rw [← B.T.prop_fld_2318 X (MatrixLinearNs1248.tensorLiouvilleDef_10 V)]
    exact CoreArithmeticNs3730.convex_measure_le_lem_3936 B.T.toCoreArithmeticNs3730 X IsConvexMeasureExistsPred82
  have deriv_coeff_nat_deg_le_lem_6 : B.T.rel X (MatrixLinearNs1248.tensorLiouvilleDef_10 V) ≤
      ∑ i : Fin q, B.T.rel (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U := by
    rw [← h_step_hyp_6948]
    refine (matrix_linear_eq_of_matrix_sum_lem_2 B.T X U V).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (artin_galois_le_lem_3434 i).symm
  have hfin : ∑ i : Fin q, B.T.rel (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (matrix_linear_exists_lem_288 i).2
  have h_le_hyp_14208 : X ≤ B.T.o.pow (Fin q) :=
    ((B.iso (Fin q)).monotone (CoreArithmeticNs170.Sub.matrix_le_lem_6 IsDegAbsExistsPred ((B.iso (Fin e)).symm.monotone hSP.2.1))).trans (B.prop_fld_2112 IsDegAbsExistsPred)
  have hconv := Closed2.convex_le_lem_4 (T := B.T) hXC h_le_hyp_14208
  set t : ℝ := (E : ℝ) - w with h_step_hyp_45322
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by rw [h_step_hyp_45322]; linarith
  have h_eq_zero_hyp_142 : B.T.coeffAbsSumDef X 0 = 0 := by
    unfold Closed2.coeffAbsSumDef
    rw [Closed2.convex_measure_mem_lem_46 (T := B.T) (h_step_hyp_12022 _), B.T.convex_measure_eq_zero_lem_766 h_le_hyp_14208]; rfl
  have h_step_hyp_60916 : t * B.T.coeffAbsSumDef X 1 ≤ B.T.coeffAbsSumDef X t := by
    have matrix_linear_exists_lem_1318 : 0 < t := by linarith
    have ha : (0 : ℝ) ≤ 1 - 1 / t := by rw [sub_nonneg, div_le_one matrix_linear_exists_lem_1318]; exact core_arithmetic_eq_lem_1284
    have hb : (0 : ℝ) ≤ 1 / t := by positivity
    have hab : (1 - 1 / t) + 1 / t = (1 : ℝ) := by ring
    have := hconv.2 (Set.mem_Ici.2 (le_refl (0 : ℝ))) (Set.mem_Ici.2 matrix_linear_exists_lem_1318.le) ha hb hab
    simp only [smul_eq_mul, mul_zero, zero_add, h_eq_zero_hyp_142] at this
    rw [one_div_mul_cancel matrix_linear_exists_lem_1318.ne'] at this
    have h3 := mul_le_mul_of_nonneg_left this matrix_linear_exists_lem_1318.le
    rw [← mul_assoc, mul_one_div_cancel matrix_linear_exists_lem_1318.ne', one_mul] at h3
    exact h3
  have matrix_eq_zero_lem_168 : ConvexMeasureNs826.matrixLinearDef_900 (M := R) ((Z.coreArithmeticDef_2066 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) q e)) =
      B.T.coeffAbsSumDef X 1 := by
    rw [← matrix_linear_eq_of_matrix_prime_lem_4 u h_iff_hyp_102]
    exact Z.prop_fld_2214 IsDegAbsExistsPred (𝔟.b e)
  have h_sum_hyp_348 : t * B.T.coeffAbsSumDef X 1 ≤
      ∑ i : Fin q, (B.T.rel (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal := by
    refine h_step_hyp_60916.trans ?_
    rw [← ENNReal.toReal_sum fun i _ => (matrix_linear_exists_lem_288 i).2]
    exact ENNReal.toReal_mono hfin (hrel.trans deriv_coeff_nat_deg_le_lem_6)
  have h_sum_hyp_202 : ∑ i : Fin q, B.IsConvexMeasureLePred90 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E +
      ∑ i : Fin q, (B.T.rel (B.polynomial_rings_le_of_nat_deg_lem (matrixDef_770 (u + ((P : ℕ) : O) * ((i : ℕ) : O), 1) e) S) U).toReal ≤
        q * E * 𝔟.artinGaloisDef_56 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (matrix_linear_exists_lem_288 i).1).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [matrix_eq_zero_lem_168]
  linarith

theorem zmod_le_of_sum_lem_2 {ι : O →+* PrimeZmodPrimeStruct P} {R : ConvexMeasureNs826.{0} (PrimeZmodPrimeStruct P)} (Z : CoreArithmeticNs2216 B ι R) {𝔟 : MatrixLinearNs1896 M}
    (h : 𝔟.ConvexMeasureNs128) (u : O) {q : ℕ} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, B.IsConvexMeasureLePred90 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
      2 * q ^ 2 * 𝔟.artinGaloisDef_56 + E * Z.nat_deg_exists_lem 𝔟 ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := padic_val_matrix_exists_of_prime_lem (P : ℕ) P.2 u hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with h_step_hyp_24272
  set x : OnePoint (PrimeZmodPrimeStruct P) := ((ι u : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) with hx
  have hρ : 0 ≤ 𝔟.artinGaloisDef_56 := by
    rw [← 𝔟.convex_measure_ne_zero_lem_90 (p := ((0 : 𝔽), (1 : 𝔽))) (by simp), ← (B.prop_fld_224 _).2]
    exact ENNReal.toReal_nonneg
  have h_step_hyp_30152 : 0 ≤ Z.nat_deg_exists_lem 𝔟 x q := Z.val_eq_zero_lem_16 h x q
  have matrix_eq_zero_lem_168 : ConvexMeasureNs826.matrixLinearDef_900 (Z.zmodZmodDef_112 𝔟 x q) ≤ q * 𝔟.artinGaloisDef_56 := by
    have := h_step_hyp_30152; unfold CoreArithmeticNs2216.nat_deg_exists_lem at this; linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_or_gt E w with h_step_hyp_60436 | h_step_hyp_60436
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast h_step_hyp_60436.trans hw
    have h2 : 0 ≤ (E : ℝ) * Z.nat_deg_exists_lem 𝔟 x q := mul_nonneg (Nat.cast_nonneg E) h_step_hyp_30152
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg polynomial_rings_eq_lem_1442 hρ)
    calc ∑ i : Fin q, B.IsConvexMeasureLePred90 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.artinGaloisDef_56 :=
          Finset.sum_le_sum fun i _ => B.convex_measure_le_lem_626 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.artinGaloisDef_56 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * q ^ 2 * 𝔟.artinGaloisDef_56 + E * Z.nat_deg_exists_lem 𝔟 x q := by nlinarith
  · have h_le_hyp_5120 : (w : ℝ) + 1 ≤ E := by exact_mod_cast h_step_hyp_60436
    have key := fun e => B.padic_val_le_of_sum_lem        Z 𝔟 u hq E e h_le_hyp_5120
    have hlim := Z.tendsto_eq_of_zmod_lem_4 𝔟              x q
    have hle : ∑ i : Fin q, B.IsConvexMeasureLePred90 𝔟 (u + ((P : ℕ) : O) * ((i : ℕ) : O)) E ≤
        q * E * 𝔟.artinGaloisDef_56 - ((E : ℝ) - w) * ConvexMeasureNs826.matrixLinearDef_900 (Z.zmodZmodDef_112 𝔟 x q) :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.artinGaloisDef_56)) key
    have h_ideal_hyp_148 : (w : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (Z.zmodZmodDef_112 𝔟 x q) ≤ 2 * q ^ 2 * 𝔟.artinGaloisDef_56 := by
      rcases le_or_gt 0 (ConvexMeasureNs826.matrixLinearDef_900 (Z.zmodZmodDef_112 𝔟 x q)) with h_lt_hyp_1466 | h_lt_hyp_1466
      · calc (w : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (Z.zmodZmodDef_112 𝔟 x q) ≤ (2 * q) * (q * 𝔟.artinGaloisDef_56) :=
              mul_le_mul hw' matrix_eq_zero_lem_168 h_lt_hyp_1466 (by positivity)
          _ = 2 * q ^ 2 * 𝔟.artinGaloisDef_56 := by ring
      · have : (w : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (Z.zmodZmodDef_112 𝔟 x q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) h_lt_hyp_1466.le
        nlinarith [mul_nonneg (mul_nonneg polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_1442) hρ]
    unfold CoreArithmeticNs2216.nat_deg_exists_lem
    nlinarith

end TensorLiouvilleNs6
end AnalyticZeroFree.Field
