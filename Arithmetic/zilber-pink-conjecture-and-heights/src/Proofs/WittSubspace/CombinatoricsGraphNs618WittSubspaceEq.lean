module

public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart7
public import Proofs.CombinatoricsGraph.AnalyticZeroFreePolyMatrix4
public import Proofs.WittSubspace.AnalyticZeroFreeCoreArithmeticEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville CoreArithmeticNs3666 ConvexMeasureNs2026

variable {A : MatrixLinearNs110} (P : Nat.Primes)

private theorem witt_subspace_eq_lem_1722 (v : ℤ) {q : ℕ} (e : ℕ) (i : Fin q) :
    IsCoreArithmeticExistsPred526 ℤ (fun _ : Unit => i) * polyMatrixDef_4 (P : ℕ) v q e = WittSubspaceNs806.ev (v + (P : ℕ) * (i : ℕ)) e := by
  ext k j
  simp [Matrix.mul_apply, IsCoreArithmeticExistsPred526, polyMatrixDef_4, WittSubspaceNs806.witt_subspace_eq_lem_2214]

private theorem witt_subspace_eq_of_matrix_sum_lem (T : Closed2) {e q : ℕ} (S : T.Sub (Fin e)) (U : T.Sub Unit)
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

private theorem zmod_eq_lem_662 (v : ℤ) : convexMeasureDef_372 P (v : ZMod P) = (v : PrimeZmodPrimeStruct P) := by
  unfold convexMeasureDef_372
  rw [ZMod.natCast_val, ZMod.cast_intCast]
  exact dvd_refl _

private theorem zmod_eq_lem_192 (v : ℤ) (q e : ℕ) :
    matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P (v : ZMod P))) q e =
      matrixMatrixDef_262 (PrimeZmodPrimeStruct P) (trunc ℤ q e * matrixDef_736 !![(1 : ℤ), v; 0, 1] e) := by
  have hg : (matrixDef_26 (zmodZmodDef_76 P (v : ZMod P)) : Matrix (Fin 2) (Fin 2) (PrimeZmodPrimeStruct P)) = !![1, -(v : PrimeZmodPrimeStruct P); 0, 1] := by
    simp [matrixDef_26, zmodZmodDef_76, zmod_eq_lem_662]
  have hinv : (matrixDef_736 (matrixDef_26 (zmodZmodDef_76 P (v : ZMod P))) e)⁻¹ = matrixDef_736 !![(1 : PrimeZmodPrimeStruct P), (v : PrimeZmodPrimeStruct P); 0, 1] e := by
    apply Matrix.inv_eq_left_inv
    rw [← polynomial_rings_eq_of_matrix_lem_104, hg, Matrix.mul_fin_two, ← matrix_det_coeff_ne_zero_lem (A := PrimeZmodPrimeStruct P) e]
    congr 1
    rw [Matrix.one_fin_two]
    simp
  unfold matrixMatrixDef_86
  rw [hinv]
  show _ = (trunc ℤ q e * matrixDef_736 !![(1 : ℤ), v; 0, 1] e).map (Int.castRingHom (PrimeZmodPrimeStruct P))
  rw [Matrix.map_mul, polynomial_rings_eq_of_matrix_lem_174]
  congr 1
  · ext i j
    simp [trunc]
  · congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp

private theorem witt_subspace_le_of_matrix_lem_32 (T : Closed2) {ι κ : Type} [Fintype ι] [Fintype κ] (g : Matrix κ ι ℤ) {S : T.Sub ι}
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

private theorem witt_subspace_eq_of_matrix_lem_82 {q e : ℕ} {IsDegAbsExistsPred M : Matrix (Fin q) (Fin e) ℤ} (h : ∀ i j, ((P : ℕ) : ℤ) ∣ IsDegAbsExistsPred i j - M i j) :
    matrixMatrixDef_262 (PrimeZmodPrimeStruct P) IsDegAbsExistsPred = matrixMatrixDef_262 (PrimeZmodPrimeStruct P) M := by
  ext i j
  simp only [matrixMatrixDef_262, Matrix.map_apply]
  have := (CharP.intCast_eq_zero_iff (PrimeZmodPrimeStruct P) (P : ℕ) _).2 (h i j)
  push_cast at this
  exact sub_eq_zero.1 this

private theorem padic_val_le_of_sum_lem (𝔟 : MatrixLinearNs1896 A.M) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (E e : ℕ)
    (h_step_hyp_60436 : (padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) : ℝ) + 1 ≤ E) :
    ∑ i : Fin q, IsConvexMeasureLePred90 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤
      q * E * 𝔟.artinGaloisDef_56 - ((E : ℝ) - padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial)) *
        ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2066 P 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P (v : ZMod P))) q e)) := by
  classical
  obtain ⟨IsDegAbsExistsPred, V, L, h_step_hyp_61088, h_step_hyp_53104, h_iff_hyp_102, -⟩ := padic_val_matrix_exists_of_prime_lem_2 (P : ℕ) P.2 v hq e
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with hw
  set S := A.IsPolynomialRingsExistsPred102 P (𝔟.b e) with h_step_hyp_43226
  set PolynomialRingsNs1928 := polyMatrixDef_4 (P : ℕ) v q e with h_step_hyp_10858
  have hSP : (A.pl P).T.ConvexMeasureNs26 S := (A.prop_fld_224 P (𝔟.b e)).1
  have h_step_hyp_12022 : ∀ (ι : Type) [Fintype ι], (A.pl P).T.o.pow ι ∈ (A.pl P).T.C ι := fun ι _ => (A.pl P).T.prop_fld_1106 ι ((A.pl P).T.matrix_mem_lem_52 ι)
  set U : (A.pl P).T.Sub Unit := (A.pl P).T.tensorPower (E : ℝ) ((A.pl P).T.o.pow Unit) with hU
  have matrix_linear_exists_lem_288 : ∀ i : Fin q, IsConvexMeasureLePred90 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E +
      ((A.pl P).T.rel (S.map (WittSubspaceNs806.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal ≤ E * 𝔟.artinGaloisDef_56 ∧
      (A.pl P).T.rel (S.map (WittSubspaceNs806.ev (v + (P : ℕ) * (i : ℕ)) e)) U ≠ ⊤ := by
    intro i
    set s : ℤ := v + (P : ℕ) * (i : ℕ) with hs
    set I := A.IsPolynomialRingsExistsPred102 P (𝔟.convex_measure_eq_lem_120 ((s : ℚ), 1)) with h_step_hyp_26416
    have hIP : (A.pl P).T.ConvexMeasureNs26 I := (A.prop_fld_224 P _).1
    have h_eq_hyp_9756 : (A.pl P).T.artinGaloisDef_56 I = 𝔟.artinGaloisDef_56 := by
      rw [h_step_hyp_26416, (A.prop_fld_224 P _).2, 𝔟.convex_measure_ne_zero_lem_90 (p := ((s : ℚ), 1)) (by simp)]
    have hρ : 0 ≤ 𝔟.artinGaloisDef_56 := h_eq_hyp_9756 ▸ ENNReal.toReal_nonneg
    have hY : S.map (WittSubspaceNs806.ev s e) ≤ I := by
      refine (A.convex_measure_eq_of_matrix_lem_88 P (WittSubspaceNs806.ev s e) (𝔟.b e)).trans ((A.IsPolynomialRingsExistsPred102 P).monotone ?_)
      rw [WittSubspaceNs806.witt_subspace_eq_lem_1486]
      exact le_iSup (fun e => (𝔟.b e).map (matrixDef_770 ((s : ℚ), 1) e)) e
    have hsum := WittSubspaceNs806.witt_subspace_eq_lem_1408 (T := (A.pl P).T) hIP hY (Nat.cast_nonneg (α := ℝ) E)
    rw [h_eq_hyp_9756] at hsum
    have coeff_ne_zero_of_val_lem : (A.pl P).T.rel I (S.map (WittSubspaceNs806.ev s e) ⊔ (A.pl P).T.tensorPower (E : ℝ) I) + (A.pl P).T.rel (S.map (WittSubspaceNs806.ev s e)) U ≠ ⊤ := by
      rw [hsum]; exact ENNReal.ofReal_ne_top
    obtain ⟨h1, h2⟩ := ENNReal.add_ne_top.1 coeff_ne_zero_of_val_lem
    refine ⟨?_, h2⟩
    have h_eq_hyp_2204 := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_add h1 h2, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg E) hρ)] at h_eq_hyp_2204
    have hle : IsConvexMeasureLePred90 P 𝔟 s E ≤ ((A.pl P).T.rel I (S.map (WittSubspaceNs806.ev s e) ⊔ (A.pl P).T.tensorPower (E : ℝ) I)).toReal := by
      unfold IsConvexMeasureLePred90
      exact ciInf_le ⟨0, by rintro _ ⟨e', rfl⟩; exact ENNReal.toReal_nonneg⟩ e
    linarith
  have artin_galois_le_lem_3434 : ∀ i : Fin q, (A.pl P).T.rel (S.map (WittSubspaceNs806.ev (v + (P : ℕ) * (i : ℕ)) e)) U =
      (A.pl P).T.rel S (U.tensorLiouvilleDef_10 (IsCoreArithmeticExistsPred526 ℤ (fun _ : Unit => i) * PolynomialRingsNs1928)) := by
    intro i
    rw [h_step_hyp_10858, witt_subspace_eq_lem_1722, CoreArithmeticNs3730.matrix_linear_eq_of_matrix_lem_10 (A.pl P).T.toCoreArithmeticNs3730]
  set B := (A.pl P).T.tensorPower (E : ℝ) ((A.pl P).T.o.pow (Fin q)) with h_step_hyp_21066
  set C' := (A.pl P).T.tensorPower ((E : ℝ) - w) ((A.pl P).T.o.pow (Fin q)) with h_step_hyp_33144
  have h_step_hyp_6948 : U.pow (Fin q) = B := by
    rw [hU, h_step_hyp_21066, Closed2.matrix_mem_lem_262, Closed2.convex_measure_eq_lem_7308 (T := (A.pl P).T) _ (by simpa [Closed2.matrix_mem_lem_262] using h_step_hyp_12022 Unit)]
  have hBC : B ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.submodule_lt_lem_10 _ _ (h_step_hyp_12022 _)
  have IsConvexMeasureExistsPred82 : S ⊓ B.tensorLiouvilleDef_10 PolynomialRingsNs1928 ≤ C'.tensorLiouvilleDef_10 IsDegAbsExistsPred := by
    set Z := S ⊓ B.tensorLiouvilleDef_10 PolynomialRingsNs1928 with h_step_hyp_32496
    have hZC : Z ∈ (A.pl P).T.C (Fin e) := (A.pl P).T.convex_measure_prop_of_matrix_lem_4 PolynomialRingsNs1928 S hSP.1 B hBC
    have hXC : Z.map IsDegAbsExistsPred ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.matrix_mem_fld_2 IsDegAbsExistsPred Z hZC
    have h_step_hyp_5732 : (Z.map IsDegAbsExistsPred).map V ≤ B := by
      rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, ← h_step_hyp_61088]; exact CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 inf_le_right
    have hc0 : ((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by exact_mod_cast P.2.ne_zero)) (by exact_mod_cast (Nat.factorial_pos _).ne')
    have h_step_hyp_22396 : padicValInt (P : ℕ) (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) = w := by
      have log_height_abs_le_lem : (((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) =
          (((P : ℕ) ^ (q - 1) * (q - 1).factorial : ℕ) : ℤ) := by push_cast; ring
      rw [log_height_abs_le_lem, padicValInt.of_nat]
    have hell : CoreArithmeticNs170.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
        (Z.map IsDegAbsExistsPred) = (A.pl P).T.tensorPower (w : ℝ) (Z.map IsDegAbsExistsPred) := by
      rw [A.coeffAbsSumDef P (Z.map IsDegAbsExistsPred) hXC _ hc0, h_step_hyp_22396]
    have h_eq_hyp_6708 : (A.pl P).T.tensorPower (w : ℝ) (Z.map IsDegAbsExistsPred) ≤ B := by
      rw [← hell]
      calc CoreArithmeticNs170.Sub.map ((((P : ℕ) : ℤ) ^ (q - 1) * ((q - 1).factorial : ℤ)) • (1 : Matrix (Fin q) (Fin q) ℤ))
            (Z.map IsDegAbsExistsPred) = ((Z.map IsDegAbsExistsPred).map V).map L := by rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46 L V (Z.map IsDegAbsExistsPred), h_step_hyp_53104]
        _ ≤ B.map L := CoreArithmeticNs170.Sub.matrix_le_lem_6 L h_step_hyp_5732
        _ ≤ B := by
          rw [h_step_hyp_21066, ← Closed2.convex_measure_eq_of_matrix_lem_154 (T := (A.pl P).T) _ L (h_step_hyp_12022 _)]
          exact (Closed2.submodule_abs_le_lem_32 (T := (A.pl P).T) _ ((A.pl P).T.matrix_mem_fld_2 L _ (h_step_hyp_12022 _)) (h_step_hyp_12022 _)).2 (witt_subspace_le_of_matrix_lem_32 (A.pl P).T L le_rfl)
    have hX : Z.map IsDegAbsExistsPred ≤ C' := by
      have h2 : (A.pl P).T.tensorPower (w : ℝ) C' = B := by
        rw [h_step_hyp_33144, h_step_hyp_21066, ← Closed2.core_arithmetic_eq_lem_15122 (T := (A.pl P).T) _ _ (h_step_hyp_12022 _)]; congr 1; ring
      refine (Closed2.submodule_abs_le_lem_32 (T := (A.pl P).T) (w : ℝ) hXC ((A.pl P).T.submodule_lt_lem_10 _ _ (h_step_hyp_12022 _))).1 ?_
      rw [h2]; exact h_eq_hyp_6708
    exact CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 hX
  have hrel : (A.pl P).T.rel (S.map IsDegAbsExistsPred) C' ≤ (A.pl P).T.rel S (B.tensorLiouvilleDef_10 PolynomialRingsNs1928) := by
    rw [CoreArithmeticNs3730.matrix_linear_eq_of_matrix_lem_10 (A.pl P).T.toCoreArithmeticNs3730, ← (A.pl P).T.prop_fld_2318 S (B.tensorLiouvilleDef_10 PolynomialRingsNs1928)]
    exact CoreArithmeticNs3730.convex_measure_le_lem_3936 (A.pl P).T.toCoreArithmeticNs3730 S IsConvexMeasureExistsPred82
  have deriv_coeff_nat_deg_le_lem_6 : (A.pl P).T.rel S (B.tensorLiouvilleDef_10 PolynomialRingsNs1928) ≤ ∑ i : Fin q, (A.pl P).T.rel (S.map (WittSubspaceNs806.ev (v + (P : ℕ) * (i : ℕ)) e)) U := by
    rw [← h_step_hyp_6948]
    refine (witt_subspace_eq_of_matrix_sum_lem (A.pl P).T S U PolynomialRingsNs1928).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun i _ => (artin_galois_le_lem_3434 i).symm
  have hfin : ∑ i : Fin q, (A.pl P).T.rel (S.map (WittSubspaceNs806.ev (v + (P : ℕ) * (i : ℕ)) e)) U ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun i _ => (matrix_linear_exists_lem_288 i).2
  set X := S.map IsDegAbsExistsPred with h_step_hyp_53260
  have h_mem_hyp_430 : X ∈ (A.pl P).T.C (Fin q) := (A.pl P).T.matrix_mem_fld_2 IsDegAbsExistsPred S hSP.1
  have h_le_hyp_14208 : X ≤ (A.pl P).T.o.pow (Fin q) := witt_subspace_le_of_matrix_lem_32 (A.pl P).T IsDegAbsExistsPred hSP.2.1
  have hconv := Closed2.convex_le_lem_4 (T := (A.pl P).T) h_mem_hyp_430 h_le_hyp_14208
  set t : ℝ := (E : ℝ) - w with h_step_hyp_45322
  have core_arithmetic_eq_lem_1284 : 1 ≤ t := by rw [h_step_hyp_45322]; linarith
  have h_eq_zero_hyp_142 : (A.pl P).T.coeffAbsSumDef X 0 = 0 := by
    unfold Closed2.coeffAbsSumDef
    rw [Closed2.convex_measure_mem_lem_46 (T := (A.pl P).T) (h_step_hyp_12022 _), (A.pl P).T.convex_measure_eq_zero_lem_766 h_le_hyp_14208]; rfl
  have h_step_hyp_60916 : t * (A.pl P).T.coeffAbsSumDef X 1 ≤ (A.pl P).T.coeffAbsSumDef X t := by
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
  have matrix_eq_zero_lem_168 : ConvexMeasureNs826.matrixLinearDef_900 (M := (A.res P).M) ((coreArithmeticDef_2066 P 𝔟 e).map (matrixMatrixDef_86 (matrixDef_26 (zmodZmodDef_76 P (v : ZMod P))) q e)) =
      (A.pl P).T.coeffAbsSumDef X 1 := by
    rw [zmod_eq_lem_192, ← witt_subspace_eq_of_matrix_lem_82 P h_iff_hyp_102]
    exact witt_subspace_prop_of_matrix_prime_lem_4 P IsDegAbsExistsPred (𝔟.b e)
  have h_sum_hyp_348 : t * (A.pl P).T.coeffAbsSumDef X 1 ≤ ∑ i : Fin q, ((A.pl P).T.rel (S.map (WittSubspaceNs806.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal := by
    refine h_step_hyp_60916.trans ?_
    rw [← ENNReal.toReal_sum fun i _ => (matrix_linear_exists_lem_288 i).2]
    exact ENNReal.toReal_mono hfin (hrel.trans deriv_coeff_nat_deg_le_lem_6)
  have h_sum_hyp_202 : ∑ i : Fin q, IsConvexMeasureLePred90 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E +
      ∑ i : Fin q, ((A.pl P).T.rel (S.map (WittSubspaceNs806.ev (v + (P : ℕ) * (i : ℕ)) e)) U).toReal ≤ q * E * 𝔟.artinGaloisDef_56 := by
    rw [← Finset.sum_add_distrib]
    refine (Finset.sum_le_sum fun i _ => (matrix_linear_exists_lem_288 i).1).trans (le_of_eq ?_)
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
  rw [matrix_eq_zero_lem_168]
  linarith

theorem zmod_le_of_sum_lem_2 {𝔟 : MatrixLinearNs1896 A.M} (h : 𝔟.ConvexMeasureNs128) (v : ℤ) {q : ℕ} (hq : 1 ≤ q) (E : ℕ) :
    ∑ i : Fin q, IsConvexMeasureLePred90 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤ 2 * q ^ 2 * 𝔟.artinGaloisDef_56 + E * nat_deg_exists_lem P 𝔟 (v : ZMod P) q := by
  classical
  obtain ⟨-, -, -, -, -, -, hw⟩ := padic_val_matrix_exists_of_prime_lem_2 (P : ℕ) P.2 v hq 0
  set w : ℕ := padicValNat (P : ℕ) ((P : ℕ) ^ (q - 1) * (q - 1).factorial) with h_step_hyp_24272
  have hρ : 0 ≤ 𝔟.artinGaloisDef_56 := by
    rw [← 𝔟.convex_measure_ne_zero_lem_90 (p := ((0 : ℚ), (1 : ℚ))) (by simp), ← (A.prop_fld_224 P _).2]
    exact ENNReal.toReal_nonneg
  have h_step_hyp_30152 : 0 ≤ nat_deg_exists_lem P 𝔟 (v : ZMod P) q := val_eq_zero_lem_16 P h _ q
  have matrix_eq_zero_lem_168 : ConvexMeasureNs826.matrixLinearDef_900 (zmodZmodDef_112 P 𝔟 (v : ZMod P) q) ≤ q * 𝔟.artinGaloisDef_56 := by
    have := h_step_hyp_30152; unfold nat_deg_exists_lem at this; linarith
  have hw' : (w : ℝ) ≤ 2 * q := by exact_mod_cast hw
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  rcases le_or_gt E w with h_step_hyp_60436 | h_step_hyp_60436
  · have h1 : (E : ℝ) ≤ 2 * q := by exact_mod_cast h_step_hyp_60436.trans hw
    have h2 : 0 ≤ (E : ℝ) * nat_deg_exists_lem P 𝔟 (v : ZMod P) q := mul_nonneg (Nat.cast_nonneg E) h_step_hyp_30152
    have h3 := mul_le_mul_of_nonneg_right h1 (mul_nonneg polynomial_rings_eq_lem_1442 hρ)
    calc ∑ i : Fin q, IsConvexMeasureLePred90 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤ ∑ _i : Fin q, (E : ℝ) * 𝔟.artinGaloisDef_56 :=
          Finset.sum_le_sum fun i _ => convex_measure_le_lem_626 P 𝔟 _ (Nat.cast_nonneg (α := ℝ) E)
      _ = q * E * 𝔟.artinGaloisDef_56 := by simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]; ring
      _ ≤ 2 * q ^ 2 * 𝔟.artinGaloisDef_56 + E * nat_deg_exists_lem P 𝔟 (v : ZMod P) q := by nlinarith
  · have h_le_hyp_5120 : (w : ℝ) + 1 ≤ E := by exact_mod_cast h_step_hyp_60436
    have key := fun e => padic_val_le_of_sum_lem          P 𝔟 v hq E e h_le_hyp_5120
    have hlim := tendsto_eq_of_zmod_lem_4 P 𝔟              (v : ZMod P) q
    have hle : ∑ i : Fin q, IsConvexMeasureLePred90 P 𝔟 (v + (P : ℕ) * (i : ℕ)) E ≤
        q * E * 𝔟.artinGaloisDef_56 - ((E : ℝ) - w) * ConvexMeasureNs826.matrixLinearDef_900 (zmodZmodDef_112 P 𝔟 (v : ZMod P) q) :=
      ge_of_tendsto' ((hlim.const_mul ((E : ℝ) - w)).const_sub (q * E * 𝔟.artinGaloisDef_56)) key
    have h_ideal_hyp_148 : (w : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (zmodZmodDef_112 P 𝔟 (v : ZMod P) q) ≤ 2 * q ^ 2 * 𝔟.artinGaloisDef_56 := by
      rcases le_or_gt 0 (ConvexMeasureNs826.matrixLinearDef_900 (zmodZmodDef_112 P 𝔟 (v : ZMod P) q)) with h_lt_hyp_1466 | h_lt_hyp_1466
      · calc (w : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (zmodZmodDef_112 P 𝔟 (v : ZMod P) q) ≤ (2 * q) * (q * 𝔟.artinGaloisDef_56) :=
              mul_le_mul hw' matrix_eq_zero_lem_168 h_lt_hyp_1466 (by positivity)
          _ = 2 * q ^ 2 * 𝔟.artinGaloisDef_56 := by ring
      · have : (w : ℝ) * ConvexMeasureNs826.matrixLinearDef_900 (zmodZmodDef_112 P 𝔟 (v : ZMod P) q) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg w) h_lt_hyp_1466.le
        nlinarith [mul_nonneg (mul_nonneg polynomial_rings_eq_lem_1442 polynomial_rings_eq_lem_1442) hρ]
    unfold nat_deg_exists_lem
    nlinarith

end AnalyticZeroFree
