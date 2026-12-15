import Proofs.WittSubspace.AllDegreesFormLinIndepEq
import Proofs.WittSubspace.PlacedTensorLiouvilleCastMatrixLt2Part2
import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleActMatrixLinearEqPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleDirectedConvexMeasureLePart2

open scoped ENNReal
namespace Arithmetic2.AllDegreesForm
open PlacedTensorLiouville NumberField Module

section Regular
variable {R S n ι : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype n] [DecidableEq n] [DecidableEq ι]

private theorem matrix_eq_lem_1772 (b : Basis n R S) (c : S) :
    lin_indep_eq_lem b (c • (1 : Matrix ι ι S)) =
      Matrix.of fun k i => if k.1 = i.1 then Algebra.leftMulMatrix b c k.2 i.2 else 0 := by
  ext k i
  by_cases h : k.1 = i.1 <;> simp [lin_indep_eq_lem, h, Matrix.one_apply]

private theorem matrix_eq_lem_1326 [Fintype ι] (b : Basis n R S) (c c' : S) :
    lin_indep_eq_lem b (c • (1 : Matrix ι ι S)) * lin_indep_eq_lem b (c' • (1 : Matrix ι ι S)) =
      lin_indep_eq_lem b ((c * c') • (1 : Matrix ι ι S)) := by
  rw [matrix_eq_lem_1772, matrix_eq_lem_1772, matrix_eq_lem_1772, map_mul]
  ext k i
  by_cases h : k.1 = i.1 <;>
    simp [Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, Finset.sum_ite_eq', h]

private theorem combinatorics_graph_eq_of_matrix_lem_34 [Fintype ι] (b : Basis n R S) (r : R) :
    lin_indep_eq_lem b (algebraMap R S r • (1 : Matrix ι ι S)) = r • (1 : Matrix (ι × n) (ι × n) R) := by
  rw [matrix_eq_lem_1772, AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
  ext k i
  by_cases h : k.1 = i.1 <;> by_cases h' : k.2 = i.2 <;> simp [Matrix.one_apply, h, h', Prod.ext_iff]

end Regular

section Cast
variable {𝔽 n ι κ : Type} [Field 𝔽] [NumberField 𝔽] [Fintype n]

private theorem matrix_linear_eq_lem_5256 (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j) (y : 𝓞 𝔽) (k : n) :
    b.repr (y : 𝔽) k = (ω.repr y k : ℚ) := by
  have e : (y : 𝔽) = ∑ j, (ω.repr y j : ℚ) • b j := by
    conv_lhs => rw [← ω.sum_repr y]
    simp [hb, Int.cast_smul_eq_zsmul]
  rw [e, b.repr_sum_self]

private theorem witt_subspace_eq_of_matrix_lem_42 [DecidableEq n] (ω : Basis n ℤ (𝓞 𝔽)) (b : Basis n ℚ 𝔽) (hb : ∀ j, b j = ω j)
    (t : Matrix κ ι (𝓞 𝔽)) : matrixMatrixDef_262 ℚ (lin_indep_eq_lem ω t) = lin_indep_eq_lem b (matrixLinearDef_18 t) := by
  ext k i
  simp only [matrixMatrixDef_262, lin_indep_eq_lem, matrixLinearDef_18, Matrix.map_apply, Matrix.of_apply, Algebra.leftMulMatrix_eq_repr_mul, hb]
  rw [← map_mul, matrix_linear_eq_lem_5256 ω b hb]

end Cast

private theorem matrix_eq_lem_226 {𝔽 ι : Type} [Field 𝔽] [DecidableEq ι] (c : 𝓞 𝔽) :
    matrixLinearDef_18 (c • (1 : Matrix ι ι (𝓞 𝔽))) = (c : 𝔽) • (1 : Matrix ι ι 𝔽) := by
  ext k i
  by_cases h : k = i <;> simp [matrixLinearDef_18, h]

private theorem matrix_eq_lem_750 {ι : Type} [DecidableEq ι] (q : ℤ) :
    matrixMatrixDef_262 ℚ (q • (1 : Matrix ι ι ℤ)) = (q : ℚ) • (1 : Matrix ι ι ℚ) := by
  ext k i
  by_cases h : k = i <;>
    simp only [matrixMatrixDef_262, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, h, ↓reduceIte, smul_eq_mul,
      mul_one, mul_zero, Int.cast_zero]

section Index
variable {A : MatrixLinearNs110} {κ : Type} [Fintype κ] [DecidableEq κ] (ℓ : Nat.Primes)

private theorem matrix_eq_lem_912 {q : ℤ} (hq : q ≠ 0) (S : A.M.Sub κ) :
    A.IsPolynomialRingsExistsPred102 ℓ S = (A.pl ℓ).T.o.pow κ ⊓ (A.IsPolynomialRingsExistsPred102 ℓ S).tensorLiouvilleDef_10 (q • (1 : Matrix κ κ ℤ)) := by
  have h := A.core_arithmetic_eq_of_matrix_prime_lem_12 ℓ (q • (1 : Matrix κ κ ℤ)) ⊤ S
  rwa [matrix_eq_lem_750, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 (Int.cast_ne_zero.2 hq).isUnit, CoreArithmeticNs170.Sub.matrix_eq_lem_2506, top_inf_eq,
    PlacedTensorLiouville.MatrixLinearNs110.core_arithmetic_eq_lem_14748] at h

private theorem witt_subspace_eq_of_matrix_lem_106 {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1) (S : A.M.Sub κ)
    (ht : S.map (matrixMatrixDef_262 ℚ t) = S) (hs : S.map (matrixMatrixDef_262 ℚ s) = S) :
    A.matrixMatrixPrimeDef ℓ t S = (A.pl ℓ).T.rel (A.IsPolynomialRingsExistsPred102 ℓ S) (((A.pl ℓ).T.o.pow κ).map t) := by
  have h_step_hyp_11428 : (A.IsPolynomialRingsExistsPred102 ℓ S).map t ≤ A.IsPolynomialRingsExistsPred102 ℓ S := (A.convex_measure_eq_of_matrix_lem_88 ℓ t S).trans_eq (by rw [ht])
  have hXs : (A.IsPolynomialRingsExistsPred102 ℓ S).map s ≤ A.IsPolynomialRingsExistsPred102 ℓ S := (A.convex_measure_eq_of_matrix_lem_88 ℓ s S).trans_eq (by rw [hs])
  have h_le_hyp_14208 : A.IsPolynomialRingsExistsPred102 ℓ S ≤ (A.pl ℓ).T.o.pow κ := ((A.prop_fld_224 ℓ S).1).2.1
  have h_step_hyp_35970 : (A.IsPolynomialRingsExistsPred102 ℓ S).map t = A.IsPolynomialRingsExistsPred102 ℓ S ⊓ ((A.pl ℓ).T.o.pow κ).map t := by
    refine le_antisymm (le_inf h_step_hyp_11428 (CoreArithmeticNs170.Sub.matrix_le_lem_6 t h_le_hyp_14208)) ?_
    have hc : (A.IsPolynomialRingsExistsPred102 ℓ S).tensorLiouvilleDef_10 t ≤ (A.IsPolynomialRingsExistsPred102 ℓ S).tensorLiouvilleDef_10 (q • (1 : Matrix κ κ ℤ)) := by
      rw [← hst, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
      exact CoreArithmeticNs170.Sub.matrix_le_lem_8 t (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 hXs)
    have core_arithmetic_prop_lem_2620 : (A.pl ℓ).T.o.pow κ ⊓ (A.IsPolynomialRingsExistsPred102 ℓ S).tensorLiouvilleDef_10 t ≤ A.IsPolynomialRingsExistsPred102 ℓ S :=
      (inf_le_inf_left _ hc).trans (matrix_eq_lem_912 ℓ hq S).ge
    rw [inf_comm, ← CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_6 t core_arithmetic_prop_lem_2620
  rw [PlacedTensorLiouville.MatrixLinearNs110.matrixMatrixPrimeDef, ht]
  refine MatrixLinearNs938.matrix_linear_le_lem_34 (A.pl ℓ).T.toCoreArithmeticNs3730 ?_
  rw [inf_eq_right.2 h_step_hyp_11428, h_step_hyp_35970]

private theorem padic_val_eq_of_matrix_lem_2 {t s : Matrix κ κ ℤ} {q : ℤ} (hq : q ≠ 0) (hst : s * t = q • 1)
    (primeSpectrumIdealPrimeDef : t * s = q • 1) (S : A.M.Sub κ) (ht : S.map (matrixMatrixDef_262 ℚ t) = S) :
    A.matrixMatrixPrimeDef ℓ s S + A.matrixMatrixPrimeDef ℓ t S = ENNReal.ofReal (padicValInt ℓ q * ConvexMeasureNs826.matrixLinearDef_900 S) := by
  have det_exists_lem_30 : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s) (⊥ : A.M.Sub κ) = ⊥ := by
    refine le_antisymm ?_ bot_le
    calc CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s) ⊥ ≤ CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ s) (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ t) ⊥) :=
          CoreArithmeticNs170.Sub.matrix_le_lem_8 _ bot_le
      _ = CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixMatrixDef_262 ℚ (t * s)) ⊥ := by
          rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem]
          congr 1
          ext i j
          simp [matrixMatrixDef_262, Matrix.mul_apply]
      _ = ⊥ := by
        rw [primeSpectrumIdealPrimeDef, matrix_eq_lem_750, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 (Int.cast_ne_zero.2 hq).isUnit, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
  have h := PlacedTensorLiouville.MatrixLinearNs110.witt_subspace_eq_of_matrix_lem_18 ℓ s t S
  have h_step_hyp_6472 : PlacedTensorLiouville.MatrixLinearNs110.IsAbsExistsPred156 t S = S := ht
  have matrix_linear_le_lem_796 : A.matrixMatrixPrimeDef ℓ (1 : Matrix κ κ ℤ) S = 0 := PlacedTensorLiouville.MatrixLinearNs110.witt_subspace_eq_zero_of_matrix_lem_4 ℓ (Matrix.mul_one 1) S
  have h_step_hyp_41692 : PlacedTensorLiouville.MatrixLinearNs110.IsAbsExistsPred156 (1 : Matrix κ κ ℤ) S = S := by
    show S.map (matrixMatrixDef_262 ℚ 1) = S
    rw [matrixMatrixDef_262, Matrix.map_one _ Int.cast_zero Int.cast_one, CoreArithmeticNs170.Sub.matrix_eq_lem]
  have hk : PlacedTensorLiouville.MatrixLinearNs110.card_eq_lem_12 s S = ⊥ := by
    show S ⊓ _ = ⊥
    rw [det_exists_lem_30, inf_bot_eq]
  rw [h_step_hyp_6472, hk, PlacedTensorLiouville.MatrixLinearNs110.matrix_eq_lem_1346, (A.pl ℓ).T.convex_measure_eq_zero_lem_766 bot_le, add_zero, hst,
    PlacedTensorLiouville.MatrixLinearNs110.padic_val_eq_of_matrix_lem ℓ hq, matrix_linear_le_lem_796, zero_add, h_step_hyp_41692] at h
  exact h.symm

end Index

section Lipschitz
variable {L : Type} [Lattice L] [ConvexMeasureNs2062 L]

private theorem abs_le_of_mono_lem_6 {F G : L → ℝ} {c : ℝ} (hF : Monotone F) (hG : Monotone G)
    (hsum : ∀ x, F x + G x = c * val x) (x y : L) : |F x - F y| ≤ c * ConvexMeasureNs2062.convexMeasureDef_34 x y := by
  have key : ∀ u w : L, u ≤ w → F w - F u ≤ c * (val w - val u) := fun u w h => by
    have := hG h
    have hu := hsum u
    have hw := hsum w
    linarith
  have h₁ : F x - F y ≤ c * ConvexMeasureNs2062.convexMeasureDef_34 x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_left : x ≤ x ⊔ y)
    have := hF (inf_le_right : x ⊓ y ≤ y)
    rw [ConvexMeasureNs2062.convexMeasureDef_34]
    linarith
  have h₂ : F y - F x ≤ c * ConvexMeasureNs2062.convexMeasureDef_34 x y := by
    have := key (x ⊓ y) (x ⊔ y) (inf_le_left.trans le_sup_left)
    have := hF (le_sup_right : y ≤ x ⊔ y)
    have := hF (inf_le_left : x ⊓ y ≤ x)
    rw [ConvexMeasureNs2062.convexMeasureDef_34]
    linarith
  exact abs_sub_le_iff.2 ⟨h₁, h₂⟩

private theorem core_arithmetic_eq_lem_12112 {F : L → ℝ} {c v : ℝ} (hc : 0 ≤ c) (core_arithmetic_eq_lem_15176 : 0 ≤ v)
    (hlip : ∀ x y, |F x - F y| ≤ c * ConvexMeasureNs2062.convexMeasureDef_34 x y) (P : L → Prop) (hP : ∀ y, P y → F y = v * val y)
    (hd : ∀ x, ∀ ε > 0, ∃ y, P y ∧ ConvexMeasureNs2062.convexMeasureDef_34 x y < ε) (x : L) : F x = v * val x := by
  have key : ∀ ε : ℝ, 0 < ε → |F x - v * val x| ≤ 0 + ε := fun ε hε => by
    have hK : 0 < c + v + 1 := by linarith
    obtain ⟨y, hy, hxy⟩ := hd x (ε / (c + v + 1)) (div_pos hε hK)
    have h₁ := hlip x y
    have h₂ : |val y - val x| ≤ ConvexMeasureNs2062.convexMeasureDef_34 x y := (ConvexMeasureNs2062.abs_le_lem_772 y x).trans_eq (ConvexMeasureNs2062.convex_measure_le_lem_2826 y x)
    have h₃ : |F x - v * val x| ≤ |F x - F y| + v * |val y - val x| := by
      have e : F x - v * val x = (F x - F y) + v * (val y - val x) := by rw [hP y hy]; ring
      rw [e]
      exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_of_nonneg core_arithmetic_eq_lem_15176])
    have h₄ : (c + v + 1) * (ε / (c + v + 1)) = ε := mul_div_cancel₀ _ hK.ne'
    have h₅ := ConvexMeasureNs2062.convex_measure_le_lem_3026 x y
    nlinarith [mul_le_mul_of_nonneg_left h₂ core_arithmetic_eq_lem_15176]
  exact sub_eq_zero.1 (abs_nonpos_iff.1 (le_of_forall_pos_le_add key))

end Lipschitz

theorem witt_subspace_eq_lem_1338 : IsWittSubspaceEqPred820 := by
  intro IsCombinatoricsGraphIffPred16 hw A 𝔽 _ _ ω E ℓ ι _ _ S a _ ha
  set q : ℤ := ((Algebra.norm ℤ a).natAbs : ℤ) with h_step_hyp_38540
  have hN : Algebra.norm ℤ a ≠ 0 := Algebra.norm_ne_zero_iff.2 ha
  have hq : q ≠ 0 := by simpa [h_step_hyp_38540] using hN
  have hdvd : a ∣ (q : 𝓞 𝔽) := by
    have h := Ideal.absNorm_mem (Ideal.span {a})
    rw [Ideal.absNorm_span_singleton, Ideal.mem_span_singleton] at h
    simpa [h_step_hyp_38540] using h
  obtain ⟨a', ha'⟩ := hdvd
  have h_lt_hyp_2124 : a' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at ha'
    exact hq (Int.cast_eq_zero.1 ha')
  have core_arithmetic_eq_lem_15176 : padicValInt ℓ q = padicValInt ℓ (Algebra.norm ℤ a) := by simp [h_step_hyp_38540, padicValInt, Int.natAbs_abs]
  set t := lin_indep_eq_lem ω (a • (1 : Matrix ι ι (𝓞 𝔽))) with h_step_hyp_29808
  set s := lin_indep_eq_lem ω (a' • (1 : Matrix ι ι (𝓞 𝔽))) with h_step_hyp_21154
  have hqc : (q : 𝓞 𝔽) = algebraMap ℤ (𝓞 𝔽) q := (eq_intCast _ q).symm
  have hst : s * t = q • 1 := by
    rw [h_step_hyp_21154, h_step_hyp_29808, matrix_eq_lem_1326, mul_comm, ← ha', hqc, combinatorics_graph_eq_of_matrix_lem_34]
  have primeSpectrumIdealPrimeDef : t * s = q • 1 := by
    rw [h_step_hyp_21154, h_step_hyp_29808, matrix_eq_lem_1326, ← ha', hqc, combinatorics_graph_eq_of_matrix_lem_34]
  have h_witt_le_hyp : ∀ c : 𝓞 𝔽, c ≠ 0 → ∀ S : E.B.M.Sub ι,
      (E.st.e ι S).map (matrixMatrixDef_262 ℚ (lin_indep_eq_lem ω (c • (1 : Matrix ι ι (𝓞 𝔽))))) = E.st.e ι S := by
    intro c hc S
    have hc' : (c : 𝔽) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.2 hc
    rw [witt_subspace_eq_of_matrix_lem_42 ω E.b E.b_eq, matrix_eq_lem_226, ← E.st.map, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 hc'.isUnit,
      CoreArithmeticNs170.Sub.matrix_eq_lem]
  have hd : (Fintype.card (Fin (finrank ℚ 𝔽)) : ℝ) = finrank ℚ 𝔽 := by simp
  have hsum : ∀ S : E.B.M.Sub ι, A.matrixMatrixPrimeDef ℓ s (E.st.e ι S) + A.matrixMatrixPrimeDef ℓ t (E.st.e ι S) =
      ENNReal.ofReal (padicValInt ℓ q * finrank ℚ 𝔽 * ConvexMeasureNs826.matrixLinearDef_900 S) := by
    intro S
    rw [padic_val_eq_of_matrix_lem_2 ℓ hq hst primeSpectrumIdealPrimeDef _ (h_witt_le_hyp a ha S), E.st.matrixLinearDef_900, hd, mul_assoc]
  have h_step_hyp_42704 : ∀ S : E.B.M.Sub ι, A.matrixMatrixPrimeDef ℓ t (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, add_top] at this
    exact ENNReal.ofReal_ne_top this.symm
  have h_step_hyp_40242 : ∀ S : E.B.M.Sub ι, A.matrixMatrixPrimeDef ℓ s (E.st.e ι S) ≠ ∞ := fun S h => by
    have := hsum S
    rw [h, top_add] at this
    exact ENNReal.ofReal_ne_top this.symm
  have hmono : ∀ {u : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}
      {w : Matrix (ι × Fin (finrank ℚ 𝔽)) (ι × Fin (finrank ℚ 𝔽)) ℤ}, w * u = q • 1 →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (matrixMatrixDef_262 ℚ u) = E.st.e ι S) →
      (∀ S : E.B.M.Sub ι, (E.st.e ι S).map (matrixMatrixDef_262 ℚ w) = E.st.e ι S) →
      Monotone fun S : E.B.M.Sub ι => A.matrixMatrixPrimeDef ℓ u (E.st.e ι S) := by
    intro u w hwu hu hw' S S' h
    simp only
    rw [witt_subspace_eq_of_matrix_lem_106 ℓ hq hwu _ (hu S) (hw' S), witt_subspace_eq_of_matrix_lem_106 ℓ hq hwu _ (hu S') (hw' S')]
    exact MatrixLinearNs938.convex_measure_le_lem_2076 _ ((A.IsPolynomialRingsExistsPred102 ℓ).monotone (OrderHomClass.mono (E.st.e ι) h)) _
  have h_eq_hyp_2340 := hmono hst (h_witt_le_hyp a ha) (h_witt_le_hyp a' h_lt_hyp_2124)
  have h_eq_hyp_8958 := hmono primeSpectrumIdealPrimeDef (h_witt_le_hyp a' h_lt_hyp_2124) (h_witt_le_hyp a ha)
  set F : E.B.M.Sub ι → ℝ := fun S => (A.matrixMatrixPrimeDef ℓ t (E.st.e ι S)).toReal with hF
  set G : E.B.M.Sub ι → ℝ := fun S => (A.matrixMatrixPrimeDef ℓ s (E.st.e ι S)).toReal with hG
  have h_eq_hyp_1120 : Monotone F := fun S S' h => ENNReal.toReal_mono (h_step_hyp_42704 S') (h_eq_hyp_2340 h)
  have h_measurable_hyp_90 : Monotone G := fun S S' h => ENNReal.toReal_mono (h_step_hyp_40242 S') (h_eq_hyp_8958 h)
  have hc : 0 ≤ (padicValInt ℓ q : ℝ) * finrank ℚ 𝔽 := by positivity
  have hFG : ∀ S, F S + G S = (padicValInt ℓ q * finrank ℚ 𝔽) * val S := by
    intro S
    have h := congrArg ENNReal.toReal (hsum S)
    rw [ENNReal.toReal_add (h_step_hyp_40242 S) (h_step_hyp_42704 S), ENNReal.toReal_ofReal (mul_nonneg hc (ConvexMeasureNs826.matrix_le_lem_220 S))] at h
    rw [ConvexMeasureNs826.convex_measure_eq_lem_1920, ← h, hF, hG]
    ring
  have hlip := abs_le_of_mono_lem_6 h_eq_hyp_1120 h_measurable_hyp_90 hFG
  have h_step_hyp_38392 : ∀ S', E.B.ConvexMeasureNs104 S' → F S' = (padicValInt ℓ (Algebra.norm ℤ a) : ℝ) * val S' := by
    intro S' hS'
    rw [hF]
    simp only
    rw [hw A 𝔽 ω E ℓ ι S' a hS' ha, ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 S')),
      ConvexMeasureNs826.convex_measure_eq_lem_1920]
  have key := core_arithmetic_eq_lem_12112 hc (Nat.cast_nonneg _) hlip _ h_step_hyp_38392 (fun S ε hε => (IsCombinatoricsGraphIffPred16 A 𝔽 ω E).2.2 ι S ε hε) S
  rw [← ENNReal.ofReal_toReal (h_step_hyp_42704 S)]
  change ENNReal.ofReal (F S) = _
  rw [key, ConvexMeasureNs826.convex_measure_eq_lem_1920]

end Arithmetic2.AllDegreesForm
