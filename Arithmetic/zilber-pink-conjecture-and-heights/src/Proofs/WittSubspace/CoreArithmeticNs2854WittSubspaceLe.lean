module
public import Proofs.CoreArithmetic.CoreArithmeticNs2854MatrixLe128
public import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticLePart3
public import Proofs.CombinatoricsGraph.CoreArithmeticNs2854ProdMem210
import Proofs.MatrixLinear.MatrixLinearNs938MatrixLinearEqPart2
import Proofs.CoreArithmetic.ConvexMeasureNs998CoreArithmeticEqPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrix76

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026

variable {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

theorem witt_subspace_le_lem_310 {T : Closed2} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (j : Fin J) :
    (U.pow (Fin J)).tensorLiouvilleDef_10 (matrixDef_898 v P J N) ≤ U.tensorLiouvilleDef_10 (matrixDef_770 ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N) := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_6] at hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem]
  convert hx j using 1
  funext _
  simp [matrix_sum_iff_lem_12, matrixDef_770, matrixDef_898]

theorem witt_subspace_le_lem_1010 {T : Closed2} (U : T.Sub Unit) (v : ℤ) (P J N : ℕ) (A : T.Sub (Fin N))
    (h : ∀ j : Fin J, A ≤ U.tensorLiouvilleDef_10 (matrixDef_770 ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) N)) :
    A ≤ (U.pow (Fin J)).tensorLiouvilleDef_10 (matrixDef_898 v P J N) := by
  rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
  intro x hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem, CoreArithmeticNs170.Sub.submodule_iff_lem_6]
  intro j
  have hj := (CoreArithmeticNs170.Sub.convex_measure_iff_lem.mp (h j)) hx
  rw [CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem] at hj
  convert hj using 1
  funext _
  simp [matrix_sum_iff_lem_12, matrixDef_770, matrixDef_898]

theorem sum_le_lem_1258 {T : Closed2} {ι K : Type} [Fintype ι] (A : T.Sub ι) (B : K → T.Sub ι) (s : Finset K) :
    T.rel A (s.inf B) ≤ ∑ j ∈ s, T.rel A (B j) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · rw [Finset.inf_empty, Finset.sum_empty, ← T.prop_fld_2318 A ⊤, inf_top_eq, PlacedTensorLiouville.MatrixLinearNs938.matrix_linear_eq_zero_lem_1078]
  · intro j s hj ih
    rw [Finset.inf_insert, Finset.sum_insert hj]
    calc T.rel A (B j ⊓ s.inf B) ≤ T.rel A (A ⊓ B j) + T.rel (A ⊓ B j) (B j ⊓ s.inf B) :=
          PlacedTensorLiouville.MatrixLinearNs938.convex_measure_le_lem_2974 _ _ _ _
      _ ≤ T.rel A (B j) + T.rel A (s.inf B) := by
          gcongr
          · rw [T.prop_fld_2318]
          · have h := PlacedTensorLiouville.MatrixLinearNs938.convex_measure_le_lem_3536 _ A (s.inf B) (B j)
            rwa [inf_comm (s.inf B)] at h
      _ ≤ T.rel A (B j) + ∑ i ∈ s, T.rel A (B i) := by gcongr

theorem convex_measure_le_lem_842 {T : Closed2} {ι : Type} [Fintype ι] {n : T.Sub Unit} (hn : n ∈ T.L Unit)
    (e : Matrix Unit ι ℤ) {Γ Γ' : T.Sub ι} (h_step_hyp_63162 : Γ' ≤ Γ) {s : ℝ} (hs : 0 ≤ s)
    (he : Γ' ≤ (T.tensorPower s n).tensorLiouvilleDef_10 e) :
    T.rel (Γ.map e) (T.tensorPower s n) + T.rel Γ' ((T.tensorPower (2 * s) n).tensorLiouvilleDef_10 e) ≤ T.rel (Γ.map e) (T.tensorPower (2 * s) n) := by
  have prop_fld_2238 : n ∈ T.C Unit := T.prop_fld_1106 Unit hn
  have hle : T.tensorPower (2 * s) n ≤ T.tensorPower s n := Closed2.convex_measure_le_lem_3892 (by linarith) prop_fld_2238
  have matrix_linear_le_lem_250 := T.rel_add (A := Γ.map e) (B := Γ.map e ⊓ T.tensorPower s n) (C := Γ.map e ⊓ T.tensorPower (2 * s) n)
    (inf_le_inf_left _ hle) inf_le_left
  have linear_recurrence_eq_lem_486 : T.rel (Γ.map e ⊓ T.tensorPower s n) (Γ.map e ⊓ T.tensorPower (2 * s) n) =
      T.rel (Γ.map e ⊓ T.tensorPower s n) (T.tensorPower (2 * s) n) := by
    rw [← T.prop_fld_2318 (Γ.map e ⊓ T.tensorPower s n) (T.tensorPower (2 * s) n), inf_assoc, inf_eq_right.2 hle]
  rw [T.prop_fld_2318, T.prop_fld_2318, linear_recurrence_eq_lem_486] at matrix_linear_le_lem_250
  rw [matrix_linear_le_lem_250, ← PlacedTensorLiouville.MatrixLinearNs938.matrix_linear_eq_of_matrix_lem_10]
  gcongr
  exact PlacedTensorLiouville.MatrixLinearNs938.convex_measure_le_lem_2076 _ (le_inf (CoreArithmeticNs170.Sub.matrix_le_lem_6 e h_step_hyp_63162) (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 he)) _

theorem witt_subspace_le_of_padic_val_prime_lem_2 {P : ℕ} (hP : P.Prime) (h_le_hyp_8720 : T.MatrixLinearNs P) (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o) (G : MatrixLinearNs130 M) (v : ℤ) (J k : ℕ) {s : ℝ}
    (hw : (padicValNat P (coreArithmeticDef_422 P J) : ℝ) ≤ s) :
    ∑ j : Fin J, (tau_2 b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - tau_2 b n E G (k + J) (v + P * (j : ℕ)) s) ≤
      s * G.dg := by
  classical
  have hw0 : (0 : ℝ) ≤ (padicValNat P (coreArithmeticDef_422 P J) : ℝ) := Nat.cast_nonneg _
  have hs : 0 ≤ s := hw0.trans hw
  have prop_fld_2238 : n ∈ T.C Unit := T.prop_fld_1106 Unit hn
  have h_step_hyp_34772 : n.pow (Fin J) ∈ T.C (Fin J) := Closed2.witt_subspace_mem_of_witt_lem prop_fld_2238
  have h_step_hyp_25698 : n.pow (Fin J) ∈ T.L (Fin J) := Closed2.convex_measure_mem_lem_88 hn
  set Γ := core_arithmetic_prop_lem_2 b n E (G.S (k + J)) with h_step_hyp_14846
  have hΓ : Γ ∈ T.C (Fin (k + J)) := mono_mem_lem_10 b hn _
  have h_ne_hyp_140 : Γ ≤ n.pow (Fin (k + J)) := inf_le_left
  set V := matrixDef_898 v P J J with h_step_hyp_56340
  set IsDegAbsExistsPred := matrixCoeffDef_14 (prodZmodDef_2 v P J) J (k + J) with h_step_hyp_32602
  have h_step_hyp_61088 : matrixDef_898 v P J (k + J) = V * IsDegAbsExistsPred := core_arithmetic_eq_lem_21852 v P J k
  set Ps := T.tensorPower s (n.pow (Fin J)) with h_step_hyp_74
  set BinaryPolynomial := T.tensorPower (2 * s) (n.pow (Fin J)) with h_step_hyp_32084
  have h_mem_hyp_2524 : Ps ∈ T.C (Fin J) := T.submodule_lt_lem_10 _ _ h_step_hyp_34772
  have h_mem_hyp_2366 : BinaryPolynomial ∈ T.C (Fin J) := T.submodule_lt_lem_10 _ _ h_step_hyp_34772
  have h_step_hyp_36476 : Ps = (T.tensorPower s n).pow (Fin J) := Closed2.convex_measure_eq_lem_7308 s prop_fld_2238
  have h_le_hyp_4614 : BinaryPolynomial = (T.tensorPower (2 * s) n).pow (Fin J) := Closed2.convex_measure_eq_lem_7308 (2 * s) prop_fld_2238
  set Γ' := Γ ⊓ Ps.tensorLiouvilleDef_10 (matrixDef_898 v P J (k + J)) with h_step_hyp_29612
  set R := Γ.map IsDegAbsExistsPred with h_eq_hyp_7114
  have hR : R ∈ T.C (Fin J) := T.matrix_mem_fld_2 IsDegAbsExistsPred Γ hΓ
  have h_le_hyp_3060 : R ≤ n.pow (Fin J) := (CoreArithmeticNs170.Sub.matrix_le_lem_6 IsDegAbsExistsPred h_ne_hyp_140).trans (CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 IsDegAbsExistsPred n)
  set B := n.pow (Fin J) ⊓ Ps.tensorLiouvilleDef_10 V with h_step_hyp_21066
  have hB : B ∈ T.C (Fin J) := T.convex_measure_prop_of_matrix_lem_4 V _ h_step_hyp_34772 Ps h_mem_hyp_2524
  have h_le_hyp_8554 : R ⊓ B ∈ T.C (Fin J) := (T.C (Fin J)).inf_mem hR hB
  have h_le_hyp_7504 : Ps ≤ B := le_inf (T.polynomial_rings_le_lem_388 s hs _ h_step_hyp_34772)
    (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (by rw [h_step_hyp_36476]; exact CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 V _))
  have hfin : T.rel (R ⊓ n.pow (Fin J)) B ≠ ⊤ := by
    refine ne_top_of_le_ne_top (PlacedTensorLiouville.ConvexMeasureNs998.core_arithmetic_ne_of_matrix_lem h_step_hyp_34772 (Closed2.tendsto_mem_lem_8 s h_step_hyp_25698)) ?_
    exact PlacedTensorLiouville.MatrixLinearNs938.core_arithmetic_le_lem_42 _ inf_le_right h_le_hyp_7504
  set X := (R ⊓ B) ⊓ BinaryPolynomial.tensorLiouvilleDef_10 V with h_step_hyp_53260
  have hXC : X ∈ T.C (Fin J) := T.convex_measure_prop_of_matrix_lem_4 V _ h_le_hyp_8554 BinaryPolynomial h_mem_hyp_2366
  have h_le_hyp_13820 : X ≤ Ps := by
    obtain ⟨L, hL⟩ := matrix_eq_lem_930 v hP.pos J
    have hc : ((coreArithmeticDef_422 P J : ℕ) : ℤ) ≠ 0 := by
      rw [Nat.cast_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ hP.ne_zero) (Nat.factorial_ne_zero _)
    have h1 : X.map (((coreArithmeticDef_422 P J : ℕ) : ℤ) • (1 : Matrix (Fin J) (Fin J) ℤ)) ≤ BinaryPolynomial := by
      rw [← hL, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
      refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 L (CoreArithmeticNs170.Sub.matrix_iff_lem_18.2 inf_le_right)).trans ?_
      rw [h_le_hyp_4614]
      exact CoreArithmeticNs170.Sub.sum_le_of_matrix_lem_28 L _
    rw [h_le_hyp_8720 X hXC _ hc] at h1
    have core_arithmetic_eq_lem_15176 : padicValInt P ((coreArithmeticDef_422 P J : ℕ) : ℤ) = padicValNat P (coreArithmeticDef_422 P J) :=
      padicValInt.of_nat
    rw [core_arithmetic_eq_lem_15176] at h1
    have e2 : BinaryPolynomial = T.tensorPower (padicValNat P (coreArithmeticDef_422 P J) : ℝ)
        (T.tensorPower (2 * s - padicValNat P (coreArithmeticDef_422 P J)) (n.pow (Fin J))) := by
      rw [h_step_hyp_32084, ← Closed2.core_arithmetic_eq_lem_15122 _ _ h_step_hyp_34772]
      congr 1
      ring
    rw [e2, Closed2.submodule_abs_le_lem_32 _ hXC (T.submodule_lt_lem_10 _ _ h_step_hyp_34772)] at h1
    exact h1.trans (Closed2.convex_measure_le_lem_3892 (by linarith) h_step_hyp_34772)
  set ev : Fin J → Matrix Unit (Fin (k + J)) ℤ := fun j => matrixDef_770 ((v + (P : ℤ) * (j : ℕ), 1) : ℤ × ℤ) (k + J)
    with h_step_hyp_18638
  have hsum : T.rel R Ps ≤ ∑ j : Fin J, T.rel Γ' ((T.tensorPower (2 * s) n).tensorLiouvilleDef_10 (ev j)) := by
    have mvpoly_poly_coeff_eq_lem_106 : Γ'.map IsDegAbsExistsPred = R ⊓ B := by
      rw [h_step_hyp_29612, h_step_hyp_61088, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, CoreArithmeticNs170.Sub.submodule_matrix_eq_lem_14, h_step_hyp_21066, ← inf_assoc, inf_eq_left.2 h_le_hyp_3060]
    have h_step_hyp_62350 : T.tensorPower s B = Ps ⊓ BinaryPolynomial.tensorLiouvilleDef_10 V := by
      rw [h_step_hyp_21066, Closed2.convex_measure_eq_of_matrix_lem_60 s V h_step_hyp_34772 h_mem_hyp_2524, h_step_hyp_74, h_step_hyp_32084, ← Closed2.core_arithmetic_eq_lem_15122 _ _ h_step_hyp_34772, two_mul]
    calc T.rel R Ps = T.rel (R ⊓ n.pow (Fin J)) (T.tensorPower s (n.pow (Fin J))) := by rw [inf_eq_left.2 h_le_hyp_3060]
      _ ≤ T.rel (R ⊓ B) (T.tensorPower s B) := core_arithmetic_le_lem_4882 hR hB h_step_hyp_34772 inf_le_left hfin    hs
      _ = T.rel (R ⊓ B) (BinaryPolynomial.tensorLiouvilleDef_10 V) := by
          refine PlacedTensorLiouville.MatrixLinearNs938.matrix_linear_le_lem_34 _ ?_
          rw [h_step_hyp_62350]
          exact le_antisymm (le_inf inf_le_left (inf_le_right.trans inf_le_right))
            (le_inf inf_le_left (le_inf h_le_hyp_13820 inf_le_right))
      _ = T.rel Γ' ((BinaryPolynomial.tensorLiouvilleDef_10 V).tensorLiouvilleDef_10 IsDegAbsExistsPred) := by rw [← mvpoly_poly_coeff_eq_lem_106, PlacedTensorLiouville.MatrixLinearNs938.matrix_linear_eq_of_matrix_lem_10]
      _ = T.rel Γ' (BinaryPolynomial.tensorLiouvilleDef_10 (matrixDef_898 v P J (k + J))) := by rw [CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, h_step_hyp_61088]
      _ ≤ T.rel Γ' (Finset.univ.inf fun j => (T.tensorPower (2 * s) n).tensorLiouvilleDef_10 (ev j)) := by
          refine PlacedTensorLiouville.MatrixLinearNs938.convex_measure_le_lem_3936 _ _ ?_
          rw [h_le_hyp_4614]
          exact witt_subspace_le_lem_1010 _ v P J (k + J) _ (fun j => Finset.inf_le (Finset.mem_univ   j))
      _ ≤ ∑ j : Fin J, T.rel Γ' ((T.tensorPower (2 * s) n).tensorLiouvilleDef_10 (ev j)) := sum_le_lem_1258 _ _ _
  have core_arithmetic_exists_lem_630 : ∀ j : Fin J, T.rel (Γ.map (ev j)) (T.tensorPower s n) + T.rel Γ' ((T.tensorPower (2 * s) n).tensorLiouvilleDef_10 (ev j)) ≤
      T.rel (Γ.map (ev j)) (T.tensorPower (2 * s) n) := fun j =>
    convex_measure_le_lem_842 hn (ev j) inf_le_left hs
      (inf_le_right.trans (by rw [h_step_hyp_36476]; exact witt_subspace_le_lem_310 _ v P J (k + J) j))
  have h_step_hyp_49754 : ∀ j : Fin J, ∀ t : ℝ, T.rel (Γ.map (ev j)) (T.tensorPower t n) ≠ ⊤ := fun j t =>
    PlacedTensorLiouville.ConvexMeasureNs998.core_arithmetic_ne_of_matrix_lem (T.matrix_mem_fld_2 _ _ hΓ) (Closed2.tendsto_mem_lem_8 t hn)
  have h_eq_hyp_8842 : ∀ j : Fin J, T.rel Γ' ((T.tensorPower (2 * s) n).tensorLiouvilleDef_10 (ev j)) ≠ ⊤ := fun j =>
    ne_top_of_le_ne_top (h_step_hyp_49754 j (2 * s)) (le_trans le_add_self (core_arithmetic_exists_lem_630 j))
  have h_eq_hyp_6764 : ∀ j : Fin J, (T.rel (Γ.map (ev j)) (T.tensorPower s n)).toReal +
      (T.rel Γ' ((T.tensorPower (2 * s) n).tensorLiouvilleDef_10 (ev j))).toReal ≤ (T.rel (Γ.map (ev j)) (T.tensorPower (2 * s) n)).toReal := by
    intro j
    rw [← ENNReal.toReal_add (h_step_hyp_49754 j s) (h_eq_hyp_8842 j)]
    exact ENNReal.toReal_mono (h_step_hyp_49754 j _) (core_arithmetic_exists_lem_630 j)
  have h_sum_mem_hyp_98 : (T.rel R Ps).toReal ≤ ∑ j : Fin J, (T.rel Γ' ((T.tensorPower (2 * s) n).tensorLiouvilleDef_10 (ev j))).toReal := by
    rw [← ENNReal.toReal_sum (fun j _ => h_eq_hyp_8842 j)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun j _ => h_eq_hyp_8842 j)) hsum
  have h_eq_hyp_310 := core_arithmetic_le_lem_4878 b hE hn hon h_le_hyp_6690 G v hP.pos J k hs
  have matrix_linear_exists_lem_288 : ∀ j : Fin J, tau_2 b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - tau_2 b n E G (k + J) (v + P * (j : ℕ)) s ≤
      s * G.rk - (T.rel Γ' ((T.tensorPower (2 * s) n).tensorLiouvilleDef_10 (ev j))).toReal := by
    intro j
    have h := h_eq_hyp_6764 j
    simp only [tau_2, lam]
    rw [← h_step_hyp_14846]
    change _ - (T.rel (Γ.map (ev j)) (T.tensorPower (2 * s) n)).toReal - (s * G.rk - (T.rel (Γ.map (ev j)) (T.tensorPower s n)).toReal) ≤ _
    linarith
  calc ∑ j : Fin J, (tau_2 b n E G (k + J) (v + P * (j : ℕ)) (2 * s) - tau_2 b n E G (k + J) (v + P * (j : ℕ)) s)
      ≤ ∑ j : Fin J, (s * G.rk - (T.rel Γ' ((T.tensorPower (2 * s) n).tensorLiouvilleDef_10 (ev j))).toReal) := Finset.sum_le_sum fun j _ => matrix_linear_exists_lem_288 j
    _ = J * (s * G.rk) - ∑ j : Fin J, (T.rel Γ' ((T.tensorPower (2 * s) n).tensorLiouvilleDef_10 (ev j))).toReal := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ s * G.dg := by
        have : s * (J * G.rk - G.dg) ≤ (T.rel R Ps).toReal := h_eq_hyp_310
        nlinarith

end AnalyticZeroFree.Field.CoreArithmeticNs2854
