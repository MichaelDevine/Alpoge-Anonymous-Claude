module
public import Proofs.CoreArithmetic.CoreArithmeticNs2854MonoMem10
public import Proofs.MatrixLinear.CoreArithmeticNs2854MatrixLinearEq
public import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticEqPart9
public import Proofs.CoreArithmetic.CoreArithmeticNs2854CoeffSumMem
import Proofs.CoreArithmetic.ConvexMeasureNs998CoreArithmeticEqPart2
import Proofs.CoreArithmetic.PlacedTensorLiouvilleMatrixLinearEqPart3

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026

variable {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T) {n : T.Sub Unit} {E : ℝ}
  {ι κ : Type} [Fintype ι] [Fintype κ]

namespace CoreArithmeticNs3414

theorem core_arithmetic_le_lem_1096 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T) {n : T.Sub Unit}
    {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hon : T.o ≤ n) (S : M.Sub ι) : b.IsPolynomialRingsExistsPred102 S ≤ core_arithmetic_prop_lem_2 b n E S := by
  have hB := (b.pure S).1
  refine le_inf (hB.2.1.trans (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 hon)) ?_
  have h := Closed2.convex_measure_le_lem_3892 (show -E ≤ 0 by linarith) hB.1
  rwa [Closed2.convex_measure_mem_lem_46 hB.1] at h

theorem core_arithmetic_le_lem_4404 {T : Closed2} {E : ℝ} (hE : 0 ≤ E) : T.o ≤ T.tensorPower (-E) T.o := by
  have h_step_hyp_12022 : T.o ∈ T.C Unit := T.prop_fld_1106 Unit PlacedTensorLiouville.ConvexMeasureNs998.core_arithmetic_le_lem_4830
  have h := Closed2.convex_measure_le_lem_3892 (show -E ≤ 0 by linarith) h_step_hyp_12022
  rwa [Closed2.convex_measure_mem_lem_46 h_step_hyp_12022] at h

theorem core_arithmetic_le_lem_4352 {T : Closed2} {n : T.Sub Unit} {E : ℝ} (prop_fld_2238 : n ∈ T.C Unit) (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o) :
    T.tensorPower E n ≤ T.o := by
  have h_step_hyp_12022 : T.o ∈ T.C Unit := T.prop_fld_1106 Unit PlacedTensorLiouville.ConvexMeasureNs998.core_arithmetic_le_lem_4830
  have h := (Closed2.submodule_abs_le_lem_32 E prop_fld_2238 (T.submodule_lt_lem_10 _ _ h_step_hyp_12022)).2 h_le_hyp_6690
  rwa [← Closed2.core_arithmetic_eq_lem_15122 _ _ h_step_hyp_12022, add_neg_cancel, Closed2.convex_measure_mem_lem_46 h_step_hyp_12022] at h

theorem tensor_liouville_le_lem_94 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T) (n : T.Sub Unit)
    (E : ℝ) {ι : Type} [Fintype ι] {S S' : M.Sub ι} (h : S ≤ S') : core_arithmetic_prop_lem_2 b n E S ≤ core_arithmetic_prop_lem_2 b n E S' :=
  inf_le_inf_left _ ((Closed2.submodule_abs_le_lem_32 (-E) (b.pure S).1.1 (b.pure S').1.1).2 (b.IsPolynomialRingsExistsPred102.monotone h))

theorem core_arithmetic_le_lem_2310 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T)
    {n : T.Sub Unit} (E : ℝ) {ι : Type} [Fintype ι] (hon : T.o ≤ n) (S : M.Sub ι) :
    core_arithmetic_prop_lem_2 b T.o E S ≤ core_arithmetic_prop_lem_2 b n E S :=
  inf_le_inf_right _ (CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 hon)

theorem core_arithmetic_le_lem_3822 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o) (S : M.Sub ι) : T.tensorPower E (core_arithmetic_prop_lem_2 b n E S) ≤ core_arithmetic_prop_lem_2 b T.o E S := by
  have prop_fld_2238 : n ∈ T.C Unit := T.prop_fld_1106 Unit hn
  rw [← core_arithmetic_eq_lem_3640 b hE hn hon h_le_hyp_6690 S hE]
  refine le_inf (inf_le_right.trans ?_) (inf_le_left.trans inf_le_right)
  rw [Closed2.convex_measure_eq_lem_7308 _ prop_fld_2238]
  exact CoreArithmeticNs170.Sub.matrix_linear_le_lem_1692 (core_arithmetic_le_lem_4352 prop_fld_2238 h_le_hyp_6690)

theorem core_arithmetic_eq_lem_9778 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o) (S : M.Sub ι) {t : ℝ} (ht : 0 ≤ t) :
    T.rel (core_arithmetic_prop_lem_2 b n E S) (T.tensorPower t (core_arithmetic_prop_lem_2 b n E S)) = ENNReal.ofReal (t * ConvexMeasureNs826.matrixLinearDef_900 S) := by
  rw [← core_arithmetic_eq_lem_24202 b hE hn hon h_le_hyp_6690 S ht]
  apply CoreArithmeticNs3730.matrix_linear_le_lem_34
  rw [core_arithmetic_eq_lem_3640 b hE hn hon h_le_hyp_6690 S ht, inf_eq_right.2 (T.polynomial_rings_le_lem_388 t ht _ (mono_mem_lem_10 b hn S))]

theorem core_arithmetic_ne_lem_78 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T)
    {n : T.Sub Unit} {E : ℝ} {ι : Type} [Fintype ι] (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n)
    (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o) (S : M.Sub ι) : T.rel (core_arithmetic_prop_lem_2 b n E S) (core_arithmetic_prop_lem_2 b T.o E S) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [core_arithmetic_eq_lem_9778 b hE hn hon h_le_hyp_6690 S hE]; exact ENNReal.ofReal_ne_top)
    (CoreArithmeticNs3730.convex_measure_le_lem_3936 _ _ (core_arithmetic_le_lem_3822 b hE hn hon h_le_hyp_6690 S))

theorem matrix_eq_lem_1452 (u : ℤ) (N : ℕ) : ∃ s : Matrix (Fin N) (Fin (N + 1)) ℤ, s * matrixDef_328 (1 : ℤ) (-u) N = 1 := by
  refine ⟨matrixCoeffDef_20 (prodZmodDef_2 u 1 1) N (N + 1), ?_⟩
  have h := (core_arithmetic_eq_zero_lem_732 u 1 1 N).2.2.1
  have hq : matrixCoeffDef_6 (prodZmodDef_2 u 1 1) N (N + 1) = matrixDef_328 (1 : ℤ) (-u) N := by
    have hp : prodZmodDef_2 u 1 1 = Polynomial.X - Polynomial.C u := by simp [prodZmodDef_2]
    ext r i
    rw [hp]
    simp only [matrixCoeffDef_6, matrixDef_328, sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, ← pow_succ',
      Polynomial.coeff_X_pow]
    split_ifs <;> simp_all
  rw [hq] at h
  exact h

theorem core_arithmetic_eq_lem_19870 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o)
    (G : MatrixLinearNs130 M) (N : ℕ) (u : ℤ) :
    core_arithmetic_prop_lem_2 b n E (G.S (N + 1)) ⊓ (⊥ : T.Sub Unit).tensorLiouvilleDef_10 (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) =
      (core_arithmetic_prop_lem_2 b n E (G.S N)).map (matrixDef_328 (1 : ℤ) (-u) N) := by
  obtain ⟨s, hs⟩ := matrix_eq_lem_1452 u N
  rw [matrix_linear_eq_of_matrix_lem_784 b hE hn, G.tensor_liouville_eventually_lem_86 N u, matrix_linear_eq_of_matrix_lem_234 b hE hn hon h_le_hyp_6690 _ s hs]

theorem core_arithmetic_eq_lem_25212 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o)
    (G : MatrixLinearNs130 M) (N : ℕ) (u : ℤ) :
    T.rel (core_arithmetic_prop_lem_2 b n E (G.S (N + 1))) (core_arithmetic_prop_lem_2 b T.o E (G.S (N + 1))) =
      T.rel ((core_arithmetic_prop_lem_2 b n E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)))
          ((core_arithmetic_prop_lem_2 b T.o E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1))) +
        T.rel (core_arithmetic_prop_lem_2 b n E (G.S N)) (core_arithmetic_prop_lem_2 b T.o E (G.S N)) := by
  obtain ⟨s, hs⟩ := matrix_eq_lem_1452 u N
  rw [core_arithmetic_eq_of_matrix_lem_782 (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) (core_arithmetic_le_lem_2310 b E hon _),
    core_arithmetic_eq_lem_19870 b hE hn hon h_le_hyp_6690 G N u,
    core_arithmetic_eq_lem_19870 b hE PlacedTensorLiouville.ConvexMeasureNs998.core_arithmetic_le_lem_4830 le_rfl (core_arithmetic_le_lem_4404 hE) G N u, core_arithmetic_eq_of_matrix_lem_112 _ s hs]

theorem core_arithmetic_eq_lem_18798 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o)
    (G : MatrixLinearNs130 M) (N : ℕ) (u : ℤ) :
    T.rel ((core_arithmetic_prop_lem_2 b n E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)))
        ((T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.S (N + 1)))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1))) +
      ENNReal.ofReal (E * ConvexMeasureNs826.matrixLinearDef_900 (G.S N)) = ENNReal.ofReal (E * ConvexMeasureNs826.matrixLinearDef_900 (G.S (N + 1))) := by
  obtain ⟨s, hs⟩ := matrix_eq_lem_1452 u N
  have hXC : core_arithmetic_prop_lem_2 b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := mono_mem_lem_10 b hn _
  have h_step_hyp_30284 : core_arithmetic_prop_lem_2 b n E (G.S N) ∈ T.C (Fin N) := mono_mem_lem_10 b hn _
  have h1 := core_arithmetic_eq_of_matrix_lem_782 (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) (T.polynomial_rings_le_lem_388 E hE _ hXC)
  have hk : T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.S (N + 1))) ⊓ (⊥ : T.Sub Unit).tensorLiouvilleDef_10 (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) =
      (T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.S N))).map (matrixDef_328 (1 : ℤ) (-u) N) := by
    rw [← Closed2.convex_measure_eq_of_matrix_lem_154 E _ h_step_hyp_30284, ← core_arithmetic_eq_lem_19870 b hE hn hon h_le_hyp_6690 G N u]
    have e := Closed2.convex_measure_eq_of_matrix_lem_60 E (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) hXC (T.bot_mem' Unit)
    rw [Closed2.convex_measure_mem_lem_446] at e
    exact e.symm
  rw [hk, core_arithmetic_eq_lem_19870 b hE hn hon h_le_hyp_6690 G N u, core_arithmetic_eq_of_matrix_lem_112 _ s hs, core_arithmetic_eq_lem_9778 b hE hn hon h_le_hyp_6690 _ hE,
    core_arithmetic_eq_lem_9778 b hE hn hon h_le_hyp_6690 _ hE] at h1
  exact h1.symm

theorem core_arithmetic_eq_lem_14646 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} {T : Closed2} (b : CoreArithmeticStruct330 M T)
    {n : T.Sub Unit} {E : ℝ} (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o)
    (G : MatrixLinearNs130 M) (N : ℕ) (u : ℤ) :
    T.rel (core_arithmetic_prop_lem_2 b n E (G.fib u))
        ((core_arithmetic_prop_lem_2 b n E (G.S N)).map (matrixDef_770 ((u, 1) : ℤ × ℤ) N) ⊔ T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.fib u))) +
      T.rel ((core_arithmetic_prop_lem_2 b n E (G.S N)).map (matrixDef_770 ((u, 1) : ℤ × ℤ) N)) (T.tensorPower E n) = ENNReal.ofReal (E * G.rk) := by
  have h_step_hyp_48318 : (core_arithmetic_prop_lem_2 b n E (G.S N)).map (matrixDef_770 ((u, 1) : ℤ × ℤ) N) ≤ core_arithmetic_prop_lem_2 b n E (G.fib u) :=
    (matrix_linear_le_of_matrix_lem_56 b hE hn _ _).trans (tensor_liouville_le_lem_94 b n E (G.card_norm_le_of_coeff_lem N u))
  have hXC : core_arithmetic_prop_lem_2 b n E (G.fib u) ∈ T.C Unit := mono_mem_lem_10 b hn _
  have hpX := T.polynomial_rings_le_lem_388 E hE _ hXC
  have e := T.rel_add (le_sup_right : T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.fib u)) ≤
    (core_arithmetic_prop_lem_2 b n E (G.S N)).map (matrixDef_770 ((u, 1) : ℤ × ℤ) N) ⊔ T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.fib u))) (sup_le h_step_hyp_48318 hpX)
  rw [core_arithmetic_eq_lem_9778 b hE hn hon h_le_hyp_6690 _ hE, G.convex_measure_ne_zero_lem_90, CoreArithmeticNs3730.matrix_linear_eq_lem_12718] at e
  rw [e]
  congr 1
  apply CoreArithmeticNs3730.matrix_linear_le_lem_34
  rw [← core_arithmetic_eq_lem_3640 b hE hn hon h_le_hyp_6690 _ hE, Closed2.matrix_mem_lem_262, ← inf_assoc, inf_eq_left.2 h_step_hyp_48318]

end CoreArithmeticNs3414

open CoreArithmeticNs3414 in
theorem supp_sum_mem_lem_38 (hE : 0 ≤ E) (hn : n ∈ T.L Unit) (hon : T.o ≤ n) (h_le_hyp_6690 : n ≤ T.tensorPower (-E) T.o) (G : MatrixLinearNs130 M) (N : ℕ) (u : ℤ) :
    coreArithmeticDef_2892 b n E (G.S (N + 1)) - coreArithmeticDef_2892 b n E (G.S N) - tau_2 b T.o E G (N + 1) u E ≤
        T.convexMeasureDef_562 (b.IsPolynomialRingsExistsPred102 (G.fib u)) n ∧
      T.convexMeasureDef_562 (b.IsPolynomialRingsExistsPred102 (G.fib u)) n ≤
        coreArithmeticDef_2892 b n E (G.S (N + 1)) - coreArithmeticDef_2892 b n E (G.S N) + tau_2 b n E G (N + 1) u E := by
  classical
  have h_finrank_le_hyp_98 : T.o ∈ T.L Unit := PlacedTensorLiouville.ConvexMeasureNs998.core_arithmetic_le_lem_4830
  have h_step_hyp_33364 : T.o ≤ T.tensorPower (-E) T.o := core_arithmetic_le_lem_4404 hE
  have hrk : 0 ≤ G.rk := by rw [← G.convex_measure_ne_zero_lem_90 u]; unfold ConvexMeasureNs826.matrixLinearDef_900; exact ENNReal.toReal_nonneg
  have h_step_hyp_59776 : 0 ≤ E * G.rk := mul_nonneg hE hrk
  have h_step_hyp_40868 : T.convexMeasureDef_562 (b.IsPolynomialRingsExistsPred102 (G.fib u)) n =
      (T.rel (core_arithmetic_prop_lem_2 b n E (G.fib u)) (core_arithmetic_prop_lem_2 b T.o E (G.fib u))).toReal := by
    have h0 := convex_measure_eq_lem_2918 b hE h_finrank_le_hyp_98 le_rfl h_step_hyp_33364 (G.fib u)
    rw [Closed2.convex_measure_eq_zero_lem_446 (b.pure _).1] at h0
    have hz : T.rel (core_arithmetic_prop_lem_2 b T.o E (G.fib u)) (b.IsPolynomialRingsExistsPred102 (G.fib u)) = 0 := by
      rcases (ENNReal.toReal_eq_zero_iff _).1 h0.2.symm with h | h
      · exact h
      · exact absurd h h0.1
    have hY : core_arithmetic_prop_lem_2 b T.o E (G.fib u) = b.IsPolynomialRingsExistsPred102 (G.fib u) := le_antisymm (T.strict hz) (core_arithmetic_le_lem_1096 b hE le_rfl _)
    rw [(convex_measure_eq_lem_2918 b hE hn hon h_le_hyp_6690 (G.fib u)).2, hY]
  have hXC : core_arithmetic_prop_lem_2 b n E (G.fib u) ∈ T.C Unit := mono_mem_lem_10 b hn _
  have h_le_hyp_4622 : core_arithmetic_prop_lem_2 b T.o E (G.fib u) ∈ T.C Unit := mono_mem_lem_10 b h_finrank_le_hyp_98 _
  have h_step_hyp_6150 : core_arithmetic_prop_lem_2 b n E (G.S (N + 1)) ∈ T.C (Fin (N + 1)) := mono_mem_lem_10 b hn _
  have h_card_le_hyp_426 : (core_arithmetic_prop_lem_2 b n E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) ∈ T.C Unit :=
    T.matrix_mem_fld_2 _ _ h_step_hyp_6150
  have h_step_hyp_52302 : T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.fib u)) ≤ core_arithmetic_prop_lem_2 b T.o E (G.fib u) := core_arithmetic_le_lem_3822 b hE hn hon h_le_hyp_6690 _
  have hYX : core_arithmetic_prop_lem_2 b T.o E (G.fib u) ≤ core_arithmetic_prop_lem_2 b n E (G.fib u) := core_arithmetic_le_lem_2310 b E hon _
  have h_le_hyp_6624 : (core_arithmetic_prop_lem_2 b n E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) ≤ core_arithmetic_prop_lem_2 b n E (G.fib u) :=
    (matrix_linear_le_of_matrix_lem_56 b hE hn _ _).trans (tensor_liouville_le_lem_94 b n E (G.card_norm_le_of_coeff_lem (N + 1) u))
  have h_le_hyp_3014 : (core_arithmetic_prop_lem_2 b T.o E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) ≤ core_arithmetic_prop_lem_2 b T.o E (G.fib u) :=
    (matrix_linear_le_of_matrix_lem_56 b hE h_finrank_le_hyp_98 _ _).trans (tensor_liouville_le_lem_94 b T.o E (G.card_norm_le_of_coeff_lem (N + 1) u))
  have h_le_hyp_12608 : (core_arithmetic_prop_lem_2 b T.o E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (core_arithmetic_prop_lem_2 b n E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) :=
    CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (core_arithmetic_le_lem_2310 b E hon _)
  have h_step_hyp_40280 : (T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.S (N + 1)))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      (core_arithmetic_prop_lem_2 b T.o E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) :=
    CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (core_arithmetic_le_lem_3822 b hE hn hon h_le_hyp_6690 _)
  have h_step_hyp_7438 : (T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.S (N + 1)))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) ≤
      T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.fib u)) := by
    rw [← Closed2.convex_measure_eq_of_matrix_lem_154 E _ h_step_hyp_6150]
    exact (Closed2.submodule_abs_le_lem_32 E h_card_le_hyp_426 hXC).2 h_le_hyp_6624
  have h_step_hyp_47276 : T.tensorPower E (core_arithmetic_prop_lem_2 b T.o E (G.fib u)) ≤ T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.fib u)) :=
    (Closed2.submodule_abs_le_lem_32 E h_le_hyp_4622 hXC).2 hYX
  have MatrixLinearNs1124 := core_arithmetic_eq_lem_25212 b hE hn hon h_le_hyp_6690 G N u
  have val_fld_2760 := core_arithmetic_ne_lem_78 b hE hn hon h_le_hyp_6690 (G.S (N + 1))
  have h_eq_hyp_8468 := core_arithmetic_ne_lem_78 b hE hn hon h_le_hyp_6690 (G.S N)
  rw [MatrixLinearNs1124] at val_fld_2760
  have hg := (ENNReal.add_ne_top.1 val_fld_2760).1
  have h_le_hyp_10430 : coreArithmeticDef_2892 b n E (G.S (N + 1)) - coreArithmeticDef_2892 b n E (G.S N) =
      (T.rel ((core_arithmetic_prop_lem_2 b n E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)))
        ((core_arithmetic_prop_lem_2 b T.o E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)))).toReal := by
    unfold coreArithmeticDef_2892
    rw [MatrixLinearNs1124, ENNReal.toReal_add hg h_eq_hyp_8468]
    ring
  have PolynomialRingsNs2176 := core_arithmetic_eq_lem_14646 b hE hn hon h_le_hyp_6690 G (N + 1) u
  have MatrixLinearNs1284 := core_arithmetic_eq_lem_14646 b hE h_finrank_le_hyp_98 le_rfl h_step_hyp_33364 G (N + 1) u
  have h3 := ENNReal.add_ne_top.1 (PolynomialRingsNs2176 ▸ ENNReal.ofReal_ne_top)
  have h4 := ENNReal.add_ne_top.1 (MatrixLinearNs1284 ▸ ENNReal.ofReal_ne_top)
  have matrix_linear_le_lem_238 := congrArg ENNReal.toReal PolynomialRingsNs2176
  rw [ENNReal.toReal_add h3.1 h3.2, ENNReal.toReal_ofReal h_step_hyp_59776] at matrix_linear_le_lem_238
  have matrix_linear_le_lem_1950 := congrArg ENNReal.toReal MatrixLinearNs1284
  rw [ENNReal.toReal_add h4.1 h4.2, ENNReal.toReal_ofReal h_step_hyp_59776] at matrix_linear_le_lem_1950
  have h_step_hyp_31376 : tau_2 b n E G (N + 1) u E = E * G.rk -
      (T.rel ((core_arithmetic_prop_lem_2 b n E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1))) (T.tensorPower E n)).toReal := rfl
  have h_step_hyp_5956 : tau_2 b T.o E G (N + 1) u E = E * G.rk -
      (T.rel ((core_arithmetic_prop_lem_2 b T.o E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1))) (T.tensorPower E T.o)).toReal := rfl
  have PolynomialRingsNs692 : T.rel (core_arithmetic_prop_lem_2 b n E (G.fib u)) (core_arithmetic_prop_lem_2 b T.o E (G.fib u)) ≤
      T.rel (core_arithmetic_prop_lem_2 b n E (G.fib u))
          ((core_arithmetic_prop_lem_2 b n E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.fib u))) +
        T.rel ((core_arithmetic_prop_lem_2 b n E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)))
          ((core_arithmetic_prop_lem_2 b T.o E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((core_arithmetic_prop_lem_2 b n E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            core_arithmetic_prop_lem_2 b T.o E (G.fib u)) (core_arithmetic_prop_lem_2 b T.o E (G.fib u)) :=
          CoreArithmeticNs3730.convex_measure_le_lem_2076 _ (sup_le_sup_left h_step_hyp_52302 _) _
      _ = _ := CoreArithmeticNs3730.matrix_linear_eq_lem_12718 _ _ _
      _ ≤ _ := CoreArithmeticNs3730.convex_measure_le_lem_3936 _ _ h_le_hyp_3014
  have val_fld_864 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h3.1, hg⟩) PolynomialRingsNs692
  rw [ENNReal.toReal_add h3.1 hg] at val_fld_864
  have PolynomialRingsNs1472 := T.rel_add h_step_hyp_52302 hYX
  rw [core_arithmetic_eq_lem_9778 b hE hn hon h_le_hyp_6690 _ hE, G.convex_measure_ne_zero_lem_90] at PolynomialRingsNs1472
  have core_arithmetic_eq_lem_23628 := ENNReal.add_ne_top.1 (PolynomialRingsNs1472 ▸ ENNReal.ofReal_ne_top)
  have prop_fld_2136 := congrArg ENNReal.toReal PolynomialRingsNs1472
  rw [ENNReal.toReal_add core_arithmetic_eq_lem_23628.1 core_arithmetic_eq_lem_23628.2, ENNReal.toReal_ofReal h_step_hyp_59776] at prop_fld_2136
  have CoreArithmeticNs3812 := core_arithmetic_eq_lem_18798 b hE hn hon h_le_hyp_6690 G N u
  have h_step_hyp_48100 := ENNReal.add_ne_top.1 (CoreArithmeticNs3812 ▸ ENNReal.ofReal_ne_top)
  have h_step_hyp_29400 := congrArg ENNReal.toReal CoreArithmeticNs3812
  rw [ENNReal.toReal_add h_step_hyp_48100.1 h_step_hyp_48100.2, ENNReal.toReal_ofReal (mul_nonneg hE (by unfold ConvexMeasureNs826.matrixLinearDef_900; exact ENNReal.toReal_nonneg)),
    ENNReal.toReal_ofReal (mul_nonneg hE (by unfold ConvexMeasureNs826.matrixLinearDef_900; exact ENNReal.toReal_nonneg))] at h_step_hyp_29400
  have PolynomialRingsNs1252 := T.rel_add h_step_hyp_40280 h_le_hyp_12608
  have h_eq_hyp_32 := ENNReal.add_ne_top.1 (PolynomialRingsNs1252 ▸ h_step_hyp_48100.1)
  have h_step_hyp_53632 := congrArg ENNReal.toReal PolynomialRingsNs1252
  rw [ENNReal.toReal_add h_eq_hyp_32.1 h_eq_hyp_32.2] at h_step_hyp_53632
  have PolynomialRingsNs1754 : T.rel (core_arithmetic_prop_lem_2 b T.o E (G.fib u)) (T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.fib u))) ≤
      T.rel (core_arithmetic_prop_lem_2 b T.o E (G.fib u))
          ((core_arithmetic_prop_lem_2 b T.o E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) ⊔ T.tensorPower E (core_arithmetic_prop_lem_2 b T.o E (G.fib u))) +
        T.rel ((core_arithmetic_prop_lem_2 b T.o E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)))
          ((T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.S (N + 1)))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1))) := by
    refine (CoreArithmeticNs3730.convex_measure_le_lem_2974 _ _ _ _).trans (add_le_add le_rfl ?_)
    calc _ ≤ T.rel ((core_arithmetic_prop_lem_2 b T.o E (G.S (N + 1))).map (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1)) ⊔
            T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.fib u))) (T.tensorPower E (core_arithmetic_prop_lem_2 b n E (G.fib u))) :=
          CoreArithmeticNs3730.convex_measure_le_lem_2076 _ (sup_le_sup_left h_step_hyp_47276 _) _
      _ = _ := CoreArithmeticNs3730.matrix_linear_eq_lem_12718 _ _ _
      _ ≤ _ := CoreArithmeticNs3730.convex_measure_le_lem_3936 _ _ h_step_hyp_7438
  have prop_fld_1418 := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨h4.1, h_eq_hyp_32.2⟩) PolynomialRingsNs1754
  rw [ENNReal.toReal_add h4.1 h_eq_hyp_32.2] at prop_fld_1418
  have hsucc := mul_le_mul_of_nonneg_left (G.prop_fld_1658 N) hE
  rw [h_step_hyp_40868, h_le_hyp_10430, h_step_hyp_31376, h_step_hyp_5956]
  constructor <;> linarith [hsucc, matrix_linear_le_lem_238, matrix_linear_le_lem_1950, val_fld_864, prop_fld_2136, prop_fld_1418, h_step_hyp_53632, h_step_hyp_29400]

end AnalyticZeroFree.Field.CoreArithmeticNs2854
