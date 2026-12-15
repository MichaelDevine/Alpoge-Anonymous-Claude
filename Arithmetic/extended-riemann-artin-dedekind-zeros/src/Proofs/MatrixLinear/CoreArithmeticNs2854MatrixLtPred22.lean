module
public import Proofs.CoreArithmetic.CoreArithmeticNs2854CoreArithmeticStruct330
public import Proofs.CoreArithmetic.FieldToF
public import Proofs.MatrixLinear.PlacedTensorLiouvilleMatrixLinearLePart4

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace AnalyticZeroFree.Field.CoreArithmeticNs2854
open PlacedTensorLiouville PlacedTensorLiouville.ConvexMeasureNs2026

def IsMatrixLtPred22 {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin N) (Fin (N + 1)) A :=
  fun j k => if (j : ℕ) < k then a ^ ((k : ℕ) - j - 1) else 0
def matrixDef_410 {A : Type} [CommRing A] (a : A) (N : ℕ) : Matrix (Fin (N + 1)) (Fin (N + 1)) A :=
  fun i k => if (i : ℕ) = 0 then a ^ (k : ℕ) else 0

theorem matrix_linear_eq_lem_12700 {A : Type} [CommRing A] (a : A) (N : ℕ) :
    matrixDef_328 (1 : A) (-a) N * IsMatrixLtPred22 a N + matrixDef_410 a N = 1 := by
  ext ⟨i, hi⟩ ⟨k, hk⟩
  simp only [Matrix.add_apply, Matrix.mul_apply, matrixDef_328, IsMatrixLtPred22, matrixDef_410, Matrix.one_apply, add_mul,
    Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Fin.mk.injEq]
  rw [Fin.sum_univ_eq_sum_range (fun n => if i = n + 1 then (if n < k then a ^ (k - n - 1) else 0) else 0),
    Fin.sum_univ_eq_sum_range (fun n => if i = n then -a * (if n < k then a ^ (k - n - 1) else 0) else 0)]
  rcases i with _ | m
  · simp only [Finset.sum_ite_eq, Finset.mem_range]
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; simp
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      simp [show 0 < N by omega, pow_succ]
      ring
  · simp only [Nat.add_right_cancel_iff, Finset.sum_ite_eq, Finset.mem_range, Nat.add_one_ne_zero, ite_false,
      add_zero]
    rcases lt_trichotomy (m + 1) k with h | h | h
    · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [show m + 1 + t + 1 - m - 1 = t + 1 by omega, show m + 1 + t + 1 - (m + 1) - 1 = t by omega]
      simp [show m < N by omega, show m + 1 < N by omega, show m < m + 1 + t + 1 by omega,
        pow_succ]
      split_ifs with hh
      · omega
      · ring
    · subst h
      simp [show m < N by omega]
    · simp [show ¬ m < k by omega, show ¬ m + 1 < k by omega, show m + 1 ≠ k by omega]

theorem combinatorics_graph_eq_lem_5736 {A : Type} [CommRing A] (a : A) (N : ℕ) :
    matrixDef_770 (a, 1) (N + 1) * matrixDef_328 (1 : A) (-a) N = 0 := by
  ext i j
  simp only [Matrix.mul_apply, matrixDef_328, matrixDef_770, one_pow, mul_one, mul_add, mul_ite, mul_zero,
    Finset.sum_add_distrib, Matrix.zero_apply]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ)+1 then a ^ n else 0),
    Fin.sum_univ_eq_sum_range (fun n => if n = (j:ℕ) then a ^ n * -a else 0)]
  have := j.isLt
  simp only [Finset.sum_ite_eq', Finset.mem_range, show (j : ℕ) + 1 < N + 1 by omega,
    show (j : ℕ) < N + 1 by omega, ite_true]
  ring

theorem matrix_linear_eq_zero_lem_66 {A : Type} [CommRing A] {W : Type} [AddCommGroup W] [Module A W] (a : A) (N : ℕ)
    (x : Fin (N + 1) → W) (hx : arithmeticAction W (matrixDef_770 (a, 1) (N + 1)) x = 0) : arithmeticAction W (matrixDef_410 a N) x = 0 := by
  funext i
  rw [matrix_sum_iff_lem_12, Pi.zero_apply]
  have h := congrFun hx ()
  rw [matrix_sum_iff_lem_12, Pi.zero_apply] at h
  by_cases hi : (i : ℕ) = 0
  · simpa [matrixDef_410, matrixDef_770, hi] using h
  · simp [matrixDef_410, hi]

theorem matrix_linear_eq_lem_1740 {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    matrixMatrixDef_262 𝔽 (matrixDef_770 ((u, 1) : ℤ × ℤ) N) = matrixDef_770 ((u : 𝔽), 1) N := by
  ext _ i
  simp [matrixMatrixDef_262, matrixDef_770]

theorem matrix_eq_lem_198 {𝔽 : Type} [Field 𝔽] (u : ℤ) (N : ℕ) :
    matrixMatrixDef_262 𝔽 (matrixDef_328 (1 : ℤ) (-u) N) = matrixDef_328 (1 : 𝔽) (-(u : 𝔽)) N := by
  ext i j
  simp only [matrixMatrixDef_262, matrixDef_328, Matrix.map_apply]
  split_ifs <;> simp

theorem matrix_linear_le_lem_1302 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} (𝔟 : MatrixLinearNs1896 M) (N : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b (N + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b N) ≤ 𝔟.artinGaloisDef_56 := by
  have hp : ((0 : 𝔽), (1 : 𝔽)) ≠ 0 := by simp [Prod.ext_iff]
  have hmono : Monotone fun e : ℕ => ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b (e + 1)) - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b e) := by
    intro m n hmn
    simp only [← MatrixLinearNs1896.convex_measure_prop_lem_1588 𝔟 hp]
    exact ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (MatrixLinearNs1896.coeff_eq_lem_284 𝔟 hp (Nat.succ_le_succ hmn))
  exact hmono.ge_of_tendsto 𝔟.tendsto_ne_zero_lem_10 N

theorem matrix_linear_le_lem_880 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} (𝔟 : MatrixLinearNs1896 M) : ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b 0) ≤ 0 := by
  have h := ConvexMeasureNs826.tendsto_mono_exists_lem_2.monotone (le_top : 𝔟.b 0 ≤ ⊤)
  rw [ConvexMeasureNs826.card_eq_lem_38] at h
  simpa using h

theorem matrix_linear_le_lem_1236 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} (𝔟 : MatrixLinearNs1896 M) (N : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b N) ≤ N * 𝔟.artinGaloisDef_56 := by
  induction N with
  | zero => simpa using matrix_linear_le_lem_880 𝔟
  | succ n ih =>
    have h := matrix_linear_le_lem_1302 𝔟 n
    push_cast
    linarith

theorem matrix_linear_le_lem_1038 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) (N : ℕ) :
    N * 𝔟.artinGaloisDef_56 - 𝔟.matrix_linear_le_lem_12 ≤ ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b N) := by
  have h1 : (N : ℝ) * 𝔟.artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 (𝔟.b N) ≤ 𝔟.matrix_linear_le_lem_12 := le_ciSup h N
  linarith

theorem matrix_linear_eq_lem_13864 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} (𝔟 : MatrixLinearNs1896 M) (N : ℕ) (u : ℤ) :
    𝔟.b (N + 1) ⊓ (⊥ : M.Sub Unit).tensorLiouvilleDef_10 (matrixMatrixDef_262 𝔽 (matrixDef_770 ((u, 1) : ℤ × ℤ) (N + 1))) =
      (𝔟.b N).map (matrixMatrixDef_262 𝔽 (matrixDef_328 (1 : ℤ) (-u) N)) := by
  rw [matrix_linear_eq_lem_1740, matrix_eq_lem_198]
  apply le_antisymm
  · rw [CoreArithmeticNs170.Sub.convex_measure_iff_lem]
    intro x hx
    have hx2 : x ∈ (𝔟.b (N + 1)).1 ⊓ ((⊥ : M.Sub Unit).tensorLiouvilleDef_10 (matrixDef_770 ((u : 𝔽), 1) (N + 1))).1 := by
      rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_22]
      exact hx
    obtain ⟨hxS, h_le_hyp_938⟩ := Submodule.mem_inf.mp hx2
    have hxe := CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.mp h_le_hyp_938
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_10, Submodule.mem_bot] at hxe
    have h_exists_hyp_278 := 𝔟.sat 1 (-(u : 𝔽)) N (by simp [Prod.ext_iff])
    have key : arithmeticAction M.W (matrixDef_328 (1 : 𝔽) (-(u : 𝔽)) N * IsMatrixLtPred22 (u : 𝔽) N + matrixDef_410 (u : 𝔽) N) x = x := by
      rw [matrix_linear_eq_lem_12700]
      simp
    rw [matrix_eq_lem_1630, LinearMap.add_apply, matrix_linear_eq_zero_lem_66 _ _ x hxe, add_zero, ← core_arithmetic_eq_lem_6568] at key
    refine CoreArithmeticNs170.Sub.polynomial_rings_iff_lem_6.mpr ⟨_, ?_, key⟩
    rw [← h_exists_hyp_278]
    refine CoreArithmeticNs170.Sub.matrix_linear_iff_of_matrix_lem.mpr ?_
    rw [key]
    exact hxS
  · refine le_inf (𝔟.sat.mul 1 (-(u : 𝔽)) N) ?_
    rw [CoreArithmeticNs170.Sub.matrix_iff_lem_18, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, combinatorics_graph_eq_lem_5736, CoreArithmeticNs170.Sub.matrix_abs_lt_lem]
    exact le_top

theorem matrix_linear_le_lem_462 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} (𝔟 : MatrixLinearNs1896 M) (N : ℕ) (u : ℤ) :
    (𝔟.b N).map (matrixMatrixDef_262 𝔽 (matrixDef_770 ((u, 1) : ℤ × ℤ) N)) ≤ 𝔟.convex_measure_eq_lem_120 ((u : 𝔽), 1) := by
  rw [matrix_linear_eq_lem_1740]
  exact le_iSup (fun e => (𝔟.b e).map (matrixDef_770 ((u : 𝔽), 1) e)) N

theorem matrix_linear_eq_lem_1194 {𝔽 : Type} [Field 𝔽] {M : ConvexMeasureNs826.{0} 𝔽} (𝔟 : MatrixLinearNs1896 M) (h : 𝔟.ConvexMeasureNs128) :
    ∃ G : MatrixLinearNs130 M, G.S = 𝔟.b ∧ (∀ u : ℤ, G.fib u = 𝔟.convex_measure_eq_lem_120 ((u : 𝔽), 1)) ∧ G.rk = 𝔟.artinGaloisDef_56 ∧ G.dg = 𝔟.matrix_linear_le_lem_12 :=
  ⟨{ S := 𝔟.b
     fib := fun u => 𝔟.convex_measure_eq_lem_120 ((u : 𝔽), 1)
     rk := 𝔟.artinGaloisDef_56
     dg := 𝔟.matrix_linear_le_lem_12
     log_le_lem_776 := matrix_linear_le_lem_1236 𝔟
     prop_fld_1546 := matrix_linear_le_lem_1038 𝔟 h
     prop_fld_1658 := matrix_linear_le_lem_1302 𝔟
     tensor_liouville_eventually_lem_86 := matrix_linear_eq_lem_13864 𝔟
     card_norm_le_of_coeff_lem := matrix_linear_le_lem_462 𝔟
     convex_measure_ne_zero_lem_90 := fun _ => MatrixLinearNs1896.convex_measure_ne_zero_lem_90 𝔟 (by simp [Prod.ext_iff]) }, rfl, fun _ => rfl, rfl, rfl⟩

theorem matrix_eq_lem_1472 {𝔽 O : Type} [Field 𝔽] [CommRing O] [Algebra O 𝔽] {ι κ : Type} (t : Matrix κ ι ℤ) :
    (toF (toCoreArithmeticNs16 t : Matrix κ ι O) : Matrix κ ι 𝔽) = matrixMatrixDef_262 𝔽 t := by
  ext i j
  simp [toF, toCoreArithmeticNs16, matrixMatrixDef_262]

theorem matrix_linear_eq_of_ideal_prime_lem_6 {𝔽 O : Type} [Field 𝔽] [CharZero 𝔽] [CommRing O] [IsDomain O] [Algebra O 𝔽]
    {M : ConvexMeasureNs826.{0} 𝔽} {P : Nat.Primes} {𝔓 : Ideal O} (B : AnalyticZeroFree.Field.TensorLiouvilleNs6 𝔽 O M P 𝔓) :
    ∃ ib : CoreArithmeticStruct330 M B.T, ∀ (ι : Type) [Fintype ι] (S : M.Sub ι), ib.IsPolynomialRingsExistsPred102 S = B.IsPolynomialRingsExistsPred102 S := by
  refine ⟨{ IsPolynomialRingsExistsPred102 := B.IsPolynomialRingsExistsPred102, pure := B.prop_fld_224, bot := ?_, convex_measure_eq_lem_4092 := B.prop_fld_1888, comap := ?_, map := ?_ },
    fun _ _ _ => rfl⟩
  · intro ι _
    have h := B.prop_fld_224 (⊥ : M.Sub ι)
    rw [ConvexMeasureNs826.convex_measure_eq_zero_lem_754] at h
    exact (Closed2.ConvexMeasureNs26.abs_le_lem_12 Closed2.convex_measure_eq_zero_lem_876.1 h.1 bot_le (by rw [h.2, Closed2.convex_measure_eq_zero_lem_876.2])).symm
  · intro ι κ _ _ t S S'
    have h := B.core_arithmetic_eq_of_matrix_prime_lem_12 (toCoreArithmeticNs16 t) S S'
    rw [matrix_eq_lem_1472, B.matrix_fld_22, OrderIso.apply_symm_apply] at h
    exact h
  · intro ι κ _ _ t S
    have h := B.convex_measure_eq_of_matrix_lem_88 (toCoreArithmeticNs16 t) S
    rw [matrix_eq_lem_1472, B.iso_map, OrderIso.apply_symm_apply] at h
    exact h

end AnalyticZeroFree.Field.CoreArithmeticNs2854
