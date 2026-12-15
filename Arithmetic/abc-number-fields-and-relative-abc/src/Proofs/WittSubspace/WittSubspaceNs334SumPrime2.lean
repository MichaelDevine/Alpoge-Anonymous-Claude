import Proofs.CoreArithmetic.CoreArithmeticNs134PrimeNeZeroPart2
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureEventuallyPart3

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def sumPrimeDef_2 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (ℓ : Nat.Primes) : ℝ :=
  ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1))).toReal

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def ConvexMeasureNs1842 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) (y : A.M.F) (R : ℕ), A.ConvexMeasureReductionNs2 y → ConvexMeasureNs2026.ConvexMeasureNs836 y R →
    A.D y = -∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.deg_ne_lem (y.step i)

def CoreArithmeticNs3648 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (e : ℕ), e ≤ 2 * E.PolynomialRingsNs1248 + 1 → 1 ≤ E.PolynomialRingsNs1248 →
    ∑ v, -A.D (E.z v) - 300 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) ≤ A.dg.deg (E.polynomialRingsDef_1168 e)

def IsCoreArithmeticLePred152 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toConvexMeasureNs210.ConvexMeasureNs104 S →
    A.dg.deg S + A.B.tau_2 (WittSubspaceNs806.ev 0 e) S ≤
      A.dg.deg (S ⊓ (⊥ : A.M.Sub Unit).tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (WittSubspaceNs806.ev 0 e))) +
        A.dg.deg (S.map (matrixMatrixDef_262 A.F (WittSubspaceNs806.ev 0 e))) + 2 * coreArithmeticDef_2634 (e + 1)

def CoreArithmeticNs1964 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {e : ℕ} (S : A.M.Sub (Fin e)), A.B.toConvexMeasureNs210.ConvexMeasureNs104 S →
    A.dg.deg (S.map (matrixMatrixDef_262 A.F (WittSubspaceNs806.mvpoly_poly_tot_deg_iff_lem_24 e))) ≤ A.dg.deg S + 2 * coreArithmeticDef_2634 (2 * e + 1)

def CoreArithmeticNs1954 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k), E.MatrixLinearNs2764 (0, 1) → ∀ (s : Finset Nat.Primes) (e : ℕ),
    ∑ ℓ ∈ s, (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1))).toReal * Real.log ℓ ≤
      A.dg.deg (E.polynomialRingsDef_1168 e) - A.dg.deg (E.polynomialRingsDef_1168 (e + 1)) + A.deg_ne_lem ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - e)) +
        4 * coreArithmeticDef_2634 (2 * e + 2)

def CombinatoricsGraphNs806 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k), E.MatrixLinearNs2764 (0, 1) → ∀ s : Finset Nat.Primes,
    ∑ ℓ ∈ s, sumPrimeDef_2 A E ℓ * Real.log ℓ ≤
      ∑ v, A.D (E.z v) - A.D (E.convex_measure_eq_lem_120 (0, 1)) + 400 * (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end

section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CoreArithmeticNs1964
universe u

def coreArithmeticDef_1764 (e : ℕ) : Fin 1 ⊕ Fin e ≃ Fin (e + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl 0) .inr
  left_inv x := by
    rcases x with i | i
    · simp [Fin.fin_one_eq_zero i]
    · simp
  right_inv k := by
    refine Fin.cases ?_ (fun i => ?_) k <;> simp

theorem core_arithmetic_eq_lem_2856 (F : Type) [Field F] (e : ℕ) :
    matrixDef_274 F (coreArithmeticDef_1764 e) * matrixMatrixDef_262 F (matrixDef_774 (Fin 1) (Fin e)) = matrixMatrixDef_262 F (WittSubspaceNs806.mvpoly_poly_tot_deg_iff_lem_24 e) := by
  ext k j
  simp [Matrix.mul_apply, matrixDef_274, matrixDef_774, ConvexMeasureNs2026.matrixDef_328, coreArithmeticDef_1764]
  split_ifs <;> simp_all [Fin.ext_iff, eq_comm]

theorem core_arithmetic_eq_lem_13354 (F : Type) [Field F] (e : ℕ) :
    (matrixMatrixDef_262 F (matrixDef_774 (Fin 1) (Fin e))).transpose * matrixMatrixDef_262 F (matrixDef_774 (Fin 1) (Fin e)) = 1 := by
  ext i j
  simp [Matrix.mul_apply, matrixDef_774, Matrix.one_apply, eq_comm]

theorem core_arithmetic_eq_of_matrix_lem_722 {R : Type} [CommRing R] {M : CoreArithmeticNs170.{u} R} {ι κ : Type} [Fintype ι]
    [Fintype κ]
    [DecidableEq ι] {t : Matrix κ ι R} {s : Matrix ι κ R} (h : s * t = 1) (A : M.Sub ι) :
        (A.map t).tensorLiouvilleDef_10 t = A := by
  rw [CoreArithmeticNs170.Sub.ideal_eq_of_mvpoly_poly_lem]
  refine sup_eq_left.2 (le_trans ?_ bot_le)
  calc (⊥ : M.Sub κ).tensorLiouvilleDef_10 t = (((⊥ : M.Sub κ).tensorLiouvilleDef_10 t).map t).map s := by
        rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, h, CoreArithmeticNs170.Sub.matrix_eq_lem]
    _ ≤ (⊥ : M.Sub κ).map s := CoreArithmeticNs170.Sub.matrix_le_lem_6 s ((CoreArithmeticNs170.Sub.submodule_matrix_iff_lem_2 t).l_u_le ⊥)
    _ = ⊥ := CoreArithmeticNs170.Sub.matrix_eq_lem_58 s

theorem log_card_le_lem_178 (e : ℕ) : (Fintype.card (Fin 1 ⊕ Fin e) : ℝ) * Real.log 2 ≤
    2 * coreArithmeticDef_2634 (2 * e + 1) := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, coreArithmeticDef_2634]
  push_cast
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have two : Real.log 2 ≤ Real.log (2 * (2 * e + 1)) := Real.log_le_log two_pos (by linarith)
  have pos : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  nlinarith

end CoreArithmeticNs1964

open CoreArithmeticNs1964 in
theorem core_arithmetic_eq_lem_17786 : CoreArithmeticNs1964 := by
  intro A e S hS
  have hY : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (S.map (matrixMatrixDef_262 A.F (matrixDef_774 (Fin 1) (Fin e)))) := CoreArithmeticNs170.ConvexMeasureNs104.map _ hS
  have hX : S.map (matrixMatrixDef_262 A.F (WittSubspaceNs806.mvpoly_poly_tot_deg_iff_lem_24 e)) =
      (S.map (matrixMatrixDef_262 A.F (matrixDef_774 (Fin 1) (Fin e)))).map (matrixDef_274 A.F (coreArithmeticDef_1764 e)) := by
    rw [CoreArithmeticNs170.Sub.matrix_eq_lem_46, core_arithmetic_eq_lem_2856]
  have cut := A.dg.cut _ hY
  rw [core_arithmetic_eq_of_matrix_lem_722 (core_arithmetic_eq_lem_13354 A.F e)] at cut
  have left := A.dg.nonpos _ (CoreArithmeticNs170.ConvexMeasureNs104.map (matrixMatrixDef_262 A.F (matrixDef_212 (Fin 1) (Fin e))) hY)
  have tau : 0 ≤ A.B.tau_2 (matrixDef_212 (Fin 1) (Fin e)) (S.map (matrixMatrixDef_262 A.F (matrixDef_774 (Fin 1) (Fin e)))) :=
    tsum_nonneg fun ℓ => mul_nonneg (Real.log_nonneg (by exact_mod_cast ℓ.2.one_lt.le))
        ENNReal.toReal_nonneg
  have card := log_card_le_lem_178 e
  rw [hX, A.dg.reindex _ _ hY]
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 PlacedTensorLiouville.ConvexMeasureNs2026

namespace CoreArithmeticNs1954

theorem witt_subspace_eq_lem_1248 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (e : ℕ) : A.B.toConvexMeasureNs210.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) :=
  (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) e e).2

theorem core_arithmetic_eq_lem_934 (F : Type) [Field F] (e : ℕ) : matrixMatrixDef_262 F (WittSubspaceNs806.ev 0 e) =
    matrixDef_770 ((0 : F), 1) e := by
  ext k i
  simp [matrixDef_770]

theorem core_arithmetic_eq_lem_23492 (F : Type) [Field F] (e : ℕ) : matrixMatrixDef_262 F (WittSubspaceNs806.mvpoly_poly_tot_deg_iff_lem_24 e) = matrixDef_328 (1 : F) 0 e := by
  ext i j
  simp [matrixDef_328]

theorem core_arithmetic_eq_lem_704 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (e : ℕ) :
    E.polynomialRingsDef_1168 (e + 1) ⊓ (⊥ : A.M.Sub Unit).tensorLiouvilleDef_10 (matrixMatrixDef_262 A.F (WittSubspaceNs806.ev 0 (e + 1))) =
      (E.polynomialRingsDef_1168 e).map (matrixMatrixDef_262 A.F (WittSubspaceNs806.mvpoly_poly_tot_deg_iff_lem_24 e)) := by
  have off : E.MatrixLinearNs2764 (0, -1) := ⟨by simp, fun v => by simpa [Data2.matrix_linear_prop_of_mvpoly_poly_lem_16] using h₀.2 v⟩
  rw [core_arithmetic_eq_lem_934, core_arithmetic_eq_lem_23492, matrix_linear_prop_lem_1500 (by simp), neg_zero, ← E.det_eq_lem_368 off e,
      CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28,
    inf_comm]

theorem core_arithmetic_eq_lem_18326 (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (h₀ : E.MatrixLinearNs2764 (0, 1)) (e : ℕ) :
    (E.polynomialRingsDef_1168 (e + 1)).map (matrixMatrixDef_262 A.F (WittSubspaceNs806.ev 0 (e + 1))) =
        (E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - e) := by
  have hidx : E.IsArtinGaloisLtPred2 ((E.PolynomialRingsNs1248 : ℝ) - e) = e + 1 := by
    show ((E.PolynomialRingsNs1248 : ℤ) - ⌈(E.PolynomialRingsNs1248 : ℝ) - e⌉ + 1).toNat = e + 1
    have : ⌈(E.PolynomialRingsNs1248 : ℝ) - e⌉ = (E.PolynomialRingsNs1248 : ℤ) - e := by
      rw [show (E.PolynomialRingsNs1248 : ℝ) - e = (((E.PolynomialRingsNs1248 : ℤ) - e : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.matrix_linear_eq_lem_7882 h₀, hidx, core_arithmetic_eq_lem_934]

end CoreArithmeticNs1954

open CoreArithmeticNs1954 in
theorem log_sum_le_lem_204 : ∀ (_ : IsCoreArithmeticLePred152) (_ : CoreArithmeticNs1964), CoreArithmeticNs1954 := by
  intro h_step_hyp_34406 hMul A k E h₀ s e
  have part : ∑ ℓ ∈ s, (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1))).toReal * Real.log ℓ ≤
      A.B.tau_2 (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1)) := by
    have sum := ENNReal.summable_toReal (A.dg.summable (WittSubspaceNs806.ev 0 (e + 1)) _
        (witt_subspace_eq_lem_1248 A E (e + 1)))
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.log_natCast_nonneg _)] at sum
    simp only [mul_comm _ (Real.log _)]
    exact sum.sum_le_tsum s fun ℓ _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have h₁ := h_step_hyp_34406 A _ (witt_subspace_eq_lem_1248 A E (e + 1))
  have h₂ := hMul A _ (witt_subspace_eq_lem_1248 A E e)
  rw [core_arithmetic_eq_lem_704 A E h₀, core_arithmetic_eq_lem_18326 A E h₀] at h₁
  have h₄ : coreArithmeticDef_2634 (e + 1 + 1) ≤ coreArithmeticDef_2634 (2 * e + 2) := mono_abs_le_lem_30 (by omega)
  have h₅ : coreArithmeticDef_2634 (2 * e + 1) ≤ coreArithmeticDef_2634 (2 * e + 2) := mono_abs_le_lem_30 (by omega)
  unfold ConvexMeasureReductionNs.deg_ne_lem
  linarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

namespace CombinatoricsGraphNs806
variable {A : ConvexMeasureReductionNs} {k : ℕ} (E : A.B.WittSubspaceNs624 k)

theorem witt_subspace_eq_lem_1248 (e : ℕ) : A.B.ConvexMeasureNs104 (E.polynomialRingsDef_1168 e) :=
  (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) e e).2

theorem witt_subspace_eq_lem_3204 (h₀ : E.MatrixLinearNs2764 (0, 1)) : A.ConvexMeasureReductionNs2 (E.convex_measure_eq_lem_120 (0, 1)) := by
  rw [← E.convex_measure_ne_zero_lem_170 h₀]
  refine ⟨(E.matrix_linear_eq_lem_9752.image (·.convex_measure_eq_lem_120 (0, 1))).subset
      (Set.range_subset_iff.2 fun a => ⟨_, ⟨a, rfl⟩, rfl⟩), fun a => ?_⟩
  rw [ConvexMeasureNs2026.Data2.convex_measure_eq_lem_4358, E.matrix_linear_eq_lem_7538 _ h₀.1]
  exact CoreArithmeticNs170.ConvexMeasureNs104.map _ (E.matrix_linear_prop_lem_1748 (fun v => (E.fin v).2) _ _).1

theorem convex_measure_eq_lem_882 (h₀ : E.MatrixLinearNs2764 (0, 1)) : ConvexMeasureNs2026.ConvexMeasureNs836 (E.convex_measure_eq_lem_120 (0, 1)) E.PolynomialRingsNs1248 :=
  E.convex_measure_ne_zero_lem_170 h₀ ▸ E.convex_measure_eq_lem_882 h₀.1

theorem convex_measure_eq_zero_lem_708 (hR : 1 ≤ E.PolynomialRingsNs1248) : 1 ≤ E.H := by
  obtain ⟨v, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.one_le_iff_ne_zero.1 hR)
  by_contra h
  have zero : E.submoduleZmodDef_2 v = 0 := by
    ext i j
    have : (E.submoduleZmodDef_2 v i j).natAbs ≤ matrixMatrixDef_2 (E.submoduleZmodDef_2 v) :=
      Finset.le_sup (f := fun p : Fin 2 × Fin 2 => (E.submoduleZmodDef_2 v p.1 p.2).natAbs) (Finset.mem_univ (i, j))
    have := E.bound v
    exact Int.natAbs_eq_zero.1 (by omega)
  simpa [zero] using E.one v

theorem log_abs_le_lem_158 {R H : ℕ} (hR : 1 ≤ R) (hH : 1 ≤ H) :
    2 * R * (4 * coreArithmeticDef_2634 (4 * R)) ≤ 96 * R ^ 2 * Real.log (2 * H * R) := by
  have hR' : (1 : ℝ) ≤ R := Nat.one_le_cast.2 hR
  have h_lt_hyp_1960 : (1 : ℝ) ≤ H := Nat.one_le_cast.2 hH
  have h₁ : (R : ℝ) ≤ H * R := le_mul_of_one_le_left (by linarith) h_lt_hyp_1960
  have h₂ : (H * R : ℝ) ≤ (H * R) ^ 3 := le_self_pow₀ (hR'.trans h₁) three_ne_zero
  have log : Real.log (2 * (4 * R : ℕ)) ≤ 3 * Real.log (2 * H * R) := by
    rw [show (3 : ℝ) = (3 : ℕ) by norm_num, ← Real.log_pow]
    refine Real.log_le_log (by positivity) ?_
    rw [mul_assoc 2 (H : ℝ), mul_pow]
    push_cast
    linarith
  have := mul_le_mul_of_nonneg_left log (by positivity : (0 : ℝ) ≤ 32 * R ^ 2)
  rw [coreArithmeticDef_2634]
  push_cast at this ⊢
  linarith

theorem sum_mem_lem_108 (y : A.M.F) (R : ℕ) :
    ∑ e ∈ Finset.range (2 * R), A.deg_ne_lem (y.step ((R : ℝ) - e)) =
      ∑ i ∈ Finset.Ioc (-(R : ℤ)) R, A.deg_ne_lem (y.step i) := by
  refine Finset.sum_nbij' (fun e => (R : ℤ) - e) (fun i => ((R : ℤ) - i).toNat) ?_ ?_ ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_range] at he
    simp only [Finset.mem_Ioc]
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    simp only [Finset.mem_range]
    omega
  · intro e _
    show ((R : ℤ) - ((R : ℤ) - e)).toNat = e
    omega
  · intro i hi
    simp only [Finset.mem_Ioc] at hi
    show (R : ℤ) - ((((R : ℤ) - i).toNat : ℕ) : ℤ) = i
    omega
  · intro e _
    push_cast
    rfl

end CombinatoricsGraphNs806

open CombinatoricsGraphNs806 in
theorem combinatorics_graph_eq_lem_2332 (h_step_hyp_55878 : CoreArithmeticNs1954) (h_step_hyp_7826 : CoreArithmeticNs3648) (h_step_hyp_6654 : ConvexMeasureNs1842) :
    CombinatoricsGraphNs806 := by
  intro A k E h₀ s
  have hD := h_step_hyp_6654 A _ E.PolynomialRingsNs1248 (witt_subspace_eq_lem_3204 E h₀) (convex_measure_eq_lem_882 E h₀)
  have lhs : ∑ ℓ ∈ s, sumPrimeDef_2 A E ℓ * Real.log ℓ = ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248),
      ∑ ℓ ∈ s, (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1))).toReal * Real.log ℓ := by
    simp only [sumPrimeDef_2, Finset.sum_mul]
    exact Finset.sum_comm
  have hz : 0 ≤ ∑ v, A.D (E.z v) := Finset.sum_nonneg fun v _ => A.convex_measure_eq_zero_lem_348 (E.fin v)
  rw [lhs]
  rcases Nat.eq_zero_or_pos E.PolynomialRingsNs1248 with hR | hR
  · have h_step_hyp_26934 : A.D (E.convex_measure_eq_lem_120 (0, 1)) = 0 := by
      rw [hD, hR]
      simp
    rw [h_step_hyp_26934, hR]
    simp only [mul_zero, Finset.range_zero, Finset.sum_empty, Nat.cast_zero]
    nlinarith
  · have one : ∀ e ∈ Finset.range (2 * E.PolynomialRingsNs1248),
        ∑ ℓ ∈ s, (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (e + 1)) (E.polynomialRingsDef_1168 (e + 1))).toReal * Real.log ℓ ≤
          (A.dg.deg (E.polynomialRingsDef_1168 e) - A.dg.deg (E.polynomialRingsDef_1168 (e + 1))) + A.deg_ne_lem
              ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - e)) +
            4 * coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248) := fun e he => by
      have step := h_step_hyp_55878 A E h₀ s e
      have matrix_linear_le_lem_536 : coreArithmeticDef_2634 (2 * e + 2) ≤ coreArithmeticDef_2634 (4 * E.PolynomialRingsNs1248) :=
          mono_abs_le_lem_30 (by have := Finset.mem_range.1 he; omega)
      linarith
    have matrix_linear_mem_lem_122 : ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), (A.dg.deg (E.polynomialRingsDef_1168 e) - A.dg.deg (E.polynomialRingsDef_1168 (e + 1))) =
        A.dg.deg (E.polynomialRingsDef_1168 0) - A.dg.deg (E.polynomialRingsDef_1168 (2 * E.PolynomialRingsNs1248)) := Finset.sum_range_sub' _ _
    have steps : ∑ e ∈ Finset.range (2 * E.PolynomialRingsNs1248), A.deg_ne_lem ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - e)) =
        -A.D (E.convex_measure_eq_lem_120 (0, 1)) := by
      rw [sum_mem_lem_108, hD, neg_neg]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, matrix_linear_mem_lem_122, steps, Finset.sum_const,
        Finset.card_range,
      nsmul_eq_mul] at sum
    push_cast at sum
    have artinGaloisDef_1432 := h_step_hyp_7826 A E (2 * E.PolynomialRingsNs1248) (by omega) hR
    rw [Finset.sum_neg_distrib] at artinGaloisDef_1432
    have top := A.dg.nonpos _ (witt_subspace_eq_lem_1248 E 0)
    have hH := convex_measure_eq_zero_lem_708 E hR
    have matrix_linear_le_lem_536 := log_abs_le_lem_158 hR hH
    have diff_on_diff_exists_lem_8 : 0 ≤ Real.log (2 * E.H * E.PolynomialRingsNs1248) := Real.log_nonneg (by
      have : (1 : ℝ) ≤ E.H := Nat.one_le_cast.2 hH
      have : (1 : ℝ) ≤ E.PolynomialRingsNs1248 := Nat.one_le_cast.2 hR
      nlinarith)
    have hsq : 0 ≤ (E.PolynomialRingsNs1248 : ℝ) ^ 2 * Real.log (2 * E.H * E.PolynomialRingsNs1248) := mul_nonneg (by positivity) diff_on_diff_exists_lem_8
    nlinarith

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def WittSubspaceNs1064 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.MatrixLinearNs2764 (0, 1) → u ≠ 0 →
    E.MatrixLinearNs2764 ((u : A.F), 1) → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 z R → ∀ e : ℕ,
    padicValInt ℓ u * ((E.matrixLinearDef_1052 e).matrixDef_630 1 z R - z.integrable_integral_eq_of_tendsto_lem * E.rho e) -
        2 * R * (A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 e) (E.polynomialRingsDef_1168 e)).toReal ≤
      A.B.primePrimeDef_26 ℓ ((E.polynomialRingsDef_1168 e).map (matrixMatrixDef_262 A.F (WittSubspaceNs806.ev u e)))
          ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z))

def ConvexMeasureNs1670 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (ℓ : Nat.Primes) {u : ℤ} {z : A.M.F} {R : ℕ},
      E.MatrixLinearNs2764 (0, 1) → u ≠ 0 →
    E.MatrixLinearNs2764 ((u : A.F), 1) → A.ConvexMeasureReductionNs2 z → ConvexMeasureNs2026.ConvexMeasureNs836 z R →
    padicValInt ℓ u * ((E.h A.mass_2).matrixDef_630 1 z R - z.integrable_integral_eq_of_tendsto_lem * ∑ v, (E.z v).integrable_integral_eq_of_tendsto_lem) - 2 * R *
        sumPrimeDef_2 A E ℓ ≤
      (A.mvpoly_poly_coeff_ne_zero_lem ℓ).b (E.convex_measure_eq_lem_120 ((u : A.F), 1)) ((A.mvpoly_poly_coeff_ne_zero_lem ℓ).nu_2 ((padicValInt ℓ u : ℝ≥0) • z))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end

section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334
open PlacedTensorLiouville PlacedTensorLiouville.Heights CoreArithmeticNs3666 NumberField WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854

def IsCoreArithmeticLePred132 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (s : A.F) (j : ℕ), 2 ≤ k → E.MatrixLinearNs2764 (s, 1) →
    E.polynomialRingsDef_1168 (j + 1) ≤ (ConvexMeasureNs2026.sum_eq_of_has_deriv_lem fun i : Fin (j + 1) =>
      (E.convex_measure_eq_lem_120 (s, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - (i : ℕ) * k)).map (ConvexMeasureNs2026.matrixDef_736 !![1, -s; 0, 1] (j + 1))

def CoreArithmeticNs2316 : Prop :=
  ∀ (A : ConvexMeasureReductionNs) {k : ℕ} (E : A.B.WittSubspaceNs624 k) (ℓ : Nat.Primes) (s u : A.CoreArithmeticNs16) (j G : ℕ), 2 ≤ k →
      s ≠ 0 → u ∣ s →
    E.MatrixLinearNs2764 (0, 1) → E.MatrixLinearNs2764 ((s : A.F), 1) →
    (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.rel (A.B.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 (0, 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j)))
      (A.B.IsPolynomialRingsExistsPred102 ℓ ((E.convex_measure_eq_lem_120 ((s : A.F), 1)).step ((E.PolynomialRingsNs1248 : ℝ) - j - G * k)) ⊔
        A.B.op ℓ (Matrix.of fun _ _ : Unit => u ^ G) (A.mvpoly_poly_coeff_ne_zero_lem ℓ).T.o) ≤
      A.B.matrixMatrixPrimeDef ℓ (WittSubspaceNs806.ev 0 (j + 1)) (E.polynomialRingsDef_1168 (j + 1))

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.WittSubspaceNs334

end

end
