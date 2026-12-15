module
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleData2
import Proofs.MatrixLinear.PlacedTensorLiouvilleComplexAnalyticMemPart2
import Proofs.MatrixLinear.PlacedTensorLiouvilleMapsMatrixLinearEq

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville
open CoreArithmeticNs3666 CoreArithmeticNs176
namespace ConvexMeasureNs2026
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K}

namespace Data2
variable {k : ℕ} (D : Data2 M k)

private theorem matrix_linear_eq_of_mono_lem (v : Fin k) : Monotone fun j : ℕ => (D.z v).step (D.R v - j) :=
  fun _ _ h => (D.z v).anti (sub_le_sub_left (Nat.cast_le.2 h) _)

private theorem matrix_linear_eq_lem_5624 (e : ℕ) :
    D.polynomialRingsDef_1168 e = ⨅ v, MatrixLinearNs1020.coreArithmeticDef_22 (D.g v) (fun j : ℕ => (D.z v).step (D.R v - j)) e := rfl

theorem det_eq_lem_26 (e : ℕ) : D.polynomialRingsDef_1168 e = ⨅ v, (matrixDef_52 (D.z v) (D.R v)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (D.g v) (2 * D.R v) e) := by
  rw [matrix_linear_eq_lem_5624]
  refine iInf_congr fun v => MatrixLinearNs1020.matrix_linear_eq_of_det_mono_lem_6 (D.det v) (D.matrix_linear_eq_of_mono_lem v) ?_ e
  rw [← (D.int v).2.1]
  congr 1
  push_cast
  ring

theorem det_eq_lem_102 : ConvexMeasureNs1988.ConvexMeasureNs82 D.polynomialRingsDef_1168 := fun α β e =>
  le_iInf fun v => (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (iInf_le _ v)).trans (MatrixLinearNs1020.det_mono_ne_zero_lem_2 (D.det v) (D.matrix_linear_eq_of_mono_lem v) α β e)

private theorem matrix_linear_eq_lem_5056 {α β : K} (h : ∀ v, D.g v 0 0 * β - D.g v 0 1 * α ≠ 0) (e : ℕ) :
    (D.polynomialRingsDef_1168 (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e) = D.polynomialRingsDef_1168 e := by
  rw [matrix_linear_eq_lem_5624, matrix_linear_eq_lem_5624, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_6]
  exact iInf_congr fun v => MatrixLinearNs1020.matrix_linear_eq_of_det_mono_lem (D.det v) (D.matrix_linear_eq_of_mono_lem v) (h v) e

theorem det_eq_lem_368 {α β : K} (h : D.MatrixLinearNs2764 (β, -α)) (e : ℕ) : (D.polynomialRingsDef_1168 (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e) = D.polynomialRingsDef_1168 e :=
  D.matrix_linear_eq_lem_5056 (fun v h0 => h.2 v (by simp only [matrix_linear_prop_of_mvpoly_poly_lem_16]; linear_combination h0)) e

private theorem matrix_linear_eq_lem_8608 {p : K × K} (hp : D.MatrixLinearNs2764 p) (e : ℕ) :
    (D.polynomialRingsDef_1168 (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) e) = D.polynomialRingsDef_1168 e :=
  D.matrix_linear_eq_lem_5056 (fun v h0 => hp.2 v (by simp only [matrix_linear_prop_of_mvpoly_poly_lem_16]; linear_combination -h0)) e

private theorem sum_eq_lem_2492 : 2 * D.PolynomialRingsNs1248 = ∑ v, 2 * D.R v := by rw [PolynomialRingsNs1248, Finset.mul_sum]

private theorem nat_deg_le_lem_246 : D.matrix_linear_le_lem_1336.natDegree ≤ 2 * D.PolynomialRingsNs1248 := by
  rw [sum_eq_lem_2492]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => MatrixLinearOneNs.matrix_nat_deg_le_lem_4 _ _ _)

private theorem det_eq_lem_78 (e : ℕ) : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (matrixCoeffDef_6 D.matrix_linear_le_lem_1336 e (e + 2 * D.PolynomialRingsNs1248)) ⊥ = ⊥ :=
  matrix_linear_prop_of_nat_deg_lem_2 (MatrixLinearNs254.abs_prod_ne_zero_lem (fun v => 2 * D.R v) D.det) e _ D.nat_deg_le_lem_246

private theorem matrix_linear_prop_lem_562 (e : ℕ) :
    CoreArithmeticNs170.Sub.map (M := M.toCoreArithmeticNs170) (MatrixLinearNs254.IsMatrixEqPred48 D.g (fun v => 2 * D.R v) (e + 2 * D.PolynomialRingsNs1248)) ⊤ = ⊤ ∧
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (MatrixLinearNs254.IsMatrixEqPred48 D.g (fun v => 2 * D.R v) (e + 2 * D.PolynomialRingsNs1248)) ⊥ =
        CoreArithmeticNs170.Sub.map (matrixCoeffDef_6 D.matrix_linear_le_lem_1336 e (e + 2 * D.PolynomialRingsNs1248)) ⊤ := by
  rw [sum_eq_lem_2492]
  exact matrix_sum_prop_of_det_lem D.g D.det D.IsMatrixLePred24 _ e

private theorem prime_eq_lem_214 (e : ℕ) : D.polynomialRingsDef_1168 e = (MatrixLinearNs254.IsSumEqPred56 (fun v => 2 * D.R v) fun v =>
    matrixDef_52 (D.z v) (D.R v)).tensorLiouvilleDef_10 (MatrixLinearNs254.IsMatrixEqPred48 D.g (fun v => 2 * D.R v) e) := by
  rw [MatrixLinearNs254.matrix_linear_eq_lem_3494, det_eq_lem_26]

theorem matrix_linear_prop_lem_1218 (e : ℕ) :
    CoreArithmeticNs170.Sub.map (M := M.toCoreArithmeticNs170) (matrixCoeffDef_6 D.matrix_linear_le_lem_1336 e (e + 2 * D.PolynomialRingsNs1248)) ⊤ ≤ D.polynomialRingsDef_1168 (e + 2 * D.PolynomialRingsNs1248) := by
  rw [← (D.matrix_linear_prop_lem_562 e).2, prime_eq_lem_214]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ bot_le

private theorem matrix_linear_eq_lem_1444 (e : ℕ) : (D.polynomialRingsDef_1168 (e + 2 * D.PolynomialRingsNs1248)).tensorLiouvilleDef_10 (matrixCoeffDef_6 D.matrix_linear_le_lem_1336 e (e + 2 * D.PolynomialRingsNs1248)) = ⊤ :=
  eq_top_iff.2 (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (D.matrix_linear_prop_lem_1218 e))

private theorem polynomial_rings_iff_lem_318 (p : K × K) (A : M.Sub (Fin 0)) : A.map (matrixDef_770 p 0) = ⊥ := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 A ⊥, CoreArithmeticNs170.Sub.matrix_eq_lem_58]

theorem sum_eq_lem_2284 (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 (e + 2 * D.PolynomialRingsNs1248)) = e * M.mass_2 + ∑ v, ((D.z v).integrable_integral_eq_of_tendsto_lem + D.R v * M.mass_2) := by
  rw [MatrixLinearNs254.matrix_linear_eq_of_matrix_lem_210 (D.det_eq_lem_78 e) (D.matrix_linear_prop_lem_562 e).2, matrix_linear_eq_lem_1444, ConvexMeasureNs826.card_eq_lem_38,
    prime_eq_lem_214, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, (D.matrix_linear_prop_lem_562 e).1, top_inf_eq, MatrixLinearNs254.sum_eq_lem_1384, Fintype.card_fin, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [matrixDef_52, sum_eq_lem_2432, (D.int v).integral_eq_lem_234]
  exact Fin.sum_univ_eq_sum_range (fun i => ConvexMeasureNs826.matrixLinearDef_900 ((D.z v).step (D.R v - i))) _

private theorem matrix_linear_exists_lem_1520 {e : ℕ} (he : 2 * D.PolynomialRingsNs1248 < e) : D.rho e = M.mass_2 := by
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 + 2 * D.PolynomialRingsNs1248 := ⟨e - 1 - 2 * D.PolynomialRingsNs1248, by omega⟩
  rw [rho, show n + 1 + 2 * D.PolynomialRingsNs1248 - 1 = n + 2 * D.PolynomialRingsNs1248 by omega, sum_eq_lem_2284, sum_eq_lem_2284]
  push_cast
  ring

theorem witt_subspace_eq_lem_1346 {p : K × K} (hp : D.MatrixLinearNs2764 p) (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((D.polynomialRingsDef_1168 e).map (matrixDef_770 p e)) = D.rho e := by
  cases e with
  | zero => simp [polynomial_rings_iff_lem_318, rho, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
  | succ e =>
    rw [rho, CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_3868 hp.1 (D.polynomialRingsDef_1168 (e + 1)), D.matrix_linear_eq_lem_8608 hp e, Nat.add_sub_cancel]
    ring

theorem mono_sum_eq_lem_2 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.polynomialRingsDef_1168 e).map (matrixDef_770 p e) :=
  CoreArithmeticDirectedNs.coeff_eq_lem_284 D.det_eq_lem_102 hp

theorem sum_eq_lem_690 {p : K × K} (hp : D.MatrixLinearNs2764 p) {e : ℕ} (he : 2 * D.PolynomialRingsNs1248 < e) : (D.polynomialRingsDef_1168 e).map (matrixDef_770 p e) = ⊤ :=
  ConvexMeasureNs826.core_arithmetic_le_lem_3452 le_top (by simp [D.witt_subspace_eq_lem_1346 hp, D.matrix_linear_exists_lem_1520 he, ConvexMeasureNs826.card_eq_lem_38])

private theorem matrix_linear_eq_lem_10830 : Antitone D.IsArtinGaloisLtPred2 := fun a b h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem matrix_linear_exists_lem_956 (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.IsArtinGaloisLtPred2 s = D.IsArtinGaloisLtPred2 a :=
  ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => by
    have h : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [IsArtinGaloisLtPred2, h]⟩

private theorem matrix_linear_eq_zero_lem_1494 : 2 * D.PolynomialRingsNs1248 < D.IsArtinGaloisLtPred2 (-D.PolynomialRingsNs1248) := by
  simp only [IsArtinGaloisLtPred2, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem matrix_linear_eq_zero_lem_1364 : D.IsArtinGaloisLtPred2 (D.PolynomialRingsNs1248 + 1) = 0 := by
  simp [IsArtinGaloisLtPred2]

theorem matrix_linear_eq_lem_9536 (p : K × K) (hp : D.MatrixLinearNs2764 p) : ConvexMeasureRingNs fun a => (D.polynomialRingsDef_1168 (D.IsArtinGaloisLtPred2 a)).map (matrixDef_770 p _) :=
  ConvexMeasureRingNs.convex_measure_prop_lem_4 (fun _ _ h => D.mono_sum_eq_lem_2 hp.1 (D.matrix_linear_eq_lem_10830 h))
    (fun a => (D.matrix_linear_exists_lem_956 a).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => by rw [h s hs]⟩)
    ⟨-D.PolynomialRingsNs1248, D.sum_eq_lem_690 hp D.matrix_linear_eq_zero_lem_1494⟩ ⟨D.PolynomialRingsNs1248 + 1, D.matrix_linear_eq_zero_lem_1364 ▸ polynomial_rings_iff_lem_318 p _⟩
open Classical in
def convex_measure_eq_lem_120 (p : K × K) : M.F := if hp : D.MatrixLinearNs2764 p then (D.matrix_linear_eq_lem_9536 p hp).convexMeasureDef_370 else 0
theorem matrix_linear_eq_lem_7882 {p : K × K} (hp : D.MatrixLinearNs2764 p) (a : ℝ) : (D.convex_measure_eq_lem_120 p).step a = (D.polynomialRingsDef_1168 (D.IsArtinGaloisLtPred2 a)).map (matrixDef_770 p _) := by
  simp [convex_measure_eq_lem_120, hp]

theorem matrix_linear_le_lem_1714 (e : ℕ) : D.matrix_linear_le_lem_1634 e e = D.polynomialRingsDef_1168 e := MatrixLinearNs1020.matrix_linear_eq_zero_lem_904 _
theorem matrix_linear_ne_zero_lem_528 {e e' : ℕ} (h : e ≤ e') : D.matrix_linear_le_lem_1634 e e' ≤ D.polynomialRingsDef_1168 e' :=
  MatrixLinearNs1020.nat_deg_le_lem_274 D.det_eq_lem_102 h

private theorem matrix_linear_eq_lem_13238 {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.matrix_linear_le_lem_1634 e e').map (matrixDef_770 p e') = (D.polynomialRingsDef_1168 e).map (matrixDef_770 p e) := MatrixLinearNs1020.matrix_linear_eq_lem_5848 hp h

private theorem sum_prod_ne_zero_lem_16 {p : K × K} (hp : D.MatrixLinearNs2764 p) : MatrixLinearOneNs.val p (2 * D.PolynomialRingsNs1248) D.matrix_linear_le_lem_1336 ≠ 0 := by
  have key : ∀ s : Finset (Fin k), MatrixLinearOneNs.val p (∑ v ∈ s, 2 * D.R v)
      (∏ v ∈ s, matrixMatrixDef_274 (D.g v) 0 ^ (2 * D.R v)) = ∏ v ∈ s, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v p ^ (2 * D.R v) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [MatrixLinearOneNs.coeff_prop_of_sum_lem_16]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, MatrixLinearOneNs.artin_galois_mem_lem_24 p
        (MatrixLinearOneNs.matrix_nat_deg_le_lem_4 _ _ _) ((natDegree_prod_le _ _).trans
          (Finset.sum_le_sum fun v _ => MatrixLinearOneNs.matrix_nat_deg_le_lem_4 _ _ _)), ih,
        MatrixLinearOneNs.polynomial_rings_eq_of_matrix_lem_194]; rfl
  rw [sum_eq_lem_2492, matrix_linear_le_lem_1336, key]
  exact Finset.prod_ne_zero_iff.2 fun v _ => pow_ne_zero _ (hp.2 v)

private theorem matrix_linear_le_lem_1606 (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.PolynomialRingsNs1248 + 1) ≤ e' + 2 * D.PolynomialRingsNs1248 := by
  omega

private theorem matrix_linear_le_lem_1862 {p : K × K} (hp : D.MatrixLinearNs2764 p) (e e' : ℕ) :
    (D.matrix_linear_le_lem_2438 e e').map (matrixDef_770 p e') ≤ (D.polynomialRingsDef_1168 e).map (matrixDef_770 p e) := by
  rcases Nat.eq_zero_or_pos e' with rfl | h
  · exact (polynomial_rings_iff_lem_318 p _).trans_le bot_le
  dsimp only [matrix_linear_le_lem_2438]
  rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 (D.sum_prod_ne_zero_lem_16 hp).isUnit (matrixDef_770 p e'),
    ← MatrixLinearNs1020.matrix_linear_eq_of_nat_deg_lem_24 p D.nat_deg_le_lem_246 (e := e') (e' := e' + 2 * D.PolynomialRingsNs1248) rfl, ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (CoreArithmeticNs170.Sub.matrix_le_lem_4 _ _)).trans ?_
  rw [D.matrix_linear_eq_lem_13238 hp.1 (D.matrix_linear_le_lem_1606 e h.ne')]
  exact D.mono_sum_eq_lem_2 hp.1 (min_le_left _ _)

private theorem matrix_linear_eq_lem_1548 (α β : K) (e : ℕ) : matrixCoeffDef_6 D.matrix_linear_le_lem_1336 (e + 1) (e + 2 * D.PolynomialRingsNs1248 + 1) * matrixDef_328 α β e =
    matrixDef_328 α β (e + 2 * D.PolynomialRingsNs1248) * matrixCoeffDef_6 D.matrix_linear_le_lem_1336 e (e + 2 * D.PolynomialRingsNs1248) := by
  have := D.nat_deg_le_lem_246
  have := MatrixLinearNs254.matrix_nat_deg_le_lem_12 α β
  rw [matrix_coeff_eq_lem_4, matrix_coeff_eq_lem_4, MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4, MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4, mul_comm D.matrix_linear_le_lem_1336] <;> omega

variable [Infinite K]

set_option linter.unusedSectionVars false in
theorem mono_abs_eq_lem_10 : Monotone D.matrix_linear_le_lem_2438 := fun e e₂ h e' => by
  rcases Nat.eq_zero_or_pos e' with rfl | matrix_linear_eq_zero_lem_1192
  · exact (CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 _ _).le
  have h₁ := min_le_min_right (2 * D.PolynomialRingsNs1248 + 1) h
  exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ ((MatrixLinearNs1020.matrix_linear_exists_lem_1334 h₁ (D.matrix_linear_le_lem_1606 e₂ matrix_linear_eq_zero_lem_1192.ne')).trans
    (MatrixLinearNs1020.matrix_linear_le_lem_10 (D.matrix_linear_ne_zero_lem_528 h₁) _))

set_option linter.unusedSectionVars false in
theorem matrix_linear_eq_lem_8132 (e' : ℕ) : D.matrix_linear_le_lem_2438 0 e' = ⊥ := by
  dsimp only [matrix_linear_le_lem_2438]
  rw [Nat.zero_min]
  simp only [matrix_linear_le_lem_1634, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 (D.polynomialRingsDef_1168 0) ⊥, CoreArithmeticNs170.Sub.matrix_eq_lem_58, iSup_bot, D.det_eq_lem_78]

set_option linter.unusedSectionVars false in
theorem matrix_linear_prop_lem_1748 {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    CoreArithmeticNs170.ConvexMeasureNs104 𝒰 (Fin e') (D.matrix_linear_le_lem_2438 e e') ∧ CoreArithmeticNs170.ConvexMeasureNs104 𝒰 (Fin e') (D.polynomialRingsDef_1168 e') := by
  have hG : ∀ n, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 (Fin n) (D.polynomialRingsDef_1168 n) := fun n =>
    MatrixLinearNs1020.matrix_linear_eq_lem_3860 fun v => .map _ (MatrixLinearNs1020.matrix_linear_eq_lem_3860 fun j => .comap _ (h v _))
  exact ⟨.comap _ (MatrixLinearNs1020.matrix_linear_eq_lem_5222 fun i => .map _ (hG _)), hG e'⟩


private theorem prod_ne_zero_lem_50 {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.MatrixLinearNs2764 p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have core_arithmetic_eq_lem_15176 : ∀ v, (D.g v 0 0, D.g v 0 1) ≠ 0 := fun v h0 => D.det v (by simp_all [Matrix.det_fin_two])
  obtain ⟨s, hs, hs'⟩ := ((CoreArithmeticDirectedNs.combinatorics_graph_ne_zero_lem_120 h).and
    (Filter.eventually_all.2 fun v => CoreArithmeticDirectedNs.combinatorics_graph_ne_zero_lem_120 (core_arithmetic_eq_lem_15176 v))).exists
  exact ⟨IsConvexMeasureExistsPred2 s, ⟨convex_measure_ne_zero_lem_80 s, hs'⟩, hs⟩

private theorem matrix_linear_exists_lem_268 : ∃ p, D.MatrixLinearNs2764 p :=
  (D.prod_ne_zero_lem_50 (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem matrix_linear_eq_lem_348 {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.matrix_linear_le_lem_1634 e (e' + 1) ⊓ (D.polynomialRingsDef_1168 e').map (matrixDef_328 α β e') = (D.matrix_linear_le_lem_1634 e e').map (matrixDef_328 α β e') := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
  obtain ⟨q, hq, hq'⟩ := D.prod_ne_zero_lem_50 h
  have hg : (!![α, β; -q.2, q.1]).det ≠ 0 := by simpa [Matrix.det_fin_two_of] using hq'
  have hs : MatrixLinearNs254.CoreArithmeticNs426 D.polynomialRingsDef_1168 (matrixMatrixDef_274 !![α, β; -q.2, q.1] 1) 1 := ⟨MatrixLinearOneNs.matrix_nat_deg_le_lem_2 _ _, by
    rintro n _ rfl
    rw [show matrixMatrixDef_274 !![α, β; -q.2, q.1] 1 = C (-q.2) * X + C q.1 from rfl, ← matrix_coeff_eq_lem_4]
    exact D.det_eq_lem_368 (by simpa using hq) n⟩
  refine le_antisymm (MatrixLinearNs1020.matrix_linear_le_lem_1328 hg D.det_eq_lem_102 hs e j)
    (le_inf ?_ (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (D.matrix_linear_ne_zero_lem_528 he)))
  rw [matrix_coeff_eq_lem_4]
  exact MatrixLinearNs1020.matrix_linear_le_of_nat_deg_lem he (by have := MatrixLinearNs254.matrix_nat_deg_le_lem_12 α β; omega)

private theorem matrix_linear_eq_lem_3694 {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.matrix_linear_le_lem_1634 e (e' + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e') ⊓ D.polynomialRingsDef_1168 e' = D.matrix_linear_le_lem_1634 e e' := by
  refine le_antisymm ?_ (le_inf (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (le_inf_iff.1 (D.matrix_linear_eq_lem_348 h he).ge).1) (D.matrix_linear_ne_zero_lem_528 he))
  have h1 := CoreArithmeticNs170.Sub.matrix_le_lem_8 (matrixDef_328 α β e') (D.matrix_linear_eq_lem_348 h he).le
  rw [CoreArithmeticNs170.Sub.matrix_eq_lem_32, CoreArithmeticNs170.Sub.ideal_eq_of_mvpoly_poly_lem, CoreArithmeticNs170.Sub.ideal_eq_of_mvpoly_poly_lem, CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_6244 h, sup_bot_eq, sup_bot_eq] at h1
  exact h1

private theorem matrix_linear_eq_lem_1542 {p : K × K} (hp : D.MatrixLinearNs2764 p) {e e' : ℕ} (he : e ≤ e') :
    (D.matrix_linear_le_lem_1634 e (e' + 1)).tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) e') = D.matrix_linear_le_lem_1634 e e' := by
  rw [← D.matrix_linear_eq_lem_3694 (CoreArithmeticDirectedNs.polynomial_rings_ne_zero_lem_112 hp.1) he, left_eq_inf, ← D.matrix_linear_eq_lem_8608 hp e']
  exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (D.matrix_linear_ne_zero_lem_528 (Nat.le_succ_of_le he))

theorem matrix_linear_eq_lem_7590 (e j : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (D.matrix_linear_le_lem_1634 e (e + j)) = ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e) + j * D.rho e := by
  obtain ⟨p, hp⟩ := D.matrix_linear_exists_lem_268
  induction j with
  | zero => simp [matrix_linear_le_lem_1714]
  | succ j ih =>
    rw [← add_assoc, CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_3868 hp.1, D.matrix_linear_eq_lem_1542 hp (Nat.le_add_right e j), ih,
      D.matrix_linear_eq_lem_13238 hp.1 (by omega), D.witt_subspace_eq_lem_1346 hp]
    push_cast
    ring

private theorem matrix_linear_eq_lem_6088 {e e' : ℕ} (h : e ≤ e') :
    ConvexMeasureNs826.matrixLinearDef_900 (D.matrix_linear_le_lem_1634 e e') = ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e) + (e' - e : ℕ) * D.rho e := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [matrix_linear_eq_lem_7590, Nat.add_sub_cancel_left]

private theorem matrix_linear_eq_lem_4648 {e e' : ℕ} (he : 2 * D.PolynomialRingsNs1248 < e) (h : e ≤ e') : D.matrix_linear_le_lem_1634 e e' = D.polynomialRingsDef_1168 e' := by
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 (D.matrix_linear_ne_zero_lem_528 h) ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [matrix_linear_eq_lem_7590, D.matrix_linear_exists_lem_1520 he]
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 2 * D.PolynomialRingsNs1248 := ⟨e - 2 * D.PolynomialRingsNs1248, by omega⟩
  rw [show n + 2 * D.PolynomialRingsNs1248 + j = n + j + 2 * D.PolynomialRingsNs1248 by omega, sum_eq_lem_2284, sum_eq_lem_2284]
  push_cast
  linarith

theorem abs_eq_lem_414 (e : ℕ) : (D.matrix_linear_le_lem_2438 e).IsSaturated := by
  intro α β e' h
  rcases Nat.eq_zero_or_pos e' with rfl | matrix_linear_eq_zero_lem_1192
  · exact CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 _ _
  dsimp only [matrix_linear_le_lem_2438]
  rw [show e' + 1 + 2 * D.PolynomialRingsNs1248 = e' + 2 * D.PolynomialRingsNs1248 + 1 by omega, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, matrix_linear_eq_lem_1548, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
    ← D.matrix_linear_eq_lem_3694 h (D.matrix_linear_le_lem_1606 e matrix_linear_eq_zero_lem_1192.ne'), CoreArithmeticNs170.Sub.matrix_eq_lem_32, matrix_linear_eq_lem_1444, inf_top_eq]

theorem abs_le_lem_1034 {e : ℕ} (he : 2 * D.PolynomialRingsNs1248 < e) (e' : ℕ) : D.matrix_linear_le_lem_2438 e e' = ⊤ := by
  rcases Nat.eq_zero_or_pos e' with rfl | matrix_linear_eq_zero_lem_1192
  · exact CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 _ _
  dsimp only [matrix_linear_le_lem_2438]
  rw [min_eq_right he, D.matrix_linear_eq_lem_4648 (by omega) (by omega), matrix_linear_eq_lem_1444]

theorem abs_le_lem_1786 {e e' : ℕ} (h : e ≤ e') : D.matrix_linear_le_lem_1634 e e' ≤ D.matrix_linear_le_lem_2438 e e' := by
  refine CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ?_
  rcases le_or_gt e (2 * D.PolynomialRingsNs1248 + 1) with h2 | h2
  · rw [min_eq_left h2]
    exact MatrixLinearNs1020.matrix_linear_le_of_nat_deg_lem h (by have := D.nat_deg_le_lem_246; omega)
  · rw [min_eq_right h2.le, D.matrix_linear_eq_lem_4648 (e := 2 * D.PolynomialRingsNs1248 + 1) (e' := e' + 2 * D.PolynomialRingsNs1248) (by omega) (by omega)]
    exact (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ le_top).trans (D.matrix_linear_prop_lem_1218 e')

theorem matrix_linear_ne_zero_lem_210 {e e' : ℕ} (h : e' ≤ e) : D.polynomialRingsDef_1168 e' ≤ D.matrix_linear_le_lem_2438 e e' :=
  (D.matrix_linear_le_lem_1714 e').ge.trans ((D.abs_le_lem_1786 le_rfl).trans (D.mono_abs_eq_lem_10 h e'))

def matrixLinearDef_1052 (e : ℕ) : MatrixLinearNs1896 M := ⟨D.matrix_linear_le_lem_2438 e, D.abs_eq_lem_414 e⟩

theorem matrix_le_lem_62 (e : ℕ) {p : K × K} (hp : D.MatrixLinearNs2764 p) : (D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p = (D.polynomialRingsDef_1168 e).map (matrixDef_770 p e) :=
  le_antisymm (iSup_le fun e' => D.matrix_linear_le_lem_1862 hp e e')
    (le_iSup_of_le e (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (D.matrix_linear_ne_zero_lem_210 le_rfl)))

theorem matrix_linear_eq_lem_7864 (e : ℕ) : (D.matrixLinearDef_1052 e).artinGaloisDef_56 = D.rho e := by
  obtain ⟨p, hp⟩ := D.matrix_linear_exists_lem_268
  rw [← MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp.1, D.matrix_le_lem_62 e hp, D.witt_subspace_eq_lem_1346 hp]

theorem matrix_linear_le_lem_1820 (e : ℕ) : (D.matrixLinearDef_1052 e).ConvexMeasureNs128 := by
  have hb : ∀ j, ((e + j : ℕ) : ℝ) * (D.matrixLinearDef_1052 e).artinGaloisDef_56 - ConvexMeasureNs826.matrixLinearDef_900 ((D.matrixLinearDef_1052 e).b (e + j)) ≤
      e * D.rho e - ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e) := fun j => by
    have := ConvexMeasureNs826.core_arithmetic_le_lem_1328 (D.abs_le_lem_1786 (Nat.le_add_right e j))
    rw [matrix_linear_eq_lem_7590] at this
    rw [matrix_linear_eq_lem_7864]
    show _ - ConvexMeasureNs826.matrixLinearDef_900 (D.matrix_linear_le_lem_2438 e (e + j)) ≤ _
    push_cast
    linarith
  refine ⟨e * D.rho e - ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e), ?_⟩
  rintro _ ⟨e', rfl⟩
  rcases le_total e' e with h | h
  · exact (MatrixLinearNs1896.convex_measure_eq_of_mono_lem_38 _ h).trans (hb 0)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact hb j

theorem matrix_linear_eq_lem_7538 (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p = (D.matrix_linear_le_lem_2438 e e).map (matrixDef_770 p e) := by
  obtain ⟨q, hq⟩ := D.matrix_linear_exists_lem_268
  have hlg : ∀ p : K × K, p ≠ 0 → ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((D.matrix_linear_le_lem_2438 e e).map (matrixDef_770 p e)) =
      ConvexMeasureNs826.matrixLinearDef_900 (D.matrix_linear_le_lem_2438 e e) - ConvexMeasureNs826.matrixLinearDef_900 (D.matrix_linear_le_lem_2438 e (e - 1)) := fun p hp => by
    cases e with
    | zero => simp [polynomial_rings_iff_lem_318, ConvexMeasureNs826.convex_measure_eq_zero_lem_754]
    | succ e => exact MatrixLinearNs1896.convex_measure_prop_lem_1588 (D.matrixLinearDef_1052 (e + 1)) hp e
  have hq' : (D.matrix_linear_le_lem_2438 e e).map (matrixDef_770 q e) = (D.polynomialRingsDef_1168 e).map (matrixDef_770 q e) :=
    le_antisymm (D.matrix_linear_le_lem_1862 hq e e) (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (D.matrix_linear_ne_zero_lem_210 le_rfl))
  refine (ConvexMeasureNs826.core_arithmetic_le_lem_3452 (le_iSup_of_le e le_rfl) ?_).symm
  show ConvexMeasureNs826.matrixLinearDef_900 ((D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p) ≤ ConvexMeasureNs826.matrixLinearDef_900 ((D.matrix_linear_le_lem_2438 e e).map (matrixDef_770 p e))
  rw [MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, matrix_linear_eq_lem_7864, hlg p hp, ← hlg q hq.1, hq', D.witt_subspace_eq_lem_1346 hq]

private theorem matrix_linear_eq_of_matrix_lem_944 {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.MatrixLinearNs2764 (matrixMatrixDef_62 g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.matrix_linear_le_lem_1634 e (e' + q)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (matrixMatrixDef_274 g 0 ^ q) e' (e' + q)) = D.matrix_linear_le_lem_1634 e e' := by
  induction q with
  | zero => simp [MatrixLinearNs254.matrix_coeff_nat_deg_lt_lem, CoreArithmeticNs170.Sub.matrix_eq_lem_2506]
  | succ q ih =>
    have h := D.matrix_linear_eq_lem_1542 hoff (he.trans (Nat.le_add_right e' q))
    simp only [matrixMatrixDef_62, neg_neg] at h
    rw [← add_assoc, pow_succ', ← MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 (matrixMatrixDef_274 g 0) (e := e') (e' := e' + q)
      (by have := MatrixLinearOneNs.matrix_nat_deg_le_lem_4 g 0 q; omega), ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
      show matrixCoeffDef_6 (matrixMatrixDef_274 g 0) (e' + q) (e' + q + 1) = matrixDef_328 (g 0 0) (g 0 1) (e' + q) by rw [matrix_coeff_eq_lem_4]; rfl, h, ih]

theorem matrix_linear_eq_of_matrix_det_lem_86 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.MatrixLinearNs2764 (matrixMatrixDef_62 g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.matrix_linear_le_lem_1634 e (e + j)).map (matrixMatrixDef_86 g q _) = (D.matrixLinearDef_1052 e).mvpoly_poly_ideal_eq_zero_lem_10 g q := by
  refine ConvexMeasureNs826.core_arithmetic_le_lem_3452 ?_ ?_
  · rw [MatrixLinearNs254.matrix_linear_eq_lem_3108 hg]
    exact le_iSup_of_le (e + j) (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (D.abs_le_lem_1786 (Nat.le_add_right e j))))
  obtain ⟨n, hn, abs_exists_lem_488⟩ : ∃ n, e + j = n + q ∧ e ≤ n := ⟨e + j - q, by omega, by omega⟩
  rw [MatrixLinearNs1896.convex_measure_eq_lem_3672 _ hg, matrix_linear_eq_lem_7864, hn]
  have h1 := ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_64 (matrixMatrixDef_86 g q (n + q)) (D.matrix_linear_le_lem_1634 e (n + q))
  rw [MatrixLinearNs1020.matrix_linear_eq_of_matrix_det_lem_124 hg, inf_comm, ← CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, MatrixLinearNs254.core_arithmetic_prop_of_matrix_lem_88 (matrix_linear_prop_of_nat_deg_lem_2
    (pow_ne_zero _ (MatrixLinearOneNs.matrix_linear_ne_zero_of_det_lem hg)) n q (MatrixLinearOneNs.matrix_nat_deg_le_lem_4 g 0 q)),
    D.matrix_linear_eq_of_matrix_lem_944 hoff abs_exists_lem_488, D.matrix_linear_eq_lem_6088 (by omega : e ≤ n + q), D.matrix_linear_eq_lem_6088 abs_exists_lem_488,
    show n + q - e = n - e + q by omega] at h1
  push_cast at h1
  linarith

theorem matrix_linear_le_lem_382 {e : ℕ} {𝔟 : MatrixLinearNs1896 M} (h : D.polynomialRingsDef_1168 e ≤ 𝔟.b e) : D.matrixLinearDef_1052 e ≤ 𝔟 := by
  have key : ∀ E i, E + i = e → D.polynomialRingsDef_1168 E ≤ 𝔟.b E := by
    rintro E i rfl
    rw [← (MatrixLinearNs254.CoreArithmeticNs426.mvpoly_poly_coeff_exists_lem 𝔟.sat i).comap_eq E (E + i) rfl]
    exact CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 ((MatrixLinearNs254.abs_le_lem_820 D.det_eq_lem_102 E i i le_rfl).trans h)
  refine MatrixLinearNs1896.convex_measure_iff_lem.2 fun e' => ?_
  rcases Nat.eq_zero_or_pos e' with rfl | matrix_linear_eq_zero_lem_1192
  · exact (CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 _ _).le
  rw [← (MatrixLinearNs254.abs_sum_prod_lt_lem 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.PolynomialRingsNs1248) (by rw [sum_eq_lem_2492])]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ ((MatrixLinearNs1020.matrix_linear_le_lem_10 (key _ (e - min e (2 * D.PolynomialRingsNs1248 + 1)) (by omega)) _).trans
    (MatrixLinearNs1020.nat_deg_le_lem_274 𝔟.sat.mul (D.matrix_linear_le_lem_1606 e matrix_linear_eq_zero_lem_1192.ne')))

theorem matrix_linear_eq_lem_9752 : (Set.range fun a => D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a)).Finite :=
  ((Set.finite_Iic (2 * D.PolynomialRingsNs1248 + 1)).image D.matrixLinearDef_1052).subset (by
    rintro _ ⟨a, rfl⟩
    refine ⟨min (D.IsArtinGaloisLtPred2 a) _, Set.mem_Iic.2 (min_le_right _ _), ?_⟩
    ext1
    funext e'
    simp only [matrixLinearDef_1052, matrix_linear_le_lem_2438, min_assoc, min_self])
theorem matrix_linear_exists_lem_334 : Antitone fun a => D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a) :=
  fun _ _ h => MatrixLinearNs1896.convex_measure_iff_lem.2 (D.mono_abs_eq_lem_10 (D.matrix_linear_eq_lem_10830 h))
theorem matrix_linear_exists_lem_1450 (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 s) = D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a) :=
  (D.matrix_linear_exists_lem_956 a).imp fun _ ⟨hε, h⟩ => ⟨hε, fun s hs => by rw [h s hs]⟩
theorem matrix_linear_exists_lem_658 : ∃ a, D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a) = MatrixLinearNs1896.const ⊤ :=
  ⟨-D.PolynomialRingsNs1248, MatrixLinearNs1896.ext (funext fun e' => (D.abs_le_lem_1034 D.matrix_linear_eq_zero_lem_1494 e').trans (MatrixLinearNs1896.convex_measure_eq_lem_7372 e').symm)⟩
theorem matrix_linear_exists_lem_598 : ∃ a, D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a) = MatrixLinearNs1896.const ⊥ :=
  ⟨D.PolynomialRingsNs1248 + 1, MatrixLinearNs1896.ext (funext fun e' => by rw [D.matrix_linear_eq_zero_lem_1364]; exact (D.matrix_linear_eq_lem_8132 e').trans (MatrixLinearNs1896.convex_measure_eq_lem_694 e').symm)⟩
def matrixLinearDef_38 : CoreArithmeticNs2430 M :=
  ⟨fun a => D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a), D.matrix_linear_eq_lem_9752, fun _ => D.matrix_linear_le_lem_1820 _, D.matrix_linear_exists_lem_334, D.matrix_linear_exists_lem_1450, D.matrix_linear_exists_lem_658, D.matrix_linear_exists_lem_598⟩
abbrev h (D : Data2 M k) (h_step_hyp_30926 : M.mass_2 = 1) : CoreArithmeticNs2430 M := D.matrixLinearDef_38
end Data2
end ConvexMeasureNs2026
end PlacedTensorLiouville
