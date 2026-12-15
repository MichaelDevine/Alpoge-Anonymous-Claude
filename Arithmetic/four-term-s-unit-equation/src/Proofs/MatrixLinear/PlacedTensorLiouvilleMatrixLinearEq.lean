module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleData2
import Proofs.MatrixLinear.PlacedTensorLiouvilleComplexAnalyticMem
import Proofs.MatrixLinear.PlacedTensorLiouvillePairMatrixLinearEq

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

private theorem sum_eq_lem_2492 : 2 * D.PolynomialRingsNs1248 = ∑ v, 2 * D.R v := Finset.mul_sum _ _ _

theorem det_eq_lem_26 (e : ℕ) : D.polynomialRingsDef_1168 e = ⨅ v, (matrixDef_52 (D.z v) (D.R v)).tensorLiouvilleDef_10 (matrixMatrixDef_86 (D.g v) (2 * D.R v) e) :=
  iInf_congr fun v => MatrixLinearNs1020.matrix_linear_eq_of_det_mono_lem_6 (D.det v) (D.matrix_linear_eq_of_mono_lem v) (q := 2 * D.R v)
    (by rw [← (D.int v).2.1]; congr 1; push_cast; ring) e

theorem det_eq_lem_102 : ConvexMeasureNs1988.ConvexMeasureNs82 D.polynomialRingsDef_1168 := fun α β e => le_iInf fun v =>
  (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (iInf_le _ v)).trans (MatrixLinearNs1020.det_mono_ne_zero_lem_2 (D.det v) (D.matrix_linear_eq_of_mono_lem v) α β e)

theorem det_eq_lem_368 {α β : K} (h : D.MatrixLinearNs2764 (β, -α)) (e : ℕ) : (D.polynomialRingsDef_1168 (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e) = D.polynomialRingsDef_1168 e := by
  rw [matrix_linear_eq_lem_5624, matrix_linear_eq_lem_5624, ConvexMeasureNs826.convex_measure_eq_of_matrix_lem_6]
  exact iInf_congr fun v => MatrixLinearNs1020.matrix_linear_eq_of_det_mono_lem (D.det v) (D.matrix_linear_eq_of_mono_lem v)
    (by simpa [matrix_linear_prop_of_mvpoly_poly_lem_16, sub_eq_add_neg] using h.2 v) e

private theorem matrix_linear_eq_lem_8608 {p : K × K} (hp : D.MatrixLinearNs2764 p) (e : ℕ) :
    (D.polynomialRingsDef_1168 (e + 1)).tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) e) = D.polynomialRingsDef_1168 e := by
  have h := D.det_eq_lem_368 (α := -p.2) (β := p.1) (by simpa using hp) e
  have neg : matrixDef_328 p.2 (-p.1) e = (-1 : K) • matrixDef_328 (-p.2) p.1 e := by
    ext i j
    simp only [matrixDef_328, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  rw [neg, CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_1384 isUnit_one.neg, h]

private theorem nat_deg_le_lem_246 : D.matrix_linear_le_lem_1336.natDegree ≤ 2 * D.PolynomialRingsNs1248 := by
  rw [sum_eq_lem_2492]
  exact (natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => MatrixLinearOneNs.matrix_nat_deg_le_lem_4 _ _ _)

private theorem det_eq_lem_78 (e : ℕ) : CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (matrixCoeffDef_6 D.matrix_linear_le_lem_1336 e (e + 2 * D.PolynomialRingsNs1248)) ⊥ = ⊥ :=
  matrix_linear_prop_of_nat_deg_lem_2 (MatrixLinearNs254.abs_prod_ne_zero_lem _ D.det) e _ D.nat_deg_le_lem_246

private theorem matrix_linear_prop_lem_562 (e : ℕ) :
    CoreArithmeticNs170.Sub.map (M := M.toCoreArithmeticNs170) (MatrixLinearNs254.IsMatrixEqPred48 D.g (fun v => 2 * D.R v) (e + 2 * D.PolynomialRingsNs1248)) ⊤ = ⊤ ∧
      CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (M := M.toCoreArithmeticNs170) (MatrixLinearNs254.IsMatrixEqPred48 D.g (fun v => 2 * D.R v) (e + 2 * D.PolynomialRingsNs1248)) ⊥ =
        CoreArithmeticNs170.Sub.map (matrixCoeffDef_6 D.matrix_linear_le_lem_1336 e (e + 2 * D.PolynomialRingsNs1248)) ⊤ := by
  rw [sum_eq_lem_2492]
  exact matrix_sum_prop_of_det_lem D.g D.det D.IsMatrixLePred24 (fun v => 2 * D.R v) e

private theorem prime_eq_lem_214 (e : ℕ) : D.polynomialRingsDef_1168 e = (MatrixLinearNs254.IsSumEqPred56 (fun v => 2 * D.R v) fun v =>
    matrixDef_52 (D.z v) (D.R v)).tensorLiouvilleDef_10 (MatrixLinearNs254.IsMatrixEqPred48 D.g (fun v => 2 * D.R v) e) := by
  rw [MatrixLinearNs254.matrix_linear_eq_lem_3494, det_eq_lem_26]

theorem matrix_linear_prop_lem_1218 (e : ℕ) :
    CoreArithmeticNs170.Sub.map (M := M.toCoreArithmeticNs170) (matrixCoeffDef_6 D.matrix_linear_le_lem_1336 e (e + 2 * D.PolynomialRingsNs1248)) ⊤ ≤ D.polynomialRingsDef_1168 (e + 2 * D.PolynomialRingsNs1248) := by
  rw [← (D.matrix_linear_prop_lem_562 e).2, prime_eq_lem_214]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ bot_le

private theorem matrix_linear_eq_lem_1444 (e : ℕ) : (D.polynomialRingsDef_1168 (e + 2 * D.PolynomialRingsNs1248)).tensorLiouvilleDef_10 (matrixCoeffDef_6 D.matrix_linear_le_lem_1336 e (e + 2 * D.PolynomialRingsNs1248)) = ⊤ :=
  top_unique (CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (D.matrix_linear_prop_lem_1218 e))

private theorem polynomial_rings_iff_lem_318 (p : K × K) (A : M.Sub (Fin 0)) : A.map (matrixDef_770 p 0) = ⊥ := by
  rw [CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 A ⊥, CoreArithmeticNs170.Sub.matrix_eq_lem_58]

theorem witt_subspace_eq_lem_1346 {p : K × K} (hp : D.MatrixLinearNs2764 p) (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (M := M) ((D.polynomialRingsDef_1168 e).map (matrixDef_770 p e)) = D.rho e := by
  rcases e with _ | e
  · rw [polynomial_rings_iff_lem_318, ConvexMeasureNs826.convex_measure_eq_zero_lem_754, rho, sub_self]
  · rw [rho, CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_3868 hp.1 (D.polynomialRingsDef_1168 (e + 1)), D.matrix_linear_eq_lem_8608 hp, Nat.add_sub_cancel, add_sub_cancel_right]

theorem mono_sum_eq_lem_2 {p : K × K} (hp : p ≠ 0) : Monotone fun e => (D.polynomialRingsDef_1168 e).map (matrixDef_770 p e) :=
  CoreArithmeticDirectedNs.coeff_eq_lem_284 D.det_eq_lem_102 hp

private theorem sum_eq_lem_2508 (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 (e + 2 * D.PolynomialRingsNs1248)) = e * M.mass_2 + ∑ v, ((D.z v).integrable_integral_eq_of_tendsto_lem + D.R v * M.mass_2) := by
  obtain ⟨combinatorics_graph_eq_lem_462, ker⟩ := D.matrix_linear_prop_lem_562 e
  rw [MatrixLinearNs254.matrix_linear_eq_of_matrix_lem_210 (D.det_eq_lem_78 e) ker, matrix_linear_eq_lem_1444, prime_eq_lem_214, CoreArithmeticNs170.Sub.matrix_linear_eq_lem_28, combinatorics_graph_eq_lem_462,
    top_inf_eq, MatrixLinearNs254.sum_eq_lem_1384, ConvexMeasureNs826.card_eq_lem_38, Fintype.card_fin, add_comm]
  refine congrArg _ (Finset.sum_congr rfl fun v _ => ?_)
  rw [(D.int v).integral_eq_lem_234, matrixDef_52, sum_eq_lem_2432, Finset.sum_range]

private theorem matrix_linear_exists_lem_1520 {e : ℕ} (he : 2 * D.PolynomialRingsNs1248 < e) : D.rho e = M.mass_2 := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 + 2 * D.PolynomialRingsNs1248 := ⟨e - 1 - 2 * D.PolynomialRingsNs1248, by omega⟩
  rw [rho, show d + 1 + 2 * D.PolynomialRingsNs1248 - 1 = d + 2 * D.PolynomialRingsNs1248 by omega, sum_eq_lem_2508, sum_eq_lem_2508]
  push_cast
  ring

theorem sum_eq_lem_690 {p : K × K} (hp : D.MatrixLinearNs2764 p) {e : ℕ} (he : 2 * D.PolynomialRingsNs1248 < e) : (D.polynomialRingsDef_1168 e).map (matrixDef_770 p e) = ⊤ :=
  MatrixLinearNs254.matrix_linear_eq_lem_3872 le_top ((D.witt_subspace_eq_lem_1346 hp e).trans (D.matrix_linear_exists_lem_1520 he)).ge

theorem sum_eq_lem_2284 (e : ℕ) :
    ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 (e + 2 * D.PolynomialRingsNs1248)) = e * M.mass_2 + ∑ v, ((D.z v).integrable_integral_eq_of_tendsto_lem + D.R v * M.mass_2) := D.sum_eq_lem_2508 e

private theorem matrix_linear_eq_lem_10830 : Antitone D.IsArtinGaloisLtPred2 := fun _ _ h =>
  Int.toNat_le_toNat (by have := Int.ceil_mono h; omega)

private theorem matrix_linear_exists_lem_956 (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.IsArtinGaloisLtPred2 s = D.IsArtinGaloisLtPred2 a := by
  refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => ?_⟩
  rw [IsArtinGaloisLtPred2, IsArtinGaloisLtPred2, Int.ceil_eq_iff.2 ⟨by simpa using hs.1, hs.2.trans (Int.le_ceil a)⟩]

private theorem matrix_linear_eq_zero_lem_1494 : 2 * D.PolynomialRingsNs1248 < D.IsArtinGaloisLtPred2 (-D.PolynomialRingsNs1248) := by
  rw [IsArtinGaloisLtPred2, Int.ceil_neg, Int.floor_natCast]
  omega

private theorem matrix_linear_eq_zero_lem_1364 : D.IsArtinGaloisLtPred2 (D.PolynomialRingsNs1248 + 1) = 0 := by
  rw [IsArtinGaloisLtPred2, Int.ceil_add_one, Int.ceil_natCast]
  omega

theorem matrix_linear_eq_lem_9536 (p : K × K) (hp : D.MatrixLinearNs2764 p) : ConvexMeasureRingNs fun a => (D.polynomialRingsDef_1168 (D.IsArtinGaloisLtPred2 a)).map (matrixDef_770 p _) := by
  refine ConvexMeasureRingNs.convex_measure_prop_lem_4 (fun a b h => D.mono_sum_eq_lem_2 hp.1 (D.matrix_linear_eq_lem_10830 h)) (fun a => ?_)
    ⟨_, D.sum_eq_lem_690 hp D.matrix_linear_eq_zero_lem_1494⟩ ⟨D.PolynomialRingsNs1248 + 1, by rw [matrix_linear_eq_zero_lem_1364, polynomial_rings_iff_lem_318]⟩
  obtain ⟨ε, hε, h⟩ := D.matrix_linear_exists_lem_956 a
  exact ⟨ε, hε, fun s hs => by rw [h s hs]⟩
open Classical in
def convex_measure_eq_lem_120 (p : K × K) : M.F := if hp : D.MatrixLinearNs2764 p then (D.matrix_linear_eq_lem_9536 p hp).convexMeasureDef_370 else 0
theorem matrix_linear_eq_lem_7882 {p : K × K} (hp : D.MatrixLinearNs2764 p) (a : ℝ) : (D.convex_measure_eq_lem_120 p).step a = (D.polynomialRingsDef_1168 (D.IsArtinGaloisLtPred2 a)).map (matrixDef_770 p _) := by
  simp [convex_measure_eq_lem_120, hp]

theorem matrix_linear_le_lem_1714 (e : ℕ) : D.matrix_linear_le_lem_1634 e e = D.polynomialRingsDef_1168 e := MatrixLinearNs1020.matrix_linear_eq_zero_lem_904 _
theorem matrix_linear_ne_zero_lem_528 {e e' : ℕ} (h : e ≤ e') : D.matrix_linear_le_lem_1634 e e' ≤ D.polynomialRingsDef_1168 e' := MatrixLinearNs1020.nat_deg_le_lem_274 D.det_eq_lem_102 h

private theorem matrix_linear_eq_lem_13238 {p : K × K} (hp : p ≠ 0) {e e' : ℕ} (h : e ≤ e') :
    (D.matrix_linear_le_lem_1634 e e').map (matrixDef_770 p e') = (D.polynomialRingsDef_1168 e).map (matrixDef_770 p e) := MatrixLinearNs1020.matrix_linear_eq_lem_5848 hp h

private theorem matrix_linear_exists_lem_578 {e e' E : ℕ} (h : e ≤ e') (h' : e' ≤ E) : D.matrix_linear_le_lem_1634 e E ≤ D.matrix_linear_le_lem_1634 e' E :=
  (MatrixLinearNs1020.matrix_linear_exists_lem_1334 h h').trans (MatrixLinearNs1020.matrix_linear_le_lem_10 (D.matrix_linear_ne_zero_lem_528 h) E)

variable [Infinite K]

private theorem prod_ne_zero_lem_50 {α β : K} (h : (α, β) ≠ 0) : ∃ p, D.MatrixLinearNs2764 p ∧ α * p.1 + β * p.2 ≠ 0 := by
  have : Infinite (OnePoint K) := .of_injective _ OnePoint.coe_injective
  have nodes : ∀ᶠ s : OnePoint K in cofinite, ∀ v, D.matrix_linear_prop_of_mvpoly_poly_lem_16 v (IsConvexMeasureExistsPred2 s) ≠ 0 :=
    eventually_all.2 fun v => CoreArithmeticDirectedNs.combinatorics_graph_ne_zero_lem_120 fun h => D.det v (by
      obtain ⟨h₀, h₁⟩ := Prod.mk_eq_zero.1 h
      simp [Matrix.det_fin_two, h₀, h₁])
  obtain ⟨s, hs, hl⟩ := (nodes.and (CoreArithmeticDirectedNs.combinatorics_graph_ne_zero_lem_120 h)).exists
  exact ⟨IsConvexMeasureExistsPred2 s, ⟨convex_measure_ne_zero_lem_80 s, hs⟩, hl⟩

private theorem matrix_linear_exists_lem_268 : ∃ p, D.MatrixLinearNs2764 p := (D.prod_ne_zero_lem_50 (α := 1) (β := 0) (by simp)).imp fun _ h => h.1

theorem matrix_linear_eq_lem_348 {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    D.matrix_linear_le_lem_1634 e (e' + 1) ⊓ (D.polynomialRingsDef_1168 e').map (matrixDef_328 α β e') = (D.matrix_linear_le_lem_1634 e e').map (matrixDef_328 α β e') := by
  refine le_antisymm ?_ (le_inf ?_ (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (D.matrix_linear_ne_zero_lem_528 he)))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le he
    obtain ⟨p, hp, hl⟩ := D.prod_ne_zero_lem_50 h
    refine MatrixLinearNs1020.matrix_linear_le_lem_1328 (g := !![α, β; p.2, -p.1]) (fun h₀ => hl ?_) D.det_eq_lem_102
      ⟨MatrixLinearOneNs.matrix_nat_deg_le_lem_2 _ _, ?_⟩ e j
    · rw [Matrix.det_fin_two_of] at h₀
      linear_combination -h₀
    · rintro d _ rfl
      exact (congrArg (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 · _) (matrix_coeff_eq_lem_4 p.2 (-p.1) d).symm).trans (D.matrix_linear_eq_lem_8608 hp d)
  · rw [matrix_coeff_eq_lem_4]
    exact MatrixLinearNs1020.matrix_linear_le_of_nat_deg_lem he (by have := MatrixLinearNs254.matrix_nat_deg_le_lem_12 α β; omega)

private theorem matrix_linear_eq_lem_3694 {α β : K} (h : (α, β) ≠ 0) {e e' : ℕ} (he : e ≤ e') :
    (D.matrix_linear_le_lem_1634 e (e' + 1)).tensorLiouvilleDef_10 (matrixDef_328 α β e') ⊓ D.polynomialRingsDef_1168 e' = D.matrix_linear_le_lem_1634 e e' := by
  have := congrArg (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 (matrixDef_328 α β e')) (D.matrix_linear_eq_lem_348 h he)
  rwa [CoreArithmeticNs170.Sub.matrix_eq_lem_32, CoreArithmeticNs170.Sub.ideal_eq_of_mvpoly_poly_lem, CoreArithmeticNs170.Sub.ideal_eq_of_mvpoly_poly_lem, CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_6244 h, sup_bot_eq, sup_bot_eq] at this

private theorem matrix_linear_eq_lem_1542 {p : K × K} (hp : D.MatrixLinearNs2764 p) {e e' : ℕ} (he : e ≤ e') :
    (D.matrix_linear_le_lem_1634 e (e' + 1)).tensorLiouvilleDef_10 (matrixDef_328 p.2 (-p.1) e') = D.matrix_linear_le_lem_1634 e e' := by
  rw [← D.matrix_linear_eq_lem_3694 (CoreArithmeticDirectedNs.polynomial_rings_ne_zero_lem_112 hp.1) he, left_eq_inf, ← D.matrix_linear_eq_lem_8608 hp]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (D.matrix_linear_ne_zero_lem_528 (he.trans e'.le_succ))

theorem matrix_linear_eq_lem_7590 (e j : ℕ) : ConvexMeasureNs826.matrixLinearDef_900 (D.matrix_linear_le_lem_1634 e (e + j)) = ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e) + j * D.rho e := by
  obtain ⟨p, hp⟩ := D.matrix_linear_exists_lem_268
  induction j with
  | zero => simpa using congrArg ConvexMeasureNs826.matrixLinearDef_900 (D.matrix_linear_le_lem_1714 e)
  | succ j ih =>
    rw [← add_assoc, CoreArithmeticDirectedNs.combinatorics_graph_eq_lem_3868 hp.1 (D.matrix_linear_le_lem_1634 e (e + j + 1)), D.matrix_linear_eq_lem_1542 hp (Nat.le_add_right e j), ih,
      D.matrix_linear_eq_lem_13238 hp.1 (by omega), D.witt_subspace_eq_lem_1346 hp]
    push_cast
    ring

private theorem matrix_linear_eq_lem_4648 {e e' : ℕ} (he : 2 * D.PolynomialRingsNs1248 < e) (h : e ≤ e') : D.matrix_linear_le_lem_1634 e e' = D.polynomialRingsDef_1168 e' := by
  refine MatrixLinearNs254.matrix_linear_eq_lem_3872 (D.matrix_linear_ne_zero_lem_528 h) (le_of_eq ?_)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [matrix_linear_eq_lem_7590, D.matrix_linear_exists_lem_1520 he]
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 2 * D.PolynomialRingsNs1248 := ⟨e - 2 * D.PolynomialRingsNs1248, by omega⟩
  rw [add_right_comm, sum_eq_lem_2284, sum_eq_lem_2284]
  push_cast
  ring

omit [Infinite K] in
private theorem matrix_linear_le_lem_1606 (e : ℕ) {e' : ℕ} (h : e' ≠ 0) : min e (2 * D.PolynomialRingsNs1248 + 1) ≤ e' + 2 * D.PolynomialRingsNs1248 := by omega

theorem abs_eq_lem_414 (e : ℕ) : (D.matrix_linear_le_lem_2438 e).IsSaturated := fun α β e' h => by
  rcases eq_or_ne e' 0 with rfl | matrix_linear_eq_zero_lem_1192
  · exact CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 _ _
  have deg := D.nat_deg_le_lem_246
  have lin := MatrixLinearNs254.matrix_nat_deg_le_lem_12 α β
  have comm : matrixCoeffDef_6 D.matrix_linear_le_lem_1336 (e' + 1) (e' + 2 * D.PolynomialRingsNs1248 + 1) * matrixDef_328 α β e' =
      matrixDef_328 α β (e' + 2 * D.PolynomialRingsNs1248) * matrixCoeffDef_6 D.matrix_linear_le_lem_1336 e' (e' + 2 * D.PolynomialRingsNs1248) := by
    rw [matrix_coeff_eq_lem_4, matrix_coeff_eq_lem_4, MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 _ (by omega), MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 _ (by omega),
      mul_comm D.matrix_linear_le_lem_1336]
  rw [matrix_linear_le_lem_2438, matrix_linear_le_lem_2438, add_right_comm e' 1, CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, comm, ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem,
    ← D.matrix_linear_eq_lem_3694 h (D.matrix_linear_le_lem_1606 e matrix_linear_eq_zero_lem_1192), CoreArithmeticNs170.Sub.matrix_eq_lem_32, matrix_linear_eq_lem_1444, inf_top_eq]

set_option linter.unusedSectionVars false in
theorem mono_abs_eq_lem_10 : Monotone D.matrix_linear_le_lem_2438 := fun e₁ e₂ h e' => by
  rcases eq_or_ne e' 0 with rfl | matrix_linear_eq_zero_lem_1192
  · exact (CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 _ _).le
  · exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ (D.matrix_linear_exists_lem_578 (min_le_min_right _ h) (D.matrix_linear_le_lem_1606 e₂ matrix_linear_eq_zero_lem_1192))

set_option linter.unusedSectionVars false in
theorem matrix_linear_eq_lem_8132 (e' : ℕ) : D.matrix_linear_le_lem_2438 0 e' = ⊥ := by
  have bot : D.matrix_linear_le_lem_1634 0 (e' + 2 * D.PolynomialRingsNs1248) = ⊥ :=
    (congrArg (MatrixLinearNs1020.submodule_abs_le_of_matrix_lem · _) (CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 (D.polynomialRingsDef_1168 0) ⊥)).trans (MatrixLinearNs1020.matrix_linear_le_lem_2266 _ _)
  rw [matrix_linear_le_lem_2438, Nat.zero_min, bot, det_eq_lem_78]

theorem abs_le_lem_1034 {e : ℕ} (he : 2 * D.PolynomialRingsNs1248 < e) (e' : ℕ) : D.matrix_linear_le_lem_2438 e e' = ⊤ := by
  rcases eq_or_ne e' 0 with rfl | matrix_linear_eq_zero_lem_1192
  · exact CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 _ _
  · rw [matrix_linear_le_lem_2438, D.matrix_linear_eq_lem_4648 (by omega) (D.matrix_linear_le_lem_1606 e matrix_linear_eq_zero_lem_1192), matrix_linear_eq_lem_1444]

theorem abs_le_lem_1786 {e e' : ℕ} (h : e ≤ e') : D.matrix_linear_le_lem_1634 e e' ≤ D.matrix_linear_le_lem_2438 e e' := by
  rcases lt_or_ge (2 * D.PolynomialRingsNs1248) e with he | he
  · exact le_top.trans_eq (D.abs_le_lem_1034 he e').symm
  · rw [matrix_linear_le_lem_2438, min_eq_left (he.trans (Nat.le_succ _))]
    exact CoreArithmeticNs170.Sub.matrix_iff_lem_18.1 (MatrixLinearNs1020.matrix_linear_le_of_nat_deg_lem h (by have := D.nat_deg_le_lem_246; omega))

theorem matrix_linear_ne_zero_lem_210 {e e' : ℕ} (h : e' ≤ e) : D.polynomialRingsDef_1168 e' ≤ D.matrix_linear_le_lem_2438 e e' :=
  (D.matrix_linear_le_lem_1714 e').ge.trans ((D.abs_le_lem_1786 le_rfl).trans (D.mono_abs_eq_lem_10 h e'))

omit [Infinite K] in
private theorem sum_prod_ne_zero_lem_16 {p : K × K} (hp : D.MatrixLinearNs2764 p) : MatrixLinearOneNs.val p (2 * D.PolynomialRingsNs1248) D.matrix_linear_le_lem_1336 ≠ 0 := by
  have prod : ∀ s : Finset (Fin k), MatrixLinearOneNs.val p (∑ v ∈ s, 2 * D.R v) (∏ v ∈ s, matrixMatrixDef_274 (D.g v) 0 ^ (2 * D.R v)) ≠ 0 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [MatrixLinearOneNs.coeff_prop_of_sum_lem_16]
    | insert v s core_arithmetic_eq_lem_15176 ih =>
      rw [Finset.sum_insert core_arithmetic_eq_lem_15176, Finset.prod_insert core_arithmetic_eq_lem_15176, MatrixLinearOneNs.artin_galois_mem_lem_24 p (MatrixLinearOneNs.matrix_nat_deg_le_lem_4 _ _ _)
        ((natDegree_prod_le _ _).trans (Finset.sum_le_sum fun v _ => MatrixLinearOneNs.matrix_nat_deg_le_lem_4 _ _ _)),
        MatrixLinearOneNs.polynomial_rings_eq_of_matrix_lem_194]
      exact mul_ne_zero (pow_ne_zero _ (hp.2 v)) ih
  rw [sum_eq_lem_2492]
  exact prod _

omit [Infinite K] in
private theorem matrix_linear_le_lem_1862 {p : K × K} (hp : D.MatrixLinearNs2764 p) (e e' : ℕ) :
    (D.matrix_linear_le_lem_2438 e e').map (matrixDef_770 p e') ≤ (D.polynomialRingsDef_1168 e).map (matrixDef_770 p e) := by
  rcases eq_or_ne e' 0 with rfl | matrix_linear_eq_zero_lem_1192
  · exact (polynomial_rings_iff_lem_318 p _).trans_le bot_le
  rw [← CoreArithmeticNs170.Sub.matrix_linear_eq_of_matrix_lem_842 (D.sum_prod_ne_zero_lem_16 hp).isUnit, ← MatrixLinearNs1020.matrix_linear_eq_of_nat_deg_lem_24 p D.nat_deg_le_lem_246 rfl,
    ← CoreArithmeticNs170.Sub.matrix_eq_lem_46]
  refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (CoreArithmeticNs170.Sub.matrix_le_lem_4 _ _)).trans ?_
  rw [D.matrix_linear_eq_lem_13238 hp.1 (D.matrix_linear_le_lem_1606 e matrix_linear_eq_zero_lem_1192)]
  exact D.mono_sum_eq_lem_2 hp.1 (min_le_left _ _)

private theorem matrix_linear_eq_lem_1952 {p : K × K} (hp : D.MatrixLinearNs2764 p) (e : ℕ) :
    (D.matrix_linear_le_lem_2438 e e).map (matrixDef_770 p e) = (D.polynomialRingsDef_1168 e).map (matrixDef_770 p e) :=
  (D.matrix_linear_le_lem_1862 hp e e).antisymm (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (D.matrix_linear_ne_zero_lem_210 le_rfl))

def matrixLinearDef_1052 (e : ℕ) : MatrixLinearNs1896 M := ⟨D.matrix_linear_le_lem_2438 e, D.abs_eq_lem_414 e⟩

private theorem matrix_linear_eq_lem_14002 (e : ℕ) {p : K × K} (hp : D.MatrixLinearNs2764 p) : (D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p = (D.polynomialRingsDef_1168 e).map (matrixDef_770 p e) :=
  le_antisymm (iSup_le (D.matrix_linear_le_lem_1862 hp e)) (le_iSup_of_le (α := M.Sub Unit) e (D.matrix_linear_eq_lem_1952 hp e).ge)

theorem matrix_linear_eq_lem_7864 (e : ℕ) : (D.matrixLinearDef_1052 e).artinGaloisDef_56 = D.rho e := by
  obtain ⟨p, hp⟩ := D.matrix_linear_exists_lem_268
  rw [← MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp.1, D.matrix_linear_eq_lem_14002 e hp, D.witt_subspace_eq_lem_1346 hp]

theorem matrix_linear_le_lem_1820 (e : ℕ) : (D.matrixLinearDef_1052 e).ConvexMeasureNs128 := by
  refine ⟨e * D.rho e - ConvexMeasureNs826.matrixLinearDef_900 (D.polynomialRingsDef_1168 e), Set.forall_mem_range.2 fun j => ?_⟩
  refine ((D.matrixLinearDef_1052 e).convex_measure_eq_of_mono_lem_38 (Nat.le_add_left j e)).trans ?_
  have low : ConvexMeasureNs826.matrixLinearDef_900 (D.matrix_linear_le_lem_1634 e (e + j)) ≤ ConvexMeasureNs826.matrixLinearDef_900 ((D.matrixLinearDef_1052 e).b (e + j)) :=
    ConvexMeasureNs826.core_arithmetic_le_lem_1328 (D.abs_le_lem_1786 (Nat.le_add_right e j))
  rw [matrix_linear_eq_lem_7590] at low
  simp only [matrix_linear_eq_lem_7864, Nat.cast_add]
  linarith

theorem matrix_linear_eq_lem_7538 (e : ℕ) {p : K × K} (hp : p ≠ 0) : (D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p = (D.matrix_linear_le_lem_2438 e e).map (matrixDef_770 p e) := by
  refine (MatrixLinearNs254.matrix_linear_eq_lem_3872 (le_iSup (α := M.Sub Unit) (fun e' => ((D.matrixLinearDef_1052 e).b e').map (matrixDef_770 p e')) e)
    (le_of_eq ?_)).symm
  obtain ⟨p', hp'⟩ := D.matrix_linear_exists_lem_268
  rw [show (⨆ e', _) = (D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p from rfl, MatrixLinearNs1896.convex_measure_ne_zero_lem_90 _ hp, matrix_linear_eq_lem_7864, ← D.witt_subspace_eq_lem_1346 hp', ← D.matrix_linear_eq_lem_1952 hp']
  rcases e with _ | e
  · rw [polynomial_rings_iff_lem_318, polynomial_rings_iff_lem_318]
  · exact ((D.matrixLinearDef_1052 _).convex_measure_prop_lem_1588 hp'.1 e).trans ((D.matrixLinearDef_1052 _).convex_measure_prop_lem_1588 hp e).symm

theorem matrix_le_lem_62 (e : ℕ) {p : K × K} (hp : D.MatrixLinearNs2764 p) : (D.matrixLinearDef_1052 e).convex_measure_eq_lem_120 p = (D.polynomialRingsDef_1168 e).map (matrixDef_770 p e) :=
  D.matrix_linear_eq_lem_14002 e hp

private theorem matrix_linear_eq_of_matrix_lem_944 {g : Matrix (Fin 2) (Fin 2) K} (hoff : D.MatrixLinearNs2764 (matrixMatrixDef_62 g)) {e e' : ℕ} (he : e ≤ e')
    (q : ℕ) : (D.matrix_linear_le_lem_1634 e (e' + q)).tensorLiouvilleDef_10 (matrixCoeffDef_6 (matrixMatrixDef_274 g 0 ^ q) e' (e' + q)) = D.matrix_linear_le_lem_1634 e e' := by
  induction q with
  | zero => exact (congrArg (CoreArithmeticNs170.Sub.tensorLiouvilleDef_10 · _) (MatrixLinearNs254.matrix_coeff_nat_deg_lt_lem e')).trans (CoreArithmeticNs170.Sub.matrix_eq_lem_2506 _)
  | succ q ih =>
    have step := D.matrix_linear_eq_lem_1542 hoff (he.trans (Nat.le_add_right e' q))
    rw [matrixMatrixDef_62, neg_neg, matrix_coeff_eq_lem_4] at step
    rw [pow_succ', ← MatrixLinearNs254.core_arithmetic_eq_of_nat_deg_lem_4 _ (e' := e' + q) (by have := MatrixLinearOneNs.matrix_nat_deg_le_lem_4 g 0 q; omega),
      ← CoreArithmeticNs170.Sub.submodule_matrix_abs_lt_lem, ← ih]
    exact congrArg _ step

theorem matrix_linear_eq_of_matrix_det_lem_86 {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (hoff : D.MatrixLinearNs2764 (matrixMatrixDef_62 g)) (e q j : ℕ) (hj : q ≤ j) :
    (D.matrix_linear_le_lem_1634 e (e + j)).map (matrixMatrixDef_86 g q _) = (D.matrixLinearDef_1052 e).mvpoly_poly_ideal_eq_zero_lem_10 g q := by
  refine MatrixLinearNs254.matrix_linear_eq_lem_3872 ?_ (le_of_eq ?_)
  · refine (CoreArithmeticNs170.Sub.matrix_le_lem_6 _ (D.abs_le_lem_1786 (Nat.le_add_right e j))).trans ?_
    rw [MatrixLinearNs254.matrix_linear_eq_lem_3108 hg]
    exact le_iSup (α := M.Sub _) (fun n => (((D.matrixLinearDef_1052 e).b n).tensorLiouvilleDef_10 (matrixDef_736 g n)).map (trunc K q n)) (e + j)
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
    have count := MatrixLinearNs254.matrix_linear_eq_of_matrix_lem_210 (matrix_linear_prop_of_nat_deg_lem_2 (pow_ne_zero q (MatrixLinearOneNs.matrix_linear_ne_zero_of_det_lem hg)) (e + i) q
      (MatrixLinearOneNs.matrix_nat_deg_le_lem_4 g 0 q)) (MatrixLinearNs1020.matrix_linear_eq_of_matrix_det_lem_124 hg q (e + i)) (D.matrix_linear_le_lem_1634 e (e + i + q))
    rw [D.matrix_linear_eq_of_matrix_lem_944 hoff (Nat.le_add_right e i), add_assoc, matrix_linear_eq_lem_7590, matrix_linear_eq_lem_7590, Nat.cast_add] at count
    rw [MatrixLinearNs1896.convex_measure_eq_lem_3672 _ hg, matrix_linear_eq_lem_7864]
    linarith

theorem matrix_linear_le_lem_382 {e : ℕ} {𝔟 : MatrixLinearNs1896 M} (h : D.polynomialRingsDef_1168 e ≤ 𝔟.b e) : D.matrixLinearDef_1052 e ≤ 𝔟 := by
  obtain ⟨p, hp⟩ := D.matrix_linear_exists_lem_268
  have below : ∀ d ≤ e, D.polynomialRingsDef_1168 d ≤ 𝔟.b d := fun d hd => Nat.decreasingInduction (fun d _ ih => by
    rw [← D.matrix_linear_eq_lem_8608 hp, ← 𝔟.sat _ _ d (CoreArithmeticDirectedNs.polynomial_rings_ne_zero_lem_112 hp.1)]
    exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ ih) h hd
  refine MatrixLinearNs1896.convex_measure_iff_lem.2 fun e' => ?_
  rcases eq_or_ne e' 0 with rfl | matrix_linear_eq_zero_lem_1192
  · exact (CoreArithmeticNs170.Sub.matrix_linear_eq_lem_11300 _ _).le
  rw [← (MatrixLinearNs254.abs_sum_prod_lt_lem 𝔟 (fun v => 2 * D.R v) D.det).comap_eq e' (e' + 2 * D.PolynomialRingsNs1248) (by rw [sum_eq_lem_2492])]
  exact CoreArithmeticNs170.Sub.matrix_le_lem_8 _ ((MatrixLinearNs1020.matrix_linear_le_lem_10 (below _ (min_le_left _ _)) _).trans
    (MatrixLinearNs1020.nat_deg_le_lem_274 𝔟.sat.mul (D.matrix_linear_le_lem_1606 e matrix_linear_eq_zero_lem_1192)))

set_option linter.unusedSectionVars false in
theorem matrix_linear_prop_lem_1748 {𝒰 : Set (M.Sub Unit)} (h : ∀ v a, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 Unit ((D.z v).step a)) (e e' : ℕ) :
    CoreArithmeticNs170.ConvexMeasureNs104 𝒰 (Fin e') (D.matrix_linear_le_lem_2438 e e') ∧ CoreArithmeticNs170.ConvexMeasureNs104 𝒰 (Fin e') (D.polynomialRingsDef_1168 e') := by
  have word : ∀ n, CoreArithmeticNs170.ConvexMeasureNs104 𝒰 (Fin n) (D.polynomialRingsDef_1168 n) := fun n =>
    MatrixLinearNs1020.matrix_linear_eq_lem_3860 fun v => (MatrixLinearNs1020.matrix_linear_eq_lem_3860 fun j => (h v _).comap _).map _
  exact ⟨(MatrixLinearNs1020.matrix_linear_eq_lem_5222 fun i => (word _).map _).comap _, word e'⟩

theorem matrix_linear_eq_lem_9752 : (Set.range fun a => D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a)).Finite := by
  refine ((Set.finite_Iic (2 * D.PolynomialRingsNs1248 + 1)).image D.matrixLinearDef_1052).subset (Set.range_subset_iff.2 fun a => ?_)
  refine ⟨min (D.IsArtinGaloisLtPred2 a) (2 * D.PolynomialRingsNs1248 + 1), Set.mem_Iic.2 (min_le_right _ _), MatrixLinearNs1896.ext (funext fun e' => ?_)⟩
  simp only [matrixLinearDef_1052, matrix_linear_le_lem_2438]
  rw [min_assoc, min_self]
theorem matrix_linear_exists_lem_334 : Antitone fun a => D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a) := fun _ _ h => D.mono_abs_eq_lem_10 (D.matrix_linear_eq_lem_10830 h)
theorem matrix_linear_exists_lem_1450 (a : ℝ) : ∃ ε > 0, ∀ s ∈ Set.Ioc (a - ε) a, D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 s) = D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a) :=
  (D.matrix_linear_exists_lem_956 a).imp fun _ h => ⟨h.1, fun s hs => by rw [h.2 s hs]⟩
theorem matrix_linear_exists_lem_658 : ∃ a, D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a) = MatrixLinearNs1896.const ⊤ :=
  ⟨-D.PolynomialRingsNs1248, MatrixLinearNs1896.ext (funext fun e => (D.abs_le_lem_1034 D.matrix_linear_eq_zero_lem_1494 e).trans (MatrixLinearNs1896.convex_measure_eq_lem_7372 e).symm)⟩
theorem matrix_linear_exists_lem_598 : ∃ a, D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a) = MatrixLinearNs1896.const ⊥ :=
  ⟨D.PolynomialRingsNs1248 + 1, MatrixLinearNs1896.ext (funext fun e => (D.matrix_linear_eq_zero_lem_1364 ▸ D.matrix_linear_eq_lem_8132 e).trans (MatrixLinearNs1896.convex_measure_eq_lem_694 e).symm)⟩
def matrixLinearDef_38 : CoreArithmeticNs2430 M :=
  ⟨fun a => D.matrixLinearDef_1052 (D.IsArtinGaloisLtPred2 a), D.matrix_linear_eq_lem_9752, fun _ => D.matrix_linear_le_lem_1820 _, D.matrix_linear_exists_lem_334, D.matrix_linear_exists_lem_1450, D.matrix_linear_exists_lem_658, D.matrix_linear_exists_lem_598⟩
abbrev h (D : Data2 M k) (h_step_hyp_30926 : M.mass_2 = 1) : CoreArithmeticNs2430 M := D.matrixLinearDef_38
end Data2
end ConvexMeasureNs2026
end PlacedTensorLiouville
