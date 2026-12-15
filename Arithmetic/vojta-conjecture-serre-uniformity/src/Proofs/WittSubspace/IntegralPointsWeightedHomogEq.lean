import Proofs.WittSubspace.IntegralPointsWittSubspace888
import Proofs.WittSubspace.DRenameWeightedHomogMvpoly

noncomputable section
namespace Arithmetic2.IntegralPoints
open Polynomial
open D (CoreArithmeticNs626 mvpolyPolyDef_518 mvpolyPolyDerivDef_46 ConvexMeasureNs1494 linearRecurrenceDef_156)

namespace WittSubspaceNs190

variable {K : Type} [Field K]

theorem weighted_homog_eq_of_mvpoly_poly_lem_6 {ω : Fin 3 → ℕ} {p : ℕ} {h : MvPolynomial (Fin 3) K} {e : ℤ}
    (hh : h.IsWeightedHomogeneous (fun j => (ω j : ℤ)) e) :
    (mvpolyPolyDef_518 K h).IsWeightedHomogeneous (fun v => (core_arithmetic_eq_of_matrix_lem_476 ω p v : ℤ)) e :=
  D.weighted_homog_prop_of_mvpoly_poly_lem_30 (f := fun j : Fin 3 => (j, (0 : Fin 2))) (by
    convert hh using 2 with j
    simp [core_arithmetic_eq_of_matrix_lem_476])

theorem witt_subspace_le_of_mvpoly_poly_lem_20 {a N : ℕ} {G : K[X][X]} (hG : ConvexMeasureNs1494 a (a * N) G) {i j : ℕ}
    (hj : j ∈ (G.coeff i).support) : j + a * i ≤ a * N := by
  have hc : G.coeff i ≠ 0 := by
    intro h
    simp [h] at hj
  have h1 := hG i hc
  have h2 := Polynomial.le_natDegree_of_mem_supp j hj
  have h3 : (G.coeff i).natDegree + a * i ≤ a * N := by exact_mod_cast h1
  omega

theorem weighted_homog_prop_lem_12 {a N : ℕ} {G : K[X][X]} (hG : ConvexMeasureNs1494 a (a * N) G) :
    (mvpolyPolyDef_1266 a N G).IsWeightedHomogeneous (wittSubspaceDef_888 a N) (2 * N * (a * N)) := by
  rw [mvpolyPolyDef_1266, Polynomial.sum_def]
  refine D.weighted_homog_sum_mem_of_mvpoly_poly_lem_4 _ _ fun i _ => ?_
  rw [Polynomial.sum_def]
  refine D.weighted_homog_sum_mem_of_mvpoly_poly_lem_4 _ _ fun j hj => ?_
  have hle := witt_subspace_le_of_mvpoly_poly_lem_20 hG hj
  have h := (((MvPolynomial.isWeightedHomogeneous_C (wittSubspaceDef_888 a N) ((G.coeff i).coeff j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (wittSubspaceDef_888 a N) 0).pow j)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (wittSubspaceDef_888 a N) 1).pow i)).mul
    ((MvPolynomial.isWeightedHomogeneous_X K (wittSubspaceDef_888 a N) 2).pow (2 * N * (a * N - a * i - j)))
  convert h using 1
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hle
  have hs : a * N - a * i - j = r := by omega
  rw [hs, hr]
  simp only [wittSubspaceDef_888, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, zero_add, mul_one]
  ring

theorem matrix_linear_eq_lem_7446 (m a i j e : ℕ) {x y w k : K} (hw : w ≠ 0) (h : j + a * i ≤ e) :
    k * x ^ j * y ^ i * w ^ (m * (e - a * i - j)) = w ^ (m * e) * (k * (x / w ^ m) ^ j * (y / w ^ (m * a)) ^ i) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [show j + a * i + r - a * i - j = r by omega, div_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

theorem mvpoly_poly_eq_lem_1258 {a N : ℕ} {G : K[X][X]} (hG : ConvexMeasureNs1494 a (a * N) G) (ξ : Fin 3 → K) (hw : ξ 2 ≠ 0) :
    MvPolynomial.eval ξ (mvpolyPolyDef_1266 a N G) =
      ξ 2 ^ (2 * N * (a * N)) * linearRecurrenceDef_156 G (ξ 0 / ξ 2 ^ (2 * N)) (ξ 1 / ξ 2 ^ (2 * N * a)) := by
  rw [linearRecurrenceDef_156, Polynomial.eval_eq_sum (p := G), Polynomial.sum_def G, Polynomial.eval_finset_sum, mvpolyPolyDef_1266,
    Polynomial.sum_def G, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def (G.coeff i), map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.eval_eq_sum (p := G.coeff i), Polynomial.sum_def (G.coeff i), Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  rw [matrix_linear_eq_lem_7446 (2 * N) a i j (a * N) hw (witt_subspace_le_of_mvpoly_poly_lem_20 hG hj)]

theorem mvpoly_poly_deriv_eq_lem_86 (k : K) (i j E : ℕ) :
    MvPolynomial.pderiv (1 : Fin 3) (MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ E : MvPolynomial (Fin 3) K) =
      MvPolynomial.C k * MvPolynomial.X 0 ^ j * ((i : MvPolynomial (Fin 3) K) * MvPolynomial.X 1 ^ (i - 1)) *
        MvPolynomial.X 2 ^ E := by
  simp [Derivation.leibniz, Derivation.leibniz_pow, MvPolynomial.pderiv_X, Pi.single_apply]
  ring

theorem witt_subspace_eq_lem_2328 (m a N i j : ℕ) {x y w k : K} (hw : w ≠ 0) (h : j + a * i ≤ a * N) :
    k * x ^ j * ((i : K) * y ^ (i - 1)) * w ^ (m * (a * N - a * i - j)) =
      w ^ (m * (a * (N - 1))) * (k * (x / w ^ m) ^ j * (i : K) * (y / w ^ (m * a)) ^ (i - 1)) := by
  rcases i with _ | i
  · simp
  have hle : j + a * i ≤ a * (N - 1) := by
    rw [Nat.mul_sub_one]
    rw [Nat.mul_succ] at h
    omega
  have hx : a * N - a * (i + 1) - j = a * (N - 1) - a * i - j := by
    rw [Nat.mul_sub_one, Nat.mul_succ]
    rw [Nat.mul_succ] at h
    omega
  rw [hx, Nat.add_sub_cancel]
  have := matrix_linear_eq_lem_7446 m a i j (a * (N - 1)) (k := k * (i + 1 : ℕ)) (x := x) (y := y) hw hle
  push_cast at this ⊢
  linear_combination this

theorem mvpoly_poly_deriv_eq_lem_220 {a N : ℕ} {G : K[X][X]} (hG : ConvexMeasureNs1494 a (a * N) G) (ξ : Fin 3 → K) (hw : ξ 2 ≠ 0) :
    MvPolynomial.eval ξ (MvPolynomial.pderiv 1 (mvpolyPolyDef_1266 a N G)) =
      ξ 2 ^ (2 * N * (a * (N - 1))) * linearRecurrenceDef_156 (derivative G) (ξ 0 / ξ 2 ^ (2 * N)) (ξ 1 / ξ 2 ^ (2 * N * a)) := by
  rw [linearRecurrenceDef_156, Polynomial.derivative_apply, Polynomial.sum_def G, Polynomial.eval_finset_sum, Polynomial.eval_finset_sum,
    mvpolyPolyDef_1266, Polynomial.sum_def G, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def (G.coeff i), map_sum, map_sum]
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_natCast]
  rw [Polynomial.eval_eq_sum (p := G.coeff i), Polynomial.sum_def (G.coeff i), Finset.sum_mul, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [mvpoly_poly_deriv_eq_lem_86]
  simp only [map_mul, map_pow, map_natCast, MvPolynomial.eval_C, MvPolynomial.eval_X]
  exact witt_subspace_eq_lem_2328 (2 * N) a N i j hw (witt_subspace_le_of_mvpoly_poly_lem_20 hG hj)

theorem mvpoly_poly_eq_lem_766 (ξ : Fin 3 × Fin 2 → K) (f : MvPolynomial (Fin 3) K) :
    MvPolynomial.eval ξ (mvpolyPolyDef_518 K f) = MvPolynomial.eval (fun j => ξ (j, 0)) f := by
  rw [D.mvpolyPolyDef_518, MvPolynomial.eval_rename]
  rfl

end WittSubspaceNs190

open WittSubspaceNs190 in
theorem witt_subspace_le_lem_734 : WittSubspaceNs190 := by
  intro p _ K _ _ a N G b Δ C0 hA hC
  have hN : 1 ≤ N := by have := hA.N2; omega
  have hf := (D.weighted_homog_iff_of_mvpoly_poly_lem_8 _ _ _).2 (weighted_homog_prop_lem_12 hA.wittMvpolyDef_14)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [CoreArithmeticNs1616]
    exact D.mvpoly_poly_deriv_eq_lem_2 p _ C0 hC.discrDef_14
  · rw [D.mvpoly_poly_deriv_eq_lem_118, ← D.weighted_homog_iff_of_mvpoly_poly_lem_8]
    have h := weighted_homog_eq_of_mvpoly_poly_lem_6 (p := p) (D.weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem hf 1)
    convert h using 1
    simp only [wittSubspaceDef_888, Matrix.cons_val_one, Matrix.head_cons]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    push_cast
    ring
  · rw [← D.weighted_homog_iff_of_mvpoly_poly_lem_8]
    exact weighted_homog_eq_of_mvpoly_poly_lem_6 hf
  · rw [CoreArithmeticNs1616, ← D.weighted_homog_iff_of_mvpoly_poly_lem_8]
    refine MvPolynomial.IsWeightedHomogeneous.add (D.weighted_homog_sum_mem_of_mvpoly_poly_lem_4 _ _ fun j _ => ?_) ?_
    · have h := (weighted_homog_eq_of_mvpoly_poly_lem_6 (p := p) ((D.weighted_homog_deriv_ne_zero_of_mvpoly_poly_lem hf j).pow p)).mul
        (MvPolynomial.isWeightedHomogeneous_X K (fun v => (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p v : ℤ)) (j, 1))
      convert h using 1
      simp [core_arithmetic_eq_of_matrix_lem_476, smul_eq_mul]
      ring
    · exact weighted_homog_eq_of_mvpoly_poly_lem_6 ((D.weighted_homog_iff_of_mvpoly_poly_lem_8 _ _ _).2 hC.hom)
  · intro ξ h0 hw hΔ
    have hw' : (fun j => ξ (j, 0)) 2 ≠ 0 := hw
    rw [mvpoly_poly_eq_lem_766, mvpoly_poly_eq_lem_1258 hA.wittMvpolyDef_14 _ hw'] at h0
    have hat : linearRecurrenceDef_156 G (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) = 0 :=
      (mul_eq_zero.1 h0).resolve_left (pow_ne_zero _ hw)
    refine ⟨hat, ?_⟩
    rw [D.mvpoly_poly_deriv_eq_lem_118, mvpoly_poly_eq_lem_766, mvpoly_poly_deriv_eq_lem_220 hA.wittMvpolyDef_14 _ hw']
    refine mul_ne_zero (pow_ne_zero _ hw) ?_
    obtain ⟨q, hq⟩ := hA.hb
    have hE := congrArg (fun u : K[X][X] => linearRecurrenceDef_156 u (ξ (0, 0) / ξ (2, 0) ^ (2 * N))
      (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a))) hq
    simp only [linearRecurrenceDef_156, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at hE hat ⊢
    rw [hat, zero_mul] at hE
    intro h
    rw [h, mul_zero, sub_zero] at hE
    exact hΔ hE

end Arithmetic2.IntegralPoints
