import Proofs.WittSubspace.IntegralPointsWittSubspace888
import Proofs.CoreArithmetic.DMvpolyPolyEq

noncomputable section
namespace Arithmetic2.IntegralPoints
open Polynomial
open D (CoreArithmeticNs626 mvpolyPolyDef_518 ConvexMeasureNs1494 linearRecurrenceDef_156 matrix_det_sum_eq_lem)

namespace WittSubspaceNs1008

section
variable {K : Type} [Field K]

theorem core_arithmetic_le_lem_4040 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : ConvexMeasureNs1494 a n u) {i j : ℕ} (hi : i ∈ u.support)
    (hj : j ∈ (u.coeff i).support) : ((j + a * i : ℕ) : ℤ) ≤ n := by
  have h1 := hu i (Polynomial.mem_support_iff.mp hi)
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast Polynomial.le_natDegree_of_mem_supp j hj
  push_cast
  linarith

theorem submodule_le_lem_270 {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : ConvexMeasureNs1494 a n u) (he : 2 * (N : ℤ) * n + d ≤ e) {i j : ℕ}
    (hi : i ∈ u.support) (hj : j ∈ (u.coeff i).support) : 2 * N * (j + a * i) + d ≤ e := by
  have h3 := core_arithmetic_le_lem_4040 hu hi hj
  have h4 : (2 * N : ℤ) * ((j + a * i : ℕ) : ℤ) ≤ 2 * N * n := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h5 : ((2 * N * (j + a * i) + d : ℕ) : ℤ) ≤ e := by push_cast at h4 ⊢; linarith
  exact_mod_cast h5

theorem mvpoly_poly_eq_lem_1862 {L : Type} [Field L] (f : CoreArithmeticNs626 K →+* L) {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : ConvexMeasureNs1494 a n u)
    (he : 2 * (N : ℤ) * n ≤ e) (hw : f (MvPolynomial.X (2, 0)) ≠ 0) :
    f (hom a N e u) = f (MvPolynomial.X (2, 0)) ^ e *
      linearRecurrenceDef_156 (u.map (mapRingHom (f.comp MvPolynomial.C))) (f (MvPolynomial.X (0, 0)) / f (MvPolynomial.X (2, 0)) ^ (2 * N))
        (f (MvPolynomial.X (1, 0)) / f (MvPolynomial.X (2, 0)) ^ (2 * N * a)) := by
  rw [linearRecurrenceDef_156, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Polynomial.eval_finset_sum,
    Finset.mul_sum, hom, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Polynomial.sum_def, map_sum, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C,
    Polynomial.coe_mapRingHom, Polynomial.eval_map, Polynomial.eval₂_eq_sum, Polynomial.sum_def, Finset.sum_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hle := submodule_le_lem_270 (d := 0) hu (by simpa using he) hi hj
  obtain ⟨m, hm⟩ : ∃ m, e = m + 2 * N * (j + a * i) := ⟨e - 2 * N * (j + a * i), by omega⟩
  rw [hm, Nat.add_sub_cancel]
  simp only [map_mul, map_pow, RingHom.coe_comp, Function.comp_apply]
  rw [div_pow, div_pow, ← pow_mul, ← pow_mul]
  field_simp
  ring

theorem mvpoly_poly_prod_eq_lem_28 {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : ConvexMeasureNs1494 a n u) (he : 2 * (N : ℤ) * n ≤ e)
    (ξ : Fin 3 × Fin 2 → K) (hw : ξ (2, 0) ≠ 0) :
    MvPolynomial.eval ξ (hom a N e u) =
      ξ (2, 0) ^ e * linearRecurrenceDef_156 u (ξ (0, 0) / ξ (2, 0) ^ (2 * N)) (ξ (1, 0) / ξ (2, 0) ^ (2 * N * a)) := by
  have h := mvpoly_poly_eq_lem_1862 (MvPolynomial.eval ξ) hu he (by simpa using hw)
  have hc : (MvPolynomial.eval ξ).comp MvPolynomial.C = RingHom.id K := by ext; simp
  rw [hc, Polynomial.mapRingHom_id, Polynomial.map_id] at h
  simpa using h

theorem weighted_homog_prop_lem_4 (p : ℕ) {a N e : ℕ} {n : ℤ} {u : K[X][X]} (hu : ConvexMeasureNs1494 a n u)
    (he : 2 * (N : ℤ) * n ≤ e) : (hom a N e u).IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) e := by
  rw [hom, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle := submodule_le_lem_270 (d := 0) hu (by simpa using he) hi hj
  obtain ⟨m, hm⟩ : ∃ m, e = m + 2 * N * (j + a * i) := ⟨e - 2 * N * (j + a * i), by omega⟩
  have hx : ∀ (v : Fin 3 × Fin 2) (k : ℕ),
      ((MvPolynomial.X v : CoreArithmeticNs626 K) ^ k).IsWeightedHomogeneous (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) (k * core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K _ v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (core_arithmetic_eq_of_matrix_lem_476 (wittSubspaceDef_888 a N) p) ((u.coeff i).coeff j)).mul
    (hx (0, 0) j)).mul (hx (1, 0) i)).mul (hx (2, 0) m)
  rw [hm, Nat.add_sub_cancel]
  convert this using 1
  simp only [core_arithmetic_eq_of_matrix_lem_476, wittSubspaceDef_888]
  simp
  ring

theorem mvpoly_poly_dvd_lem_4 {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : ConvexMeasureNs1494 a n u) (he : 2 * (N : ℤ) * n + d ≤ e) :
    (MvPolynomial.X (2, 0) : CoreArithmeticNs626 K) ^ d ∣ hom a N e u := by
  rw [hom, Polynomial.sum_def]
  refine Finset.dvd_sum fun i hi => ?_
  rw [Polynomial.sum_def]
  refine Finset.dvd_sum fun j hj => ?_
  have hle := submodule_le_lem_270 hu he hi hj
  exact Dvd.dvd.mul_left (pow_dvd_pow _ (by omega)) _

theorem abs_eq_zero_lem (a N e : ℕ) : hom a N e (0 : K[X][X]) = 0 := by simp [hom]

theorem abs_lt_lem_426 (a N e : ℕ) (u v : K[X][X]) : hom a N e (u + v) = hom a N e u + hom a N e v := by
  unfold hom
  refine Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => ?_
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j k₁ k₂ => by simp [add_mul]

theorem mvpoly_poly_eq_lem_2580 (a N e i j : ℕ) (k : K) :
    hom a N e (monomial i (monomial j k)) = (MvPolynomial.C k : CoreArithmeticNs626 K) * MvPolynomial.X ((0 : Fin 3), (0 : Fin 2)) ^ j *
      MvPolynomial.X ((1 : Fin 3), (0 : Fin 2)) ^ i * MvPolynomial.X ((2 : Fin 3), (0 : Fin 2)) ^ (e - 2 * N * (j + a * i)) := by
  unfold hom
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

theorem mvpoly_poly_eq_lem_812 (a N : ℕ) (G H : K[X][X]) : mvpolyPolyDef_1266 a N (G + H) = mvpolyPolyDef_1266 a N G + mvpolyPolyDef_1266 a N H := by
  unfold mvpolyPolyDef_1266
  refine Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => ?_
  exact Polynomial.sum_add_index _ _ _ (fun j => by simp) fun j k₁ k₂ => by simp [add_mul]

theorem mvpoly_poly_eq_lem_742 (a N i j : ℕ) (k : K) :
    mvpolyPolyDef_1266 a N (monomial i (monomial j k)) = MvPolynomial.C k * MvPolynomial.X 0 ^ j * MvPolynomial.X 1 ^ i *
      MvPolynomial.X 2 ^ (2 * N * (a * N - a * i - j)) := by
  unfold mvpolyPolyDef_1266
  rw [Polynomial.sum_monomial_index _ _ (by simp), Polynomial.sum_monomial_index _ _ (by simp)]

theorem poly_deriv_coeff_eq_lem_12 (u v : K[X][X]) : matrix_det_sum_eq_lem (u + v) = matrix_det_sum_eq_lem u + matrix_det_sum_eq_lem v := by
  unfold matrix_det_sum_eq_lem
  exact Polynomial.sum_add_index _ _ _ (fun i => by simp) fun i c₁ c₂ => by simp

theorem poly_deriv_eq_lem_48 (i : ℕ) (c : K[X]) : matrix_det_sum_eq_lem (monomial i c) = monomial i (derivative c) := by
  unfold matrix_det_sum_eq_lem
  rw [Polynomial.sum_monomial_index _ _ (by simp)]

theorem mvpoly_poly_eq_lem_702 (a N : ℕ) (G : K[X][X]) : mvpolyPolyDef_518 K (mvpolyPolyDef_1266 a N G) = hom a N (2 * N * (a * N)) G := by
  rw [mvpolyPolyDef_1266, hom, Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Polynomial.sum_def, Polynomial.sum_def, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [map_mul, map_pow, D.mvpolyPolyDef_518, MvPolynomial.rename_X, MvPolynomial.rename_C]
  rw [Nat.sub_sub, Nat.mul_sub, add_comm (a * i) j]

theorem mvpoly_poly_deriv_eq_lem_108 (a N : ℕ) (G : K[X][X]) :
    mvpolyPolyDef_518 K (MvPolynomial.pderiv 1 (mvpolyPolyDef_1266 a N G)) = hom a N (2 * N * (a * N) - 2 * N * a) (derivative G) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => rw [mvpoly_poly_eq_lem_812, map_add, map_add, hG, hH, derivative_add, abs_lt_lem_426]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => rw [map_add (monomial n) c d, mvpoly_poly_eq_lem_812, map_add, map_add, hc, hd, derivative_add, abs_lt_lem_426]
    | monomial j k =>
      have artin_galois_eq_lem_782 : (monomial j k : K[X]) * (n : K[X]) = monomial j (k * n) := by
        rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, C_mul, ← map_natCast (C : K →+* K[X]) n]
        ring
      rw [mvpoly_poly_eq_lem_742, derivative_monomial, artin_galois_eq_lem_782]
      rcases n with _ | n
      · simp [abs_eq_zero_lem]
      · rw [Nat.add_sub_cancel, mvpoly_poly_eq_lem_2580]
        have hE : 2 * N * (a * N - a * (n + 1) - j) = 2 * N * (a * N) - 2 * N * a - 2 * N * (j + a * n) := by
          rw [Nat.sub_sub, Nat.mul_sub, Nat.sub_sub]
          congr 1
          ring
        rw [hE]
        simp [D.mvpolyPolyDef_518, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
        ring

theorem mvpoly_poly_deriv_eq_lem_112 (a N : ℕ) (G : K[X][X]) :
    mvpolyPolyDef_518 K (MvPolynomial.pderiv 0 (mvpolyPolyDef_1266 a N G)) = hom a N (2 * N * (a * N) - 2 * N) (matrix_det_sum_eq_lem G) := by
  induction G using Polynomial.induction_on' with
  | add G H hG hH => rw [mvpoly_poly_eq_lem_812, map_add, map_add, hG, hH, poly_deriv_coeff_eq_lem_12, abs_lt_lem_426]
  | monomial n c =>
    induction c using Polynomial.induction_on' with
    | add c d hc hd => rw [map_add (monomial n) c d, mvpoly_poly_eq_lem_812, map_add, map_add, hc, hd, ← abs_lt_lem_426, ← poly_deriv_coeff_eq_lem_12]
    | monomial j k =>
      rw [mvpoly_poly_eq_lem_742, poly_deriv_eq_lem_48, derivative_monomial]
      rcases j with _ | j
      · simp [abs_eq_zero_lem]
      · rw [Nat.add_sub_cancel, mvpoly_poly_eq_lem_2580]
        have hE : 2 * N * (a * N - a * n - (j + 1)) = 2 * N * (a * N) - 2 * N - 2 * N * (j + a * n) := by
          rw [Nat.sub_sub, Nat.mul_sub, Nat.sub_sub]
          congr 1
          ring
        rw [hE]
        simp [D.mvpolyPolyDef_518, MvPolynomial.pderiv_X, Derivation.leibniz, Derivation.leibniz_pow, Pi.single_apply]
        ring

theorem weighted_homog_prop_lem_10 {a N : ℕ} {G : K[X][X]} (hG : ConvexMeasureNs1494 a (a * N : ℕ) G) :
    (mvpolyPolyDef_1266 a N G).IsWeightedHomogeneous (wittSubspaceDef_888 a N) (2 * N * (a * N)) := by
  rw [mvpolyPolyDef_1266, Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun i hi => ?_
  rw [Polynomial.sum_def]
  refine MvPolynomial.IsWeightedHomogeneous.sum _ _ _ fun j hj => ?_
  have hle : j + a * i ≤ a * N := by exact_mod_cast core_arithmetic_le_lem_4040 hG hi hj
  obtain ⟨m, hm⟩ : ∃ m, a * N = j + a * i + m := ⟨a * N - (j + a * i), by omega⟩
  have hx : ∀ (v : Fin 3) (k : ℕ),
      ((MvPolynomial.X v : MvPolynomial (Fin 3) K) ^ k).IsWeightedHomogeneous (wittSubspaceDef_888 a N) (k * wittSubspaceDef_888 a N v) :=
    fun v k => (MvPolynomial.isWeightedHomogeneous_X K _ v).pow k
  have := (((MvPolynomial.isWeightedHomogeneous_C (wittSubspaceDef_888 a N) ((G.coeff i).coeff j)).mul
    (hx 0 j)).mul (hx 1 i)).mul (hx 2 (2 * N * m))
  rw [show a * N - a * i - j = m by omega]
  convert this using 1
  simp only [wittSubspaceDef_888]
  simp
  rw [hm]
  ring

theorem mvpoly_poly_eq_lem_614 {L : Type} [CommRing L] (f : CoreArithmeticNs626 K →+* L) (C0 : MvPolynomial (Fin 3) K) :
    f (mvpolyPolyDef_518 K C0) = MvPolynomial.eval₂ (f.comp MvPolynomial.C) (fun j => f (MvPolynomial.X (j, 0))) C0 := by
  induction C0 using MvPolynomial.induction_on with
  | C k => simp [D.mvpolyPolyDef_518]
  | add p q hp hq => rw [map_add, map_add, hp, hq, MvPolynomial.eval₂_add]
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X]
    simp [D.mvpolyPolyDef_518]

theorem mvpoly_poly_eq_lem_226 {L : Type} [Field L] (φ : K →+* L) (C0 : MvPolynomial (Fin 3) K) (τ σ : L) :
    linearRecurrenceDef_156 ((mvpolyPolyMvpolyDef_344 C0).map (mapRingHom φ)) τ σ = MvPolynomial.eval₂ φ ![τ, σ, 1] C0 := by
  induction C0 using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyMvpolyDef_344, linearRecurrenceDef_156]
  | add p q hp hq =>
    rw [mvpolyPolyMvpolyDef_344, map_add, Polynomial.map_add, ← mvpolyPolyMvpolyDef_344, ← mvpolyPolyMvpolyDef_344, MvPolynomial.eval₂_add, ← hp, ← hq]
    simp [linearRecurrenceDef_156]
  | mul_X p j hp =>
    rw [mvpolyPolyMvpolyDef_344, map_mul, Polynomial.map_mul, ← mvpolyPolyMvpolyDef_344, MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, ← hp]
    simp only [linearRecurrenceDef_156, Polynomial.eval_mul]
    congr 1
    fin_cases j <;> simp

theorem mvpoly_poly_eq_lem_1214 {σ R L : Type} [CommSemiring R] [CommSemiring L] (g : R →+* L) {w : σ → ℕ} {n : ℕ}
    {F : MvPolynomial σ R} (hF : F.IsWeightedHomogeneous w n) (c : L) (x : σ → L) :
    MvPolynomial.eval₂ g (fun i => c ^ w i * x i) F = c ^ n * MvPolynomial.eval₂ g x F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  rw [MvPolynomial.eval₂_sum, MvPolynomial.eval₂_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw : Finsupp.weight w m = n := hF (MvPolynomial.mem_support_iff.mp hm)
  have hc : (m.prod fun i e => (c ^ w i) ^ e) = c ^ Finsupp.weight w m := by
    rw [Finsupp.weight_apply, Finsupp.prod, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [← pow_mul, smul_eq_mul, mul_comm]
  rw [hw] at hc
  simp only [MvPolynomial.eval₂_monomial, mul_pow, Finsupp.prod_mul, hc]
  ring

abbrev ArtinGaloisClosureNs (K : Type) [Field K] := FractionRing (CoreArithmeticNs626 K)

theorem mvpoly_poly_inj_ne_zero_lem_2 : Function.Injective (algebraMap (CoreArithmeticNs626 K) (ArtinGaloisClosureNs K)) := IsFractionRing.injective _ _

theorem mvpoly_poly_weighted_homog_ne_zero_lem_4 (v : Fin 3 × Fin 2) : algebraMap (CoreArithmeticNs626 K) (ArtinGaloisClosureNs K) (MvPolynomial.X v) ≠ 0 := by
  rw [Ne, ← map_zero (algebraMap (CoreArithmeticNs626 K) (ArtinGaloisClosureNs K)), mvpoly_poly_inj_ne_zero_lem_2.eq_iff]
  exact MvPolynomial.X_ne_zero _

theorem witt_subspace_eq_of_mvpoly_poly_lem_388 {a N e : ℕ} {n : ℤ} {C0 : MvPolynomial (Fin 3) K} (hC : C0.IsWeightedHomogeneous (wittSubspaceDef_888 a N) e)
    (hw : ConvexMeasureNs1494 a n (mvpolyPolyMvpolyDef_344 C0)) (he : 2 * (N : ℤ) * n ≤ e) : mvpolyPolyDef_518 K C0 = hom a N e (mvpolyPolyMvpolyDef_344 C0) := by
  apply mvpoly_poly_inj_ne_zero_lem_2
  have hX := mvpoly_poly_weighted_homog_ne_zero_lem_4 (K := K) (2, 0)
  rw [mvpoly_poly_eq_lem_1862 _ hw he hX, mvpoly_poly_eq_lem_226, mvpoly_poly_eq_lem_614]
  set W := algebraMap (CoreArithmeticNs626 K) (ArtinGaloisClosureNs K) (MvPolynomial.X (2, 0))
  have matrix_linear_exists_lem_288 : (fun j : Fin 3 => algebraMap (CoreArithmeticNs626 K) (ArtinGaloisClosureNs K) (MvPolynomial.X (j, 0))) = fun j =>
      W ^ wittSubspaceDef_888 a N j * ![algebraMap (CoreArithmeticNs626 K) (ArtinGaloisClosureNs K) (MvPolynomial.X (0, 0)) / W ^ (2 * N),
        algebraMap (CoreArithmeticNs626 K) (ArtinGaloisClosureNs K) (MvPolynomial.X (1, 0)) / W ^ (2 * N * a), 1] j := by
    funext j
    fin_cases j <;> simp [wittSubspaceDef_888, W] <;> field_simp
  rw [matrix_linear_exists_lem_288, mvpoly_poly_eq_lem_1214 _ hC]

theorem sum_mem_lem_286 {a N e e' : ℕ} {n n' : ℤ} {u v : K[X][X]} (hu : ConvexMeasureNs1494 a n u) (core_arithmetic_eq_lem_15176 : ConvexMeasureNs1494 a n' v)
    (he : 2 * (N : ℤ) * n ≤ e) (matrix_linear_eq_zero_lem_1192 : 2 * (N : ℤ) * n' ≤ e') :
    hom a N (e + e') (u * v) = hom a N e u * hom a N e' v := by
  have huv : ConvexMeasureNs1494 a (n + n') (u * v) := (D.core_arithmetic_eq_lem_22398 K a).1 _ _ _ _ hu core_arithmetic_eq_lem_15176
  apply mvpoly_poly_inj_ne_zero_lem_2
  have hX := mvpoly_poly_weighted_homog_ne_zero_lem_4 (K := K) (2, 0)
  rw [map_mul, mvpoly_poly_eq_lem_1862 _ huv (by push_cast; linarith) hX, mvpoly_poly_eq_lem_1862 _ hu he hX, mvpoly_poly_eq_lem_1862 _ core_arithmetic_eq_lem_15176 matrix_linear_eq_zero_lem_1192 hX,
    Polynomial.map_mul]
  simp only [linearRecurrenceDef_156, Polynomial.eval_mul]
  ring

theorem mvpoly_poly_eq_lem_1386 {a N e d : ℕ} {n : ℤ} {u : K[X][X]} (hu : ConvexMeasureNs1494 a n u) (he : 2 * (N : ℤ) * n ≤ e) :
    hom a N (e + d) u = MvPolynomial.X (2, 0) ^ d * hom a N e u := by
  apply mvpoly_poly_inj_ne_zero_lem_2
  have hX := mvpoly_poly_weighted_homog_ne_zero_lem_4 (K := K) (2, 0)
  rw [map_mul, mvpoly_poly_eq_lem_1862 _ hu (by push_cast; linarith) hX, mvpoly_poly_eq_lem_1862 _ hu he hX, map_pow]
  ring

theorem mvpoly_poly_deriv_eq_lem_132 {p : ℕ} [Fact p.Prime] [CharP K p] {a N e : ℕ} {W : MvPolynomial (Fin 3) K}
    (C0 : MvPolynomial (Fin 3) K) (hW : W.IsWeightedHomogeneous (wittSubspaceDef_888 a N) e) :
    MvPolynomial.X (2, 0) ^ p *
        (∑ j, mvpolyPolyDef_518 K (MvPolynomial.pderiv j W ^ p) * MvPolynomial.X (j, 1) + mvpolyPolyDef_518 K C0) -
      (e : CoreArithmeticNs626 K) * MvPolynomial.X (2, 1) * mvpolyPolyDef_518 K W ^ p =
      MvPolynomial.X (2, 0) ^ p * mvpolyPolyDef_518 K C0 + mvpolyPolyDef_518 K (MvPolynomial.pderiv 1 W) ^ p * lead p (2 * N * a) 1 +
        mvpolyPolyDef_518 K (MvPolynomial.pderiv 0 W) ^ p * lead p (2 * N) 0 := by
  have log_height_abs_le_lem : ∀ n : ℕ, ((n : CoreArithmeticNs626 K)) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have h_step_hyp_4904 := hW.sum_weight_X_mul_pderiv
  simp only [Fin.sum_univ_three, wittSubspaceDef_888, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons, one_smul, nsmul_eq_mul] at h_step_hyp_4904
  have hE := congrArg (mvpolyPolyDef_518 K) h_step_hyp_4904
  simp only [map_add, map_mul, map_natCast, D.mvpolyPolyDef_518, MvPolynomial.rename_X] at hE
  have hP := congrArg (· ^ p) hE
  simp only [add_pow_char, mul_pow, log_height_abs_le_lem] at hP
  simp only [map_pow, Fin.sum_univ_three, lead, D.mvpolyPolyDef_518]
  linear_combination MvPolynomial.X ((2 : Fin 3), (1 : Fin 2)) * hP

end

end WittSubspaceNs1008

end Arithmetic2.IntegralPoints
