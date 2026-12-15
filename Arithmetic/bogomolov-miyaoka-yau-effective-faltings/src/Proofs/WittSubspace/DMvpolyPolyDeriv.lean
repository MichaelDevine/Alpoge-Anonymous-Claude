import Proofs.MatrixLinear.DMatrixCoeffEq
import Proofs.PolynomialRings.DArtinGaloisEq
import Proofs.MatrixLinear.DWeightWeightedHomogIff

noncomputable section
namespace Arithmetic2.D
open Polynomial

variable {K : Type} [Field K]

theorem mvpoly_poly_deriv_eq_lem_120 (u : K[X][X]) (i : ℕ) : (matrix_det_sum_eq_lem u).coeff i = derivative (u.coeff i) := by
  simp only [matrix_det_sum_eq_lem, Polynomial.sum_def, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

theorem poly_deriv_coeff_eq_lem_12 (u v : K[X][X]) : matrix_det_sum_eq_lem (u + v) = matrix_det_sum_eq_lem u + matrix_det_sum_eq_lem v := by
  ext1 i; simp [mvpoly_poly_deriv_eq_lem_120]

theorem deriv_coeff_lt_lem_12 (c : K[X]) : matrix_det_sum_eq_lem (C c) = C (derivative c) := by
  ext1 i; rw [mvpoly_poly_deriv_eq_lem_120, coeff_C, coeff_C]; split_ifs <;> simp

theorem deriv_abs_lt_lem (u : K[X][X]) : matrix_det_sum_eq_lem (u * X) = matrix_det_sum_eq_lem u * X := by
  ext1 i; rcases i with _ | i <;> simp [mvpoly_poly_deriv_eq_lem_120]

theorem mvpoly_poly_deriv_eq_lem_42 (u : K[X][X]) (c : K[X]) : matrix_det_sum_eq_lem (u * C c) = matrix_det_sum_eq_lem u * C c + u * C (derivative c) := by
  ext1 i; simp [mvpoly_poly_deriv_eq_lem_120, coeff_mul_C, derivative_mul]

theorem mvpoly_poly_deriv_lt_lem_4 (F : ArtinGaloisNs1316 K) : derivative (mvpolyPolyDef_1364 F) = mvpolyPolyDef_1364 (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyDef_1364]
  | add P Q hP hQ => simp only [mvpolyPolyDef_1364, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyDef_1364, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem mvpoly_poly_deriv_lt_lem_8 (P : MvPolynomial (Fin 3) K) : derivative (mvpolyPolyMvpolyDef_374 P) = mvpolyPolyMvpolyDef_374 (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyMvpolyDef_374]
  | add P Q hP hQ => simp only [mvpolyPolyMvpolyDef_374, map_add, derivative_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyMvpolyDef_374, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    rw [hP]; fin_cases j <;> simp [MvPolynomial.pderiv_X, Pi.single_apply] <;> ring

theorem mvpoly_poly_deriv_eq_lem_6 (P : MvPolynomial (Fin 3) K) : matrix_det_sum_eq_lem (mvpolyPolyMvpolyDef_374 P) = mvpolyPolyMvpolyDef_374 (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyMvpolyDef_374, MvPolynomial.aeval_C, Polynomial.algebraMap_apply, deriv_coeff_lt_lem_12]
  | add P Q hP hQ => simp only [mvpolyPolyMvpolyDef_374, map_add, poly_deriv_coeff_eq_lem_12] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyMvpolyDef_374, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X, Pi.single_apply] using hP
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, deriv_abs_lt_lem, hP]; ring
    · simp [MvPolynomial.pderiv_X, Pi.single_apply, mvpoly_poly_deriv_eq_lem_42, hP]; ring

theorem mvpoly_poly_deriv_eq_lem_104 (i : Fin 2) (G : (ArtinGaloisNs1316 K)[X]) (n : ℕ) : (val_iff_lem_160 i G).coeff n = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [val_iff_lem_160, finsetSum_coeff, coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

theorem deriv_eq_lem_440 (G : (ArtinGaloisNs1316 K)[X]) : derivative (mvpolyPolyCoeffDef_20 G) = mvpolyPolyCoeffDef_20 (derivative G) := by
  simp only [mvpolyPolyCoeffDef_20, derivative_map]

theorem deriv_coeff_eq_lem_66 (G : (ArtinGaloisNs1316 K)[X]) : mvpolyPolyCoeffDef_20 (val_iff_lem_160 1 G) = matrix_det_sum_eq_lem (mvpolyPolyCoeffDef_20 G) := by
  ext1 n; rw [coeff_eq_of_mvpoly_poly_lem_172, mvpoly_poly_deriv_eq_lem_120, coeff_eq_of_mvpoly_poly_lem_172, mvpoly_poly_deriv_eq_lem_104, mvpoly_poly_deriv_lt_lem_4]

theorem deriv_coeff_eq_lem_70 {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

theorem mvpoly_poly_deriv_eq_lem_126 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) :
    C (MvPolynomial.X 0) * val_iff_lem_160 0 G + C (MvPolynomial.X 1) * val_iff_lem_160 1 G + C (a : ArtinGaloisNs1316 K) * (X * derivative G) =
      C ((a * N : ℕ) : ArtinGaloisNs1316 K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, mvpoly_poly_deriv_eq_lem_104, deriv_coeff_eq_lem_70]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h2 : a * (N - n) + a * n = a * N := by rw [← mul_add, Nat.sub_add_cancel hn]
    have h3 : ((a * (N - n) : ℕ) : ArtinGaloisNs1316 K) + (a : ArtinGaloisNs1316 K) * n = ((a * N : ℕ) : ArtinGaloisNs1316 K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, h2]
    linear_combination e + G.coeff n * h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

theorem deriv_eq_lem_822 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) :
    mvpolyPolyCoeffDef_20 (val_iff_lem_160 0 G) + C X * matrix_det_sum_eq_lem (mvpolyPolyCoeffDef_20 G) + C (a : K[X]) * (X * derivative (mvpolyPolyCoeffDef_20 G)) =
      C ((a * N : ℕ) : K[X]) * mvpolyPolyCoeffDef_20 G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom) (mvpoly_poly_deriv_eq_lem_126 hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X, ← derivative_map] at e
  rw [← deriv_coeff_eq_lem_66]
  simpa [mvpolyPolyCoeffDef_20] using e

private theorem mvpoly_poly_eq_lem_2126 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvpolyPolyMvpolyDef_416 G) = mvpolyPolyMvpolyDef_416 (G.map (MvPolynomial.map f)) := by
  simp only [mvpolyPolyMvpolyDef_416, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

theorem mvpoly_poly_eq_lem_2078 (G : (ArtinGaloisNs1316 K)[X]) : mvpolyPolyMvpolyDef_374 (mvpolyPolyMvpolyDef_416 G) = mvpolyPolyCoeffDef_20 G := by
  rw [mvpolyPolyMvpolyDef_374, mvpolyPolyMvpolyDef_416, mvpolyPolyCoeffDef_20, Polynomial.map]
  rw [show (MvPolynomial.aeval ![(1 : K[X][X]), X, C X]) (eval₂ (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom
      (MvPolynomial.X 1) G) = eval₂ ((MvPolynomial.aeval ![(1 : K[X][X]), X, C X]).toRingHom.comp
      (MvPolynomial.rename ![(0 : Fin 3), 2]).toRingHom) (MvPolynomial.aeval ![(1 : K[X][X]), X, C X] (MvPolynomial.X 1)) G
    from Polynomial.hom_eval₂ _ _ _ _]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

theorem mvpoly_poly_eq_zero_lem_176 (a : ℕ) (n : ℤ) : ConvexMeasureNs1494 a n (0 : K[X][X]) := fun i h => (h (coeff_zero i)).elim

theorem core_arithmetic_prop_lem_2660 (a : ℕ) : ConvexMeasureNs1494 a 0 (1 : K[X][X]) := by
  intro i hi
  rw [coeff_one] at hi ⊢
  split_ifs at hi ⊢ with h
  · subst h; simp
  · exact (hi rfl).elim

theorem coeff_iff_lem_68 {a : ℕ} {n : ℤ} {u : K[X][X]} :
    ConvexMeasureNs1494 a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  constructor
  · intro h i j hij
    have hi : u.coeff i ≠ 0 := fun e => hij (by rw [e, coeff_zero])
    have h1 := h i hi
    have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
    linarith
  · intro h i hi
    exact h i _ (leadingCoeff_ne_zero.mpr hi)

theorem coeff_nat_deg_eq_lem_18 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : ConvexMeasureNs1494 a n u) (c : K[X]) : ConvexMeasureNs1494 a (n + c.natDegree) (C c * u) := by
  intro i hi
  rw [coeff_C_mul] at hi ⊢
  have h1 := hu i (right_ne_zero_of_mul hi)
  have h2 : ((c * u.coeff i).natDegree : ℤ) ≤ c.natDegree + (u.coeff i).natDegree := by
    exact_mod_cast natDegree_mul_le
  linarith

theorem sum_eq_lem_1000 (h0 : WittSubspaceStruct126) {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, ConvexMeasureNs1494 a n (f i)) : ConvexMeasureNs1494 a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (ConvexMeasureNs1494 a n) (fun u v hu core_arithmetic_eq_lem_15176 => ((h0 K a).2.1 n u v hu core_arithmetic_eq_lem_15176).1) (mvpoly_poly_eq_zero_lem_176 a n) hf

theorem abs_eq_lem_1294 (h0 : WittSubspaceStruct126) {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : ConvexMeasureNs1494 a n u) (k : ℕ) : ConvexMeasureNs1494 a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using core_arithmetic_prop_lem_2660 (K := K) a
  | succ k ih =>
    rw [pow_succ]
    have := (h0 K a).1 _ _ _ _ ih hu
    convert this using 1; push_cast; ring

theorem witt_subspace_le_lem_72 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) : ConvexMeasureNs1494 a (a * N) (mvpolyPolyCoeffDef_20 G) := by
  intro i hi
  rw [coeff_eq_of_mvpoly_poly_lem_172] at hi ⊢
  by_cases convexMeasureDef_912 : i ≤ N
  · have h1 := nat_deg_le_lem_176 (hG.hom i convexMeasureDef_912)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel convexMeasureDef_912]
    have h3 : ((mvpolyPolyDef_1364 (G.coeff i)).natDegree : ℤ) + a * i ≤ ((a * (N - i) + a * i : ℕ) : ℤ) := by
      push_cast; exact_mod_cast Nat.add_le_add_right h1 _
    rw [h2] at h3; exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi; exact (hi (by simp [mvpolyPolyDef_1364])).elim

theorem supp_coeff_mem_of_mvpoly_poly_lem_150 (P : MvPolynomial (Fin 3) K) :
    mvpolyPolyMvpolyDef_374 P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [mvpolyPolyMvpolyDef_374, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

theorem witt_subspace_prop_of_mvpoly_poly_lem_224 {a e : ℕ} {P : MvPolynomial (Fin 3) K} (hP : P.IsWeightedHomogeneous (complexAnalyticDef_128 a) e) :
    ConvexMeasureNs1494 a e (mvpolyPolyMvpolyDef_374 P) := by
  rw [coeff_iff_lem_68]
  intro i j hij
  rw [supp_coeff_mem_of_mvpoly_poly_lem_150, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  by_cases h1 : m 1 ≤ i
  · rw [if_pos h1] at hm0
    split_ifs at hm0 with h2
    · rw [coeff_C_mul_X_pow] at hm0
      split_ifs at hm0 with h3
      · have hw := hP (MvPolynomial.mem_support_iff.mp hm)
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, complexAnalyticDef_128] at hw
        have hi : i = m 1 := by omega
        subst hi h3
        have : m 2 + a * m 1 ≤ e := by rw [← hw]; nlinarith
        exact_mod_cast this
      · exact (hm0 rfl).elim
    · exact (hm0 (by simp)).elim
  · rw [if_neg h1] at hm0; exact (hm0 (by simp)).elim

def matrixDerivCoeffDef_4 (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) *
      derivative G ^ k

theorem deriv_dvd_lem_14 (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) - matrixDerivCoeffDef_4 G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have h_le_hyp_9776 : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have IsPolyCoeffNatDegLePred6 : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp [B]
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [B, χ]
  rw [aeval_eq_sum_range, IsPolyCoeffNatDegLePred6, Finset.sum_range_succ', pow_zero, ← Algebra.algebraMap_eq_smul_one] at h_le_hyp_9776
  have hb : AdjoinRoot.mk G (matrixDerivCoeffDef_4 G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [matrixDerivCoeffDef_4, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow, map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * h_le_hyp_9776

theorem witt_subspace_prop_of_nat_deg_lem_10 (h0 : WittSubspaceStruct126) (h_deriv_hyp_28 : MatrixCoeffNatDegStruct) {a N : ℕ} {G : K[X][X]} (hG : G.Monic) (IsPolyCoeffNatDegLePred6 : G.natDegree = N)
    (hN : 1 ≤ N) (hw : ConvexMeasureNs1494 a (a * N) G) : ConvexMeasureNs1494 a (a * (N - 1) * (N - 1)) (matrixDerivCoeffDef_4 G hG) := by
  have hw' : ConvexMeasureNs1494 a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : ConvexMeasureNs1494 a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    have := (h0 K a).2.2.2.2.1 _ _ hw
    convert this using 1; push_cast [Nat.cast_sub hN]; ring
  refine sum_eq_lem_1000 h0 _ _ fun k hk => ?_
  rw [Finset.mem_range, IsPolyCoeffNatDegLePred6] at hk
  have hc := coeff_nat_deg_eq_lem_18 (abs_eq_lem_1294 h0 hd k) (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1))
  refine (h0 K a).2.2.1 _ _ _ ?_ hc
  have h1 := h_deriv_hyp_28 K a N (a * (N - 1)) G (derivative G) hG IsPolyCoeffNatDegLePred6 hw' hd (N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 : k * (a * (N - 1)) + (C ((-1 : K) ^ (G.natDegree + 1)) *
      (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis (AdjoinRoot.mk G (derivative G))).charpoly.coeff
        (k + 1)).natDegree ≤ (N - 1) * (a * (N - 1)) := e1 ▸ Nat.add_le_add_left h2 _
  have h4 := (Nat.cast_le (α := ℤ)).mpr h3
  push_cast [Nat.cast_sub hN] at h4 ⊢
  linarith

theorem mvpoly_poly_deriv_eq_lem_62 (n : ℕ) : ((n : ArtinGaloisNs1316 K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem deriv_coeff_prop_of_mvpoly_poly_lem_2 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · have := (hG.hom (i + 1) hi).mul (mvpoly_poly_deriv_eq_lem_62 (K := K) i)
    convert this using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) {i : ℕ}
    (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem mvpoly_poly_deriv_eq_lem_26 (G : (ArtinGaloisNs1316 K)[X]) (α β : K) (lam : ArtinGaloisNs1316 K) (i : ℕ) :
    (mvpolyPolyDerivDef_68 G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) * ((i : ArtinGaloisNs1316 K) + 1)) := by
  simp [mvpolyPolyDerivDef_68, mvpoly_poly_deriv_eq_lem_104, coeff_derivative]

theorem coeff_eq_zero_lem_156 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) (α β : K) (lam : ArtinGaloisNs1316 K) {i : ℕ}
    (hi : N ≤ i) : (mvpolyPolyDerivDef_68 G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | h
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · subst h; exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [mvpoly_poly_deriv_eq_lem_26, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1) (by rw [hG.deg]; omega), hc]
  simp

theorem coeff_prop_lem_32 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) (ha : 1 ≤ a) (α β : K)
    {lam : ArtinGaloisNs1316 K} (val_fld_4140 : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((mvpolyPolyDerivDef_68 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have matrix_linear_eq_lem_9940 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 matrix_linear_eq_lem_9940
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul (MvPolynomial.IsHomogeneous.pderiv (i := 0) (hG.hom i hi.le))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul (MvPolynomial.IsHomogeneous.pderiv (i := 1) (hG.hom i hi.le))
    have matrix_linear_le_lem_2088 := val_fld_4140.mul ((hG.hom (i + 1) hi).mul (mvpoly_poly_deriv_eq_lem_62 (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at matrix_linear_le_lem_2088
    rw [mvpoly_poly_deriv_eq_lem_26]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at matrix_linear_le_lem_2088
    exact (t1.add t2).add matrix_linear_le_lem_2088
  · rw [coeff_eq_zero_lem_156 hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_eq_zero_lem_288 {a N : ℕ} {G : (ArtinGaloisNs1316 K)[X]} (hG : PolynomialRingsNs232 a N G) (ha : 1 ≤ a) (α β : K) (lam : ArtinGaloisNs1316 K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (mvpolyPolyDerivDef_68 G α β lam).coeff i = 0 := by
  refine coeff_eq_zero_lem_156 hG α β lam (not_lt.mp fun h => ?_)
  have matrix_linear_eq_lem_9940 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at matrix_linear_eq_lem_9940
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

theorem deriv_eq_lem_506 (G : (ArtinGaloisNs1316 K)[X]) (α β : K) (lam : ArtinGaloisNs1316 K) :
    mvpolyPolyCoeffDef_20 (mvpolyPolyDerivDef_68 G α β lam) = C (C α) * mvpolyPolyCoeffDef_20 (val_iff_lem_160 0 G) + C (C β) * matrix_det_sum_eq_lem (mvpolyPolyCoeffDef_20 G) + C (mvpolyPolyDef_1364 lam) * derivative (mvpolyPolyCoeffDef_20 G) := by
  rw [← deriv_coeff_eq_lem_66, deriv_eq_lem_440]
  simp [mvpolyPolyDerivDef_68, mvpolyPolyCoeffDef_20, mvpolyPolyDef_1364, Polynomial.map_add, Polynomial.map_mul, Polynomial.algebraMap_apply]

theorem witt_subspace_prop_of_coeff_lem_18 (h0 : WittSubspaceStruct126) (h_deriv_hyp_28 : MatrixCoeffNatDegStruct)
    (hres : ∀ {K : Type} [Field K] {a N w : ℕ} {G H : (ArtinGaloisNs1316 K)[X]}, PolynomialRingsNs232 a N G →
      (∀ i, (H.coeff i).IsHomogeneous (w - a * i)) → (∀ i, w < a * i → H.coeff i = 0) →
        (tensor_liouville_le_lem_2 G H).IsHomogeneous (N * w)) : IsWittMvpolyPolyExistsPred2 := by
  intro p _ K _ _ _ a N IsNormExistsPred56 C0 hL
  obtain ⟨α, β, lam, hd⟩ := hL.data
  have hF := hd.form
  have hm := nat_deg_eq_lem_58 hF
  have IsPolyCoeffNatDegLePred6 := mvpoly_poly_nat_deg_eq_lem_18 hF
  have ha := hd.a1
  have hN2 := hd.N2
  have hD := hres hF (deriv_coeff_prop_of_mvpoly_poly_lem_2 hF) (fun i hi => deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 hF hi)
  have hΦ := hres hF (coeff_prop_lem_32 hF ha α β hd.val_fld_4140) (fun i hi => coeff_eq_zero_lem_288 hF ha α β lam hi)
  have hnorm : mvpolyPolyDef_1364 (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))) =
      Algebra.norm K[X] (AdjoinRoot.mk (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))
        (derivative (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))))) := by
    rw [deriv_eq_lem_440]; exact matrix_linear_eq_lem_9520 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have h_tot_deg_le_hyp_74 : (mvpolyPolyDef_1364 (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))))).natDegree =
      a * N * (N - 1) := by
    rw [nat_deg_eq_of_mvpoly_poly_lem_24 hD hL.mvpoly_poly_fld_10]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨matrixDerivCoeffDef_4 _ hm, ?_⟩
  refine ⟨ha, hN2, hm, IsPolyCoeffNatDegLePred6, witt_subspace_le_lem_72 hF, irred_prop_lem_22 hF hd.complex_analytic_eq_zero_of_mvpoly_poly_lem_12, hnorm, h_tot_deg_le_hyp_74,
    witt_subspace_prop_of_nat_deg_lem_10 h0 h_deriv_hyp_28 hm IsPolyCoeffNatDegLePred6 (by omega) (witt_subspace_le_lem_72 hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact deriv_dvd_lem_14 _ hm
  · have := witt_subspace_prop_of_mvpoly_poly_lem_224 hL.hom
    convert this using 1; push_cast; ring
  · have h1 : mvpolyPolyMvpolyDef_374 (MvPolynomial.pderiv 1 (mvpolyPolyMvpolyDef_416 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))) =
        derivative (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))) := by rw [← mvpoly_poly_deriv_lt_lem_8, mvpoly_poly_eq_lem_2078]
    have h2 := mvpoly_poly_eq_lem_2078 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))
    have h3 : mvpolyPolyMvpolyDef_374 (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by simp [mvpolyPolyMvpolyDef_374]
    rw [mvpoly_poly_deriv_lt_lem_8, hL.discrDef_14 1, mvpoly_poly_eq_lem_2126]
    simp only [mvpolyPolyMvpolyDef_374] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : mvpolyPolyMvpolyDef_374 (MvPolynomial.pderiv 2 (mvpolyPolyMvpolyDef_416 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))) =
        matrix_det_sum_eq_lem (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))) := by rw [← mvpoly_poly_deriv_eq_lem_6, mvpoly_poly_eq_lem_2078]
    have h2 := mvpoly_poly_eq_lem_2078 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))
    have h3 : mvpolyPolyMvpolyDef_374 (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by simp [mvpolyPolyMvpolyDef_374]
    rw [mvpoly_poly_deriv_eq_lem_6, hL.discrDef_14 2, mvpoly_poly_eq_lem_2126]
    simp only [mvpolyPolyMvpolyDef_374] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, submoduleDef_184]
  · refine ⟨C (mvpolyPolyDef_1364 lam) - C (C ((a : K) * α)) * X, C (C β - C α * X), fun h hΔ h_step_hyp_48670 => ?_⟩
    have key : AdjoinRoot.mk (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))
        ((C (mvpolyPolyDef_1364 lam) - C (C ((a : K) * α)) * X) * derivative (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))) +
          C (C β - C α * X) * matrix_det_sum_eq_lem (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))) =
        AdjoinRoot.mk (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28))) (mvpolyPolyCoeffDef_20 (mvpolyPolyDerivDef_68 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := deriv_eq_lem_822 hF
      rw [deriv_eq_lem_506]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : mvpolyPolyDef_1364 (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (mvpolyPolyDerivDef_68 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (mvpolyPolyCoeffDef_20 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))
          (mvpolyPolyCoeffDef_20 (mvpolyPolyDerivDef_68 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) α β lam))) :=
      matrix_linear_eq_lem_9520 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at h_step_hyp_48670
    have hD0 : mvpolyPolyDef_1364 (tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)) (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_28)))) ≠ 0 := by
      intro e; rw [e, natDegree_zero] at h_tot_deg_le_hyp_74; omega
    have h_deriv_hyp_28 : h ≠ 0 := by rintro rfl; exact hD0 (zero_dvd_iff.mp hΔ)
    have := hd.R (artin_galois_eq_lem_1890 h.natDegree h) (nat_deg_dvd_lem_2 hD hΔ) (nat_deg_dvd_lem_2 hΦ h_step_hyp_48670)
    rwa [nat_deg_tot_deg_eq_lem h_deriv_hyp_28] at this

theorem witt_subspace_eq_lem_2364 (h0 : WittSubspaceStruct126) (h_deriv_hyp_28 : MatrixCoeffNatDegStruct) : IsWittMvpolyPolyExistsPred2 :=
  witt_subspace_prop_of_coeff_lem_18 h0 h_deriv_hyp_28 fun hG hH h_lt_hyp_1960 => matrix_linear_prop_of_coeff_lem_6 hG hH h_lt_hyp_1960

end Arithmetic2.D
