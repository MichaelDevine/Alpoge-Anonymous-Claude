import Proofs.PolynomialRings.CurvesMvpolyPolyCoeff
import Proofs.WittSubspace.CurvesWeightWeightedHomogIff
import Proofs.CoreArithmetic.CurvesMvpolyPolyEq
import Proofs.CombinatoricsGraph.CurvesCombinatoricsGraphNat

noncomputable section
namespace ExplicitBounds.Curves
open Polynomial

variable {K : Type} [Field K]

theorem deriv_coeff_eq_lem_82 (u : K[X][X]) (i : ℕ) : (derivDef_132 u).coeff i = derivative (u.coeff i) := by
  simp only [derivDef_132, Polynomial.sum_def, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, derivative_zero]

private theorem deriv_eq_lem_56 (u v : K[X][X]) : derivDef_132 (u + v) = derivDef_132 u + derivDef_132 v := by
  ext1 i; simp [deriv_coeff_eq_lem_82]

private theorem deriv_coeff_lt_lem_6 (c : K[X]) : derivDef_132 (C c) = C (derivative c) := by
  ext1 i; rw [deriv_coeff_eq_lem_82, coeff_C, coeff_C]; split_ifs <;> simp

private theorem deriv_abs_lt_lem_2 (u : K[X][X]) : derivDef_132 (u * X) = derivDef_132 u * X := by
  ext1 i; rcases i with _ | i <;> simp [deriv_coeff_eq_lem_82]

private theorem deriv_eq_lem_644 (u : K[X][X]) (c : K[X]) :
    derivDef_132 (u * C c) = derivDef_132 u * C c + u * C (derivative c) := by
  ext1 i; simp [deriv_coeff_eq_lem_82, coeff_mul_C, derivative_mul]

private theorem mvpoly_poly_deriv_eq_lem_102 (F : Arithmetic2.D.ArtinGaloisNs1316 K) :
    derivative (mvpolyPolyDef_348 F) = mvpolyPolyDef_348 (MvPolynomial.pderiv 1 F) := by
  induction F using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyDef_348]
  | add P Q hP hQ => simp only [mvpolyPolyDef_348, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyDef_348, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring

private theorem mvpoly_poly_deriv_eq_lem_90 (P : MvPolynomial (Fin 3) K) :
    derivative (mvpolyPolyMvpolyDef_50 P) = mvpolyPolyMvpolyDef_50 (MvPolynomial.pderiv 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyMvpolyDef_50]
  | add P Q hP hQ => simp only [mvpolyPolyMvpolyDef_50, map_add] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyMvpolyDef_50, map_mul, derivative_mul, Derivation.leibniz, smul_eq_mul,
      map_add] at *
    rw [hP]
    fin_cases j
    · simp [MvPolynomial.pderiv_X]
    · simp [MvPolynomial.pderiv_X]; ring
    · simp [MvPolynomial.pderiv_X]; ring

private theorem mvpoly_poly_deriv_eq_lem_72 (P : MvPolynomial (Fin 3) K) :
    derivDef_132 (mvpolyPolyMvpolyDef_50 P) = mvpolyPolyMvpolyDef_50 (MvPolynomial.pderiv 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C k => simp [mvpolyPolyMvpolyDef_50, Polynomial.algebraMap_apply, deriv_coeff_lt_lem_6]
  | add P Q hP hQ => simp only [mvpolyPolyMvpolyDef_50, map_add, deriv_eq_lem_56] at *; rw [hP, hQ]
  | mul_X P j hP =>
    simp only [mvpolyPolyMvpolyDef_50, map_mul, Derivation.leibniz, smul_eq_mul, map_add] at *
    fin_cases j
    · simpa [MvPolynomial.pderiv_X] using hP
    · simp [MvPolynomial.pderiv_X, deriv_abs_lt_lem_2, hP]; ring
    · simp [MvPolynomial.pderiv_X, deriv_eq_lem_644, hP]; ring

theorem mvpoly_poly_deriv_eq_lem_34 (i : Fin 2) (G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]) (n : ℕ) : (Arithmetic2.D.val_iff_lem_160 i G).coeff n
    = MvPolynomial.pderiv i (G.coeff n) := by
  simp only [Arithmetic2.D.val_iff_lem_160, finsetSum_coeff, coeff_monomial, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private theorem deriv_eq_lem_640 (G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]) :
    derivative (mvpolyPolyDef_462 G) = mvpolyPolyDef_462 (derivative G) := by
  simp only [mvpolyPolyDef_462, derivative_map]

private theorem witt_subspace_eq_lem_82 (G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]) :
    mvpolyPolyDef_462 (Arithmetic2.D.val_iff_lem_160 1 G) = derivDef_132 (mvpolyPolyDef_462 G) := by
  ext1 n
  rw [supp_coeff_mem_of_mvpoly_poly_lem_60, deriv_coeff_eq_lem_82, supp_coeff_mem_of_mvpoly_poly_lem_60, mvpoly_poly_deriv_eq_lem_34,
    mvpoly_poly_deriv_eq_lem_102]

private theorem deriv_coeff_eq_lem_70 {R : Type*} [CommSemiring R] (q : R[X]) (n : ℕ) :
    (X * derivative q).coeff n = n * q.coeff n := by
  rcases n with _ | n
  · simp
  · rw [coeff_X_mul, coeff_derivative]; push_cast; ring

private theorem deriv_eq_of_weighted_homog_lem {a N : ℕ} {G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]} (hG : Arithmetic2.D.PolynomialRingsNs232 a N G) :
    C (MvPolynomial.X 0) * Arithmetic2.D.val_iff_lem_160 0 G + C (MvPolynomial.X 1) * Arithmetic2.D.val_iff_lem_160 1 G +
      C (a : Arithmetic2.D.ArtinGaloisNs1316 K) * (X * derivative G) = C ((a * N : ℕ) : Arithmetic2.D.ArtinGaloisNs1316 K) * G := by
  ext1 n
  simp only [coeff_add, coeff_C_mul, mvpoly_poly_deriv_eq_lem_34, deriv_coeff_eq_lem_70]
  by_cases hn : n ≤ N
  · have e := (hG.hom n hn).sum_X_mul_pderiv
    rw [Fin.sum_univ_two, nsmul_eq_mul] at e
    have h : ((a * (N - n) : ℕ) : Arithmetic2.D.ArtinGaloisNs1316 K) + (a : Arithmetic2.D.ArtinGaloisNs1316 K) * n = ((a * N : ℕ) :
        Arithmetic2.D.ArtinGaloisNs1316 K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, ← mul_add, Nat.sub_add_cancel hn]
    linear_combination e + G.coeff n * h
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)]; simp

private theorem deriv_eq_lem_478 {a N : ℕ} {G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]}
    (hG : Arithmetic2.D.PolynomialRingsNs232 a N G) :
    mvpolyPolyDef_462 (Arithmetic2.D.val_iff_lem_160 0 G) + C X * derivDef_132 (mvpolyPolyDef_462 G) +
      C (a : K[X]) * (X * derivative (mvpolyPolyDef_462 G)) =
      C ((a * N : ℕ) : K[X]) * mvpolyPolyDef_462 G := by
  have e := congrArg (Polynomial.map (MvPolynomial.aeval ![(1 : K[X]), (X : K[X])]).toRingHom)
    (deriv_eq_of_weighted_homog_lem hG)
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_X,
    ← derivative_map] at e
  rw [← witt_subspace_eq_lem_82]
  simpa [mvpolyPolyDef_462] using e

private theorem mvpoly_poly_eq_lem_452 {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (G : (MvPolynomial (Fin 2) R)[X]) :
    MvPolynomial.map f (mvpolyPolyMvpolyDef_146 G) = mvpolyPolyMvpolyDef_146 (G.map (MvPolynomial.map f)) := by
  simp only [mvpolyPolyMvpolyDef_146, Polynomial.hom_eval₂, Polynomial.eval₂_map, MvPolynomial.map_X]
  congr 1
  refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_) <;> simp

private theorem witt_subspace_eq_lem_1600 (G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]) :
    mvpolyPolyMvpolyDef_50 (mvpolyPolyMvpolyDef_146 G) = mvpolyPolyDef_462 G := by
  change (MvPolynomial.aeval _).toRingHom (eval₂ _ _ G) = _
  rw [mvpolyPolyDef_462, Polynomial.map, Polynomial.hom_eval₂]
  congr 1
  · refine MvPolynomial.ringHom_ext (fun r => ?_) (fun i => ?_)
    · simp [Polynomial.algebraMap_apply]
    · fin_cases i <;> simp
  · simp

private theorem coeff_iff_lem_46 {a : ℕ} {n : ℤ} {u : K[X][X]} :
    CombinatoricsGraphNs552 a n u ↔ ∀ i j, (u.coeff i).coeff j ≠ 0 → (j + a * i : ℤ) ≤ n := by
  refine ⟨fun h i j hij => ?_, fun h i hi => h i _ (leadingCoeff_ne_zero.mpr hi)⟩
  have h1 := h i fun e => hij (by rw [e, coeff_zero])
  have h2 : (j : ℤ) ≤ (u.coeff i).natDegree := by exact_mod_cast le_natDegree_of_ne_zero hij
  linarith

private theorem nat_deg_prop_lem_10 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : CombinatoricsGraphNs552 a n u) (c : K[X]) :
    CombinatoricsGraphNs552 a (n + c.natDegree) (C c * u) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using CombinatoricsGraphNs552.mvpoly_poly_eq_lem_20 (K := K) (a := a) _
  · exact (CombinatoricsGraphNs552.nat_deg_iff_lem_4 hc).mpr hu

private theorem sum_mem_lem_694 {a : ℕ} {n : ℤ} {ι : Type*} (s : Finset ι) (f : ι → K[X][X])
    (hf : ∀ i ∈ s, CombinatoricsGraphNs552 a n (f i)) : CombinatoricsGraphNs552 a n (∑ i ∈ s, f i) :=
  Finset.sum_induction f (CombinatoricsGraphNs552 a n) (fun _ _ => CombinatoricsGraphNs552.add) (CombinatoricsGraphNs552.mvpoly_poly_eq_lem_20 n) hf

private theorem core_arithmetic_prop_lem_1518 {a : ℕ} {n : ℤ} {u : K[X][X]} (hu : CombinatoricsGraphNs552 a n u) (k : ℕ) :
    CombinatoricsGraphNs552 a (k * n) (u ^ k) := by
  induction k with
  | zero => simpa using CombinatoricsGraphNs552.coeff_nat_deg_exists_lem_2 (K := K) (a := a) 0 0
  | succ k ih => rw [pow_succ]; convert ih.mul hu using 1; push_cast; ring

private theorem witt_subspace_prop_lem_188 {a N : ℕ} {G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]}
    (hG : Arithmetic2.D.PolynomialRingsNs232 a N G) : CombinatoricsGraphNs552 a (a * N) (mvpolyPolyDef_462 G) := by
  intro i hi
  rw [supp_coeff_mem_of_mvpoly_poly_lem_60] at hi ⊢
  by_cases convexMeasureDef_912 : i ≤ N
  · have h1 := nat_deg_le_lem_192 (hG.hom i convexMeasureDef_912)
    have h2 : a * (N - i) + a * i = a * N := by rw [← mul_add, Nat.sub_add_cancel convexMeasureDef_912]
    have h3 : ((mvpolyPolyDef_348 (G.coeff i)).natDegree + a * i : ℕ) ≤ a * N := by omega
    exact_mod_cast h3
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega)] at hi
    exact (hi (by simp [mvpolyPolyDef_348])).elim

private theorem supp_coeff_mem_of_mvpoly_poly_lem_46 (P : MvPolynomial (Fin 3) K) :
    mvpolyPolyMvpolyDef_50 P = ∑ m ∈ P.support, C (C (P.coeff m) * X ^ m 2) * X ^ m 1 := by
  conv_lhs => rw [P.as_sum]
  simp only [mvpolyPolyMvpolyDef_50, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_three]
  simp [Polynomial.algebraMap_apply]; ring

private theorem witt_subspace_prop_of_mvpoly_poly_lem_256 {a e : ℕ} {P : MvPolynomial (Fin 3) K}
    (hP : P.IsWeightedHomogeneous (wittSubspaceDef_870 a) e) : CombinatoricsGraphNs552 a e (mvpolyPolyMvpolyDef_50 P) := by
  rw [coeff_iff_lem_46]
  intro i j hij
  rw [supp_coeff_mem_of_mvpoly_poly_lem_46, finsetSum_coeff, finsetSum_coeff] at hij
  obtain ⟨m, hm, hm0⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
  rw [coeff_mul_X_pow', coeff_C] at hm0
  split_ifs at hm0 with h1 h2
  · rw [coeff_C_mul_X_pow] at hm0
    split_ifs at hm0 with h3
    · have : m 2 + a * m 1 ≤ e := by
        rw [← hP (MvPolynomial.mem_support_iff.mp hm)]
        simp [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_three, wittSubspaceDef_870]
        nlinarith
      obtain rfl : i = m 1 := by omega
      subst h3
      exact_mod_cast this
    · exact (hm0 rfl).elim
  · exact (hm0 (coeff_zero j)).elim
  · exact (hm0 (coeff_zero j)).elim

private def matrixDerivCoeffDef_4 (G : K[X][X]) (hG : G.Monic) : K[X][X] :=
  ∑ k ∈ Finset.range G.natDegree, C (C ((-1 : K) ^ (G.natDegree + 1)) *
    (Algebra.leftMulMatrix (AdjoinRoot.powerBasis' hG).basis
      (AdjoinRoot.mk G (derivative G))).charpoly.coeff (k + 1)) * derivative G ^ k

private theorem deriv_dvd_lem_14 (G : K[X][X]) (hG : G.Monic) :
    G ∣ C (Algebra.norm K[X] (AdjoinRoot.mk G (derivative G))) -
      matrixDerivCoeffDef_4 G hG * derivative G := by
  rw [← AdjoinRoot.mk_eq_zero]
  set B := (AdjoinRoot.powerBasis' hG).basis
  set x := AdjoinRoot.mk G (derivative G)
  set χ := (Algebra.leftMulMatrix B x).charpoly
  have h_le_hyp_9776 : aeval x χ = 0 := by
    apply Algebra.leftMulMatrix_injective B
    rw [map_zero, ← Polynomial.aeval_algHom_apply, Matrix.aeval_self_charpoly]
  have IsPolyCoeffNatDegLePred6 : χ.natDegree = G.natDegree := by rw [Matrix.charpoly_natDegree_eq_dim]; simp
  have hnorm : Algebra.norm K[X] x = (-1) ^ G.natDegree * χ.coeff 0 := by
    rw [Algebra.norm_eq_matrix_det B, Matrix.det_eq_sign_charpoly_coeff]; simp [χ]
  rw [aeval_eq_sum_range, IsPolyCoeffNatDegLePred6, Finset.sum_range_succ', pow_zero,
    ← Algebra.algebraMap_eq_smul_one] at h_le_hyp_9776
  have hb : AdjoinRoot.mk G (matrixDerivCoeffDef_4 G hG) * x =
      (-1) ^ (G.natDegree + 1) * ∑ k ∈ Finset.range G.natDegree, χ.coeff (k + 1) • x ^ (k + 1) := by
    rw [matrixDerivCoeffDef_4, map_sum, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [AdjoinRoot.mk_C, Algebra.smul_def, AdjoinRoot.algebraMap_eq, x, χ, B, pow_succ]
    ring
  rw [map_sub, map_mul, hb, AdjoinRoot.mk_C, ← AdjoinRoot.algebraMap_eq, hnorm, map_mul, map_pow,
    map_neg, map_one]
  linear_combination (-1 : AdjoinRoot G) ^ G.natDegree * h_le_hyp_9776

private theorem witt_subspace_prop_of_nat_deg_lem_6 {a N : ℕ} {G : K[X][X]} (hG : G.Monic)
    (IsPolyCoeffNatDegLePred6 : G.natDegree = N) (hN : 1 ≤ N) (hw : CombinatoricsGraphNs552 a (a * N) G) :
    CombinatoricsGraphNs552 a (a * (N - 1) * (N - 1)) (matrixDerivCoeffDef_4 G hG) := by
  have hw' : CombinatoricsGraphNs552 a ((a * N : ℕ) : ℤ) G := by push_cast; exact hw
  have hd : CombinatoricsGraphNs552 a ((a * (N - 1) : ℕ) : ℤ) (derivative G) := by
    convert hw.deriv_coeff_eq_lem_20 using 1; push_cast [Nat.cast_sub hN]; ring
  refine sum_mem_lem_694 _ _ fun k hk => ?_
  rw [Finset.mem_range, IsPolyCoeffNatDegLePred6] at hk
  refine CombinatoricsGraphNs552.mono ?_ (nat_deg_prop_lem_10 (core_arithmetic_prop_lem_1518 hd k) _)
  have h1 := matrix_coeff_nat_deg_le_lem hG IsPolyCoeffNatDegLePred6 hw' hd (i := N - 1 - k) (by omega)
  rw [show N - (N - 1 - k) = k + 1 by omega] at h1
  have h2 := (natDegree_C_mul_le ((-1 : K) ^ (G.natDegree + 1)) _).trans h1
  have e1 : k * (a * (N - 1)) + (N - 1 - k) * (a * (N - 1)) = (N - 1) * (a * (N - 1)) := by
    rw [← add_mul]; congr 1; omega
  have h3 := (Nat.cast_le (α := ℤ)).mpr (e1 ▸ Nat.add_le_add_left h2 (k * (a * (N - 1))))
  push_cast [Nat.cast_sub hN] at h3 ⊢
  linarith

private theorem mvpoly_poly_deriv_eq_lem_62 (n : ℕ) :
    ((n : Arithmetic2.D.ArtinGaloisNs1316 K) + 1).IsHomogeneous 0 := by
  simpa using MvPolynomial.isHomogeneous_C (Fin 2) ((n : K) + 1)

theorem deriv_coeff_prop_of_mvpoly_poly_lem_2 {a N : ℕ} {G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]}
    (hG : Arithmetic2.D.PolynomialRingsNs232 a N G) (i : ℕ) :
    ((derivative G).coeff i).IsHomogeneous (a * (N - 1) - a * i) := by
  rw [coeff_derivative]
  by_cases hi : i + 1 ≤ N
  · convert (hG.hom (i + 1) hi).mul (mvpoly_poly_deriv_eq_lem_62 (K := K) i)
      using 1
    rw [← mul_tsub, add_zero, show N - 1 - i = N - (i + 1) by omega]
  · rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 {a N : ℕ} {G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]} (hG : Arithmetic2.D.PolynomialRingsNs232 a N G)
    {i : ℕ} (hi : a * (N - 1) < a * i) : (derivative G).coeff i = 0 := by
  have := lt_of_mul_lt_mul_left hi (Nat.zero_le a)
  rw [coeff_derivative, coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; omega), zero_mul]

theorem mvpoly_poly_deriv_eq_lem_154 (G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]) (α β : K) (lam : Arithmetic2.D.ArtinGaloisNs1316 K) (i : ℕ) :
    (Arithmetic2.D.mvpolyPolyDerivDef_68 G α β lam).coeff i = MvPolynomial.C α * MvPolynomial.pderiv 0 (G.coeff i) +
      MvPolynomial.C β * MvPolynomial.pderiv 1 (G.coeff i) + lam * (G.coeff (i + 1) *
        ((i : Arithmetic2.D.ArtinGaloisNs1316 K) + 1)) := by
  simp [Arithmetic2.D.mvpolyPolyDerivDef_68, mvpoly_poly_deriv_eq_lem_34, coeff_derivative]

private theorem coeff_eq_zero_lem_252 {a N : ℕ} {G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]}
    (hG : Arithmetic2.D.PolynomialRingsNs232 a N G) (α β : K) (lam : Arithmetic2.D.ArtinGaloisNs1316 K) {i : ℕ} (hi : N ≤ i) :
    (Arithmetic2.D.mvpolyPolyDerivDef_68 G α β lam).coeff i = 0 := by
  obtain ⟨c, hc⟩ : ∃ c : K, G.coeff i = MvPolynomial.C c := by
    rcases hi.lt_or_eq with h | rfl
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt (by rw [hG.deg]; exact h)]; simp⟩
    · exact ⟨1, by rw [← hG.deg, hG.monic.coeff_natDegree]; simp⟩
  rw [mvpoly_poly_deriv_eq_lem_154, coeff_eq_zero_of_natDegree_lt (p := G) (n := i + 1)
    (by rw [hG.deg]; omega), hc]
  simp

private theorem coeff_prop_lem_36 {a N : ℕ} {G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]}
    (hG : Arithmetic2.D.PolynomialRingsNs232 a N G) (ha : 1 ≤ a) (α β : K) {lam : Arithmetic2.D.ArtinGaloisNs1316 K}
    (val_fld_4140 : lam.IsHomogeneous (a - 1)) (i : ℕ) :
    ((Arithmetic2.D.mvpolyPolyDerivDef_68 G α β lam).coeff i).IsHomogeneous (a * N - 1 - a * i) := by
  by_cases hi : i < N
  · have e1 : a * (N - i) = a * N - a * i := mul_tsub a N i
    have e2 : a * (N - (i + 1)) = a * N - a * (i + 1) := mul_tsub a N (i + 1)
    have matrix_linear_eq_lem_9940 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a hi
    rw [mul_add, mul_one] at e2 matrix_linear_eq_lem_9940
    have t1 := (MvPolynomial.isHomogeneous_C (Fin 2) α).mul
      ((hG.hom i hi.le).pderiv (i := 0))
    have t2 := (MvPolynomial.isHomogeneous_C (Fin 2) β).mul
      ((hG.hom i hi.le).pderiv (i := 1))
    have matrix_linear_le_lem_2088 := val_fld_4140.mul ((hG.hom (i + 1) hi).mul
      (mvpoly_poly_deriv_eq_lem_62 (K := K) i))
    rw [e1] at t1 t2
    rw [e2] at matrix_linear_le_lem_2088
    rw [mvpoly_poly_deriv_eq_lem_154]
    generalize a * N = P at *
    generalize a * i = Q at *
    rw [show 0 + (P - Q - 1) = P - 1 - Q by omega] at t1 t2
    rw [show a - 1 + (P - (Q + a) + 0) = P - 1 - Q by omega] at matrix_linear_le_lem_2088
    exact (t1.add t2).add matrix_linear_le_lem_2088
  · rw [coeff_eq_zero_lem_252 hG α β lam (by omega)]
    exact MvPolynomial.isHomogeneous_zero _ _ _

theorem coeff_eq_zero_lem_310 {a N : ℕ} {G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]}
    (hG : Arithmetic2.D.PolynomialRingsNs232 a N G) (ha : 1 ≤ a) (α β : K) (lam : Arithmetic2.D.ArtinGaloisNs1316 K)
    {i : ℕ} (hi : a * N - 1 < a * i) : (Arithmetic2.D.mvpolyPolyDerivDef_68 G α β lam).coeff i = 0 := by
  refine coeff_eq_zero_lem_252 hG α β lam (not_lt.mp fun h => ?_)
  have matrix_linear_eq_lem_9940 : a * (i + 1) ≤ a * N := Nat.mul_le_mul_left a h
  rw [mul_add, mul_one] at matrix_linear_eq_lem_9940
  generalize a * N = P at *
  generalize a * i = Q at *
  omega

private theorem deriv_eq_lem_174 (G : (Arithmetic2.D.ArtinGaloisNs1316 K)[X]) (α β : K)
    (lam : Arithmetic2.D.ArtinGaloisNs1316 K) :
    mvpolyPolyDef_462 (Arithmetic2.D.mvpolyPolyDerivDef_68 G α β lam) = C (C α) * mvpolyPolyDef_462 (Arithmetic2.D.val_iff_lem_160 0 G) +
      C (C β) * derivDef_132 (mvpolyPolyDef_462 G) +
        C (mvpolyPolyDef_348 lam) * derivative (mvpolyPolyDef_462 G) := by
  rw [← witt_subspace_eq_lem_82, deriv_eq_lem_640]
  simp [Arithmetic2.D.mvpolyPolyDerivDef_68, mvpolyPolyDef_462, mvpolyPolyDef_348, Polynomial.map_add, Polynomial.map_mul]

theorem mvpoly_poly_prop_of_witt_lem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] [IsAlgClosed K] [CharP K p]
    {a N : ℕ} {IsNormExistsPred56 : (MvPolynomial (Fin 2) (WittVector p K))[X]} {C0 : MvPolynomial (Fin 3) K}
    (hL : CoreArithmeticNs3270 p K a N IsNormExistsPred56 C0) :
    ∃ b : K[X][X], DerivDerivIrredStruct p a N (mvpolyPolyDef_462 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))) b
      (mvpolyPolyMvpolyDef_50 C0)
      (mvpolyPolyDef_348 (Arithmetic2.D.tensor_liouville_le_lem_2 (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))
        (derivative (IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8))))) := by
  obtain ⟨α, β, lam, hd⟩ := hL.prop_fld_1484
  set G := IsNormExistsPred56.map (MvPolynomial.map wittPrimeDef_8) with h_step_hyp_17858
  have hF := hd.val_fld_6656
  have hm := polynomial_rings_prop_lem_210 hF
  have IsPolyCoeffNatDegLePred6 := nat_deg_eq_lem_208 hF
  have ha := hd.one_le
  have hN2 := hd.two_le
  have hD := witt_subspace_prop_of_coeff_lem_10 hF (deriv_coeff_prop_of_mvpoly_poly_lem_2 hF)
    fun i hi => deriv_coeff_eq_zero_of_mvpoly_poly_lem_2 hF hi
  have hΦ := witt_subspace_prop_of_coeff_lem_10 hF
    (coeff_prop_lem_36 hF ha α β hd.val_fld_3352)
    fun i hi => coeff_eq_zero_lem_310 hF ha α β lam hi
  have hnorm : mvpolyPolyDef_348 (Arithmetic2.D.tensor_liouville_le_lem_2 G (derivative G)) =
      Algebra.norm K[X] (AdjoinRoot.mk (mvpolyPolyDef_462 G) (derivative (mvpolyPolyDef_462 G))) := by
    rw [deriv_eq_lem_640]
    exact matrix_linear_eq_lem_9520 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
  have h_tot_deg_le_hyp_74 : (mvpolyPolyDef_348 (Arithmetic2.D.tensor_liouville_le_lem_2 G (derivative G))).natDegree =
      a * N * (N - 1) := by
    rw [nat_deg_eq_of_mvpoly_poly_lem_10 hD hL.mvpoly_poly_fld_4]; ring
  have hpos : 0 < a * N * (N - 1) := Nat.mul_pos (Nat.mul_pos ha (by omega)) (by omega)
  refine ⟨matrixDerivCoeffDef_4 _ hm, ha, hN2, hm, IsPolyCoeffNatDegLePred6, witt_subspace_prop_lem_188 hF,
    irred_prop_lem_24 hF hd.irreducible, hnorm, h_tot_deg_le_hyp_74,
    witt_subspace_prop_of_nat_deg_lem_6 hm IsPolyCoeffNatDegLePred6 (by omega) (witt_subspace_prop_lem_188 hF), ?_, ?_, ?_, ?_, ?_⟩
  · rw [hnorm]; exact deriv_dvd_lem_14 _ hm
  · convert witt_subspace_prop_of_mvpoly_poly_lem_256 hL.weighted_homog_eq_lem_32 using 1; push_cast; ring
  · have h1 : mvpolyPolyMvpolyDef_50 (MvPolynomial.pderiv 1 (mvpolyPolyMvpolyDef_146 G)) =
        derivative (mvpolyPolyDef_462 G) := by
      rw [← mvpoly_poly_deriv_eq_lem_90, witt_subspace_eq_lem_1600]
    have h2 := witt_subspace_eq_lem_1600 G
    have h3 : mvpolyPolyMvpolyDef_50 (MvPolynomial.X 1 : MvPolynomial (Fin 3) K) = X := by
      simp [mvpolyPolyMvpolyDef_50]
    rw [mvpoly_poly_deriv_eq_lem_90, hL.mvpoly_poly_fld_8 1, mvpoly_poly_eq_lem_452, ← h_step_hyp_17858]
    simp only [mvpolyPolyMvpolyDef_50] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3]
  · have h1 : mvpolyPolyMvpolyDef_50 (MvPolynomial.pderiv 2 (mvpolyPolyMvpolyDef_146 G)) =
        derivDef_132 (mvpolyPolyDef_462 G) := by
      rw [← mvpoly_poly_deriv_eq_lem_72, witt_subspace_eq_lem_1600]
    have h2 := witt_subspace_eq_lem_1600 G
    have h3 : mvpolyPolyMvpolyDef_50 (MvPolynomial.X 2 : MvPolynomial (Fin 3) K) = C X := by
      simp [mvpolyPolyMvpolyDef_50]
    rw [mvpoly_poly_deriv_eq_lem_72, hL.mvpoly_poly_fld_8 2, mvpoly_poly_eq_lem_452, ← h_step_hyp_17858]
    simp only [mvpolyPolyMvpolyDef_50] at h1 h2 h3 ⊢
    simp only [map_sub, map_mul, map_pow, h1, h2, h3, polynomialRingsDef_736]
  · refine ⟨C (mvpolyPolyDef_348 lam) - C (C ((a : K) * α)) * X, C (C β - C α * X),
      fun h hΔ h_step_hyp_48670 => ?_⟩
    have key : AdjoinRoot.mk (mvpolyPolyDef_462 G)
        ((C (mvpolyPolyDef_348 lam) - C (C ((a : K) * α)) * X) * derivative (mvpolyPolyDef_462 G) +
          C (C β - C α * X) * derivDef_132 (mvpolyPolyDef_462 G)) =
        AdjoinRoot.mk (mvpolyPolyDef_462 G) (mvpolyPolyDef_462 (Arithmetic2.D.mvpolyPolyDerivDef_68 G α β lam)) := by
      rw [AdjoinRoot.mk_eq_mk]
      refine ⟨C (C (-(((a * N : ℕ) : K) * α))), ?_⟩
      have e := deriv_eq_lem_478 hF
      rw [deriv_eq_lem_174]
      simp only [map_mul, map_sub, map_neg, map_natCast] at e ⊢
      push_cast at e ⊢
      linear_combination (-(C (C α) : K[X][X])) * e
    have hn2 : mvpolyPolyDef_348 (Arithmetic2.D.tensor_liouville_le_lem_2 G (Arithmetic2.D.mvpolyPolyDerivDef_68 G α β lam)) =
        Algebra.norm K[X] (AdjoinRoot.mk (mvpolyPolyDef_462 G)
          (mvpolyPolyDef_462 (Arithmetic2.D.mvpolyPolyDerivDef_68 G α β lam))) :=
      matrix_linear_eq_lem_9520 (MvPolynomial.aeval ![(1 : K[X]), X]).toRingHom hF.monic _
    rw [key, ← hn2] at h_step_hyp_48670
    have h0 : h ≠ 0 := by
      rintro rfl
      rw [zero_dvd_iff.mp hΔ, natDegree_zero] at h_tot_deg_le_hyp_74
      omega
    have := hd.prop_fld_2050 (mvpolyPolyCoeffDef_36 h.natDegree h) (nat_deg_dvd_lem_6 hD hΔ)
      (nat_deg_dvd_lem_6 hΦ h_step_hyp_48670)
    rwa [nat_deg_tot_deg_eq_lem_2 h0] at this

end ExplicitBounds.Curves
