import Proofs.ArtinGalois.ArtinGaloisNs1930ConstantsArtinGaloisEq

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

private lemma artin_galois_le_lem_1008 {Ω R : Type} [Field Ω] [CommSemiring R] (v : Valuation Ω ℤᵐ⁰)
    (f : R →+* Ω) (hf : ∀ a, v (f a) ≤ 1) {x : Ω} (hx : v x ≤ 1) (p : R[X]) :
    v (p.eval₂ f x) ≤ 1 := by
  rw [eval₂_eq_sum_range]
  refine v.map_sum_le fun n _ => ?_
  rw [v.map_mul, v.map_pow]
  exact mul_le_one' (hf _) (pow_le_one' hx n)

private lemma artin_galois_eq_zero_lem_432 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (v : Place Ω)
    (a : AlgebraicNumbers) : v.1 (algebraMap AlgebraicNumbers Ω a) ≤ 1 := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · exact (v.2.2 a ha).le

private lemma artin_galois_le_of_mvpoly_poly_lem_82 {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω]
    [Algebra AlgebraicNumbers Ω] (v : Place Ω) (i : K →+* AlgebraicNumbers) {t y : Ω} (ht : v.1 t ≤ 1) (hy : v.1 y ≤ 1)
    (P : (𝓞 K)[X][X]) : v.1 (value_2 ((algebraMap AlgebraicNumbers Ω).comp i) t y P) ≤ 1 :=
  artin_galois_le_lem_1008 v.1 _ (fun p => artin_galois_le_lem_1008 v.1 _
    (fun a => by simpa using artin_galois_eq_zero_lem_432 v (i a)) ht p) hy P

private lemma artin_galois_eq_lem_2348 {K : Type} [Field K] [NumberField K] {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω]
    (i : K →+* AlgebraicNumbers) (t y : Ω) (P : (𝓞 K)[X]) :
    value_2 ((algebraMap AlgebraicNumbers Ω).comp i) t y (.C P) =
      aeval t (P.map (i.comp (algebraMap (𝓞 K) K))) := by
  simp [value_2, aeval_def, eval₂_map, RingHom.comp_assoc]

private lemma artin_galois_le_lem_3526 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) {v : Place Ω}
    {b : AlgebraicNumbers} {e : ℕ} (core_arithmetic_eq_lem_15176 : C.Over v b e) : v.1 C.t ≤ 1 := by
  have h : v.1 (C.t - algebraMap AlgebraicNumbers Ω b) ≤ 1 := by
    rw [core_arithmetic_eq_lem_15176.2, ← exp_zero, exp_le_exp]
    omega
  simpa using v.1.map_add_le h (artin_galois_eq_zero_lem_432 v b)

private lemma polynomial_rings_prop_of_mvpoly_poly_lem_286 {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) {v : Place Ω}
    {b : AlgebraicNumbers} {e : ℕ} (core_arithmetic_eq_lem_15176 : C.Over v b e) {Q : AlgebraicNumbers[X]} (hQ : Q.eval b ≠ 0) :
    v.1 (aeval C.t Q) = 1 := by
  have hsplit := modByMonic_add_div Q (X - Polynomial.C b)
  rw [modByMonic_X_sub_C_eq_C_eval] at hsplit
  rw [← hsplit, map_add, map_mul, map_sub, aeval_C, aeval_X, aeval_C]
  have h1 : v.1 (algebraMap AlgebraicNumbers Ω (Q.eval b)) = 1 := v.2.2 _ hQ
  rw [v.1.map_add_eq_of_lt_left, h1]
  rw [h1, v.1.map_mul, core_arithmetic_eq_lem_15176.2]
  have hq : v.1 (aeval C.t (Q /ₘ (X - Polynomial.C b))) ≤ 1 := by
    rw [aeval_def]
    exact artin_galois_le_lem_1008 v.1 _ (artin_galois_eq_zero_lem_432 v) (artin_galois_le_lem_3526 C core_arithmetic_eq_lem_15176) _
  calc exp (-(e : ℤ)) * v.1 (aeval C.t (Q /ₘ (X - Polynomial.C b))) ≤
        exp (-(e : ℤ)) * 1 := by gcongr
    _ < 1 := by rw [mul_one, ← exp_zero, exp_lt_exp]; have := core_arithmetic_eq_lem_15176.1; omega

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : ArtinGaloisNs80 K δ Λ) (i : K →+* AlgebraicNumbers)
  {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (y : Ω)

theorem ArtinGaloisNs80.artin_galois_prop_lem_326 (h_step_hyp_56518 : NcardAbsStruct32) (hPK : DerivStruct6) (hN : ArtinGaloisStruct192)
    (hg : M.ArtinGaloisNs1996 i C y) {A : (𝓞 K)[X][X]} {L : ℝ} (hA : Sized2 A (2 * δ ^ 3) L) :
    IsIntegral (Algebra.adjoin AlgebraicNumbers {C.t})
      (C.matrix_linear_eq_zero_of_det_lem (value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
        (value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y A /
          value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ))) := by
  refine (h_step_hyp_56518 Ω C).2.2.2 _ fun v hvt => ?_
  obtain ⟨b, e, core_arithmetic_eq_lem_15176⟩ := (h_step_hyp_56518 Ω C).1 v hvt
  have he : e ≤ δ := ((h_step_hyp_56518 Ω C).2.1 v b e core_arithmetic_eq_lem_15176).trans (M.artin_galois_le_lem_2798 i C y hg).2
  have hy : v.1 y ≤ 1 := C.val_le_of_prime_spectrum_lem_26 hvt (M.schemes_curves_prop_lem_1572 i C y hg)
  set j : 𝓞 K →+* AlgebraicNumbers := i.comp (algebraMap (𝓞 K) K) with hj
  have h_le_hyp_10234 : M.Δ.map j ≠ 0 :=
    (Polynomial.map_ne_zero_iff (f := j) (by
      rw [hj, RingHom.coe_comp]
      exact i.injective.comp (FaithfulSMul.algebraMap_injective (𝓞 K) K))).2 M.ne_zero
  set m := (M.Δ.map j).rootMultiplicity b with hm
  have h_val_hyp_224 : v.1 (value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ)) = exp (-((e * m : ℕ) : ℤ)) := by
    rw [artin_galois_eq_lem_2348, ← hj]
    conv_lhs => rw [← pow_mul_divByMonic_rootMultiplicity_eq (M.Δ.map j) b]
    rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, v.1.map_mul, v.1.map_pow, core_arithmetic_eq_lem_15176.2,
      polynomial_rings_prop_of_mvpoly_poly_lem_286 C core_arithmetic_eq_lem_15176 (eval_divByMonic_pow_rootMultiplicity_ne_zero b h_le_hyp_10234), mul_one,
      ← exp_nsmul]
    congr 1
    rw [nsmul_eq_mul, hm]
    push_cast
    ring
  by_cases hb : (M.Δ.map j).eval b = 0
  · have hm' : m ≤ 2 * δ ^ 3 := by
      classical
      rw [hm, ← count_roots]
      refine (Multiset.count_le_card _ _).trans ((card_roots' _).trans (natDegree_map_le.trans ?_))
      simpa using (M.sized.2.2.1.2 0).1
    have hem : e * m ≤ 2 * δ ^ 4 :=
      calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul he hm'
        _ = 2 * δ ^ 4 := by ring
    rw [artin_galois_eq_lem_2348 i C.t y M.R, ← hj]
    have h_step_hyp_14068 : (M.R.map j).eval b = 0 := by
      obtain ⟨n, hn⟩ := M.zeros
      have h := Polynomial.map_dvd i hn
      rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map, ← hj] at h
      have h0 := eval_eq_zero_of_dvd_of_eval_eq_zero h hb
      rw [eval_pow] at h0
      exact (pow_eq_zero_iff'.1 h0).1
    refine (hPK Ω C v b e δ (2 * δ ^ 4) (M.R.map j) _ core_arithmetic_eq_lem_15176 he h_step_hyp_14068 ?_).1 ?_
    · have hs : (M.R.map j).Separable := by
        have := M.separable.map (f := i)
        rwa [Polynomial.map_map, ← hj] at this
      exact hs.eval₂_derivative_ne_zero (RingHom.id AlgebraicNumbers) h_step_hyp_14068
    · rw [map_div₀, h_val_hyp_224, div_eq_mul_inv, ← exp_neg, neg_neg]
      exact (mul_le_of_le_one_left' (artin_galois_le_of_mvpoly_poly_lem_82 v i hvt hy A)).trans
        (exp_le_exp.2 (by exact_mod_cast hem))
  · obtain ⟨A', -, hA'⟩ := hN K δ Λ L M i Ω C y A hg hA
    dsimp only at hA'
    have hm0 : m = 0 := rootMultiplicity_eq_zero hb
    rw [hA', map_div₀, map_pow, h_val_hyp_224, hm0]
    simpa using artin_galois_le_of_mvpoly_poly_lem_82 v i hvt hy A'

end ExplicitBounds.ArtinGaloisNs1930
