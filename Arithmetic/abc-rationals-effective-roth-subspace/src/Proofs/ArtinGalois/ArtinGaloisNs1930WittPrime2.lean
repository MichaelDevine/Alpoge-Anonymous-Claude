import Proofs.ArtinGalois.ArtinGaloisNs1930ConstantsArtinGaloisEq

noncomputable section
namespace ExplicitBounds.ArtinGaloisNs1930
open Arithmetic2 Arithmetic2.PlaneModel
open NumberField Polynomial IntermediateField Module WithZero Arithmetic2.D

variable {K : Type} [Field K] [NumberField K] {δ : ℕ} {Λ : ℝ} (M : ArtinGaloisNs80 K δ Λ) (i : K →+* AlgebraicNumbers)
  {Ω : Type} [Field Ω] [Algebra AlgebraicNumbers Ω] (C : CoreArithmeticNs2430 Ω) (y : Ω)

def ArtinGaloisNs80.wittPrimeDef_2 (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) : Ω :=
  C.matrix_linear_eq_zero_of_det_lem (value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.R)) δ (2 * δ ^ 4)
    ((∑ p, c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) /
      value_2 ((algebraMap AlgebraicNumbers Ω).comp i) C.t y (.C M.Δ))

private theorem artin_galois_eq_zero_lem_396 (v : Place Ω) (a : AlgebraicNumbers) (x : Ω) : v.1 (a • x) ≤ v.1 x := by
  rw [Algebra.smul_def, map_mul]
  by_cases ha : a = 0
  · simp [ha]
  · rw [v.2.2 a ha, one_mul]

private theorem val_le_of_mvpoly_poly_lem_2 (v : Place Ω) {x : Ω} (hx : v.1 x ≤ 1) (P : AlgebraicNumbers[X]) :
    v.1 (aeval x P) ≤ 1 := by
  rw [aeval_eq_sum_range]
  refine Valuation.map_sum_le _ fun k _ => (artin_galois_eq_zero_lem_396 v _ _).trans ?_
  rw [map_pow]
  exact pow_le_one' hx k

private theorem artin_galois_le_lem_3526 {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ} (core_arithmetic_eq_lem_15176 : C.Over v b e) :
    v.1 C.t ≤ 1 := by
  have h : C.t = (C.t - algebraMap AlgebraicNumbers Ω b) + algebraMap AlgebraicNumbers Ω b := by ring
  rw [h]
  refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
  · rw [core_arithmetic_eq_lem_15176.2, exp_le_one_iff]
    omega
  · have := artin_galois_eq_zero_lem_396 v b (1 : Ω)
    rwa [← Algebra.algebraMap_eq_smul_one, map_one] at this

private theorem nat_deg_exists_lem_40 {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ} (core_arithmetic_eq_lem_15176 : C.Over v b e)
    {P : AlgebraicNumbers[X]} (hP : P ≠ 0) :
    ∃ m ≤ P.natDegree, v.1 (aeval C.t P) = exp (-(e * m : ℕ) : ℤ) := by
  obtain ⟨Q, hPQ, hQ⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP b
  set m := P.rootMultiplicity b with hm
  have hQb : Q.eval b ≠ 0 := fun h => hQ (dvd_iff_isRoot.mpr h)
  obtain ⟨S, hS⟩ := X_sub_C_dvd_sub_C_eval (p := Q) (a := b)
  have hS' : aeval C.t Q = algebraMap AlgebraicNumbers Ω (Q.eval b) +
      (C.t - algebraMap AlgebraicNumbers Ω b) * aeval C.t S := by
    have := congrArg (aeval C.t) hS
    simp only [map_sub, map_mul, aeval_C, aeval_X] at this
    linear_combination this
  have hlt : v.1 ((C.t - algebraMap AlgebraicNumbers Ω b) * aeval C.t S) < v.1 (algebraMap AlgebraicNumbers Ω (Q.eval b)) := by
    rw [v.2.2 _ hQb, map_mul, core_arithmetic_eq_lem_15176.2]
    calc exp (-e : ℤ) * v.1 (aeval C.t S) ≤ exp (-e : ℤ) * 1 :=
          mul_le_mul_right (val_le_of_mvpoly_poly_lem_2 v (artin_galois_le_lem_3526 C core_arithmetic_eq_lem_15176) S) _
      _ < 1 := by
          rw [mul_one, exp_lt_one_iff]
          have := core_arithmetic_eq_lem_15176.1
          omega
  have h_step_hyp_45786 : v.1 (aeval C.t Q) = 1 := by
    rw [hS', Valuation.map_add_eq_of_lt_left _ hlt, v.2.2 _ hQb]
  refine ⟨m, ?_, ?_⟩
  · have hd := natDegree_le_of_dvd ⟨Q, hPQ⟩ hP
    simpa using hd
  · rw [hPQ, map_mul, map_pow, map_sub, aeval_X, aeval_C, map_mul, map_pow, core_arithmetic_eq_lem_15176.2, h_step_hyp_45786, mul_one,
        ← exp_nsmul]
    congr 1
    push_cast
    ring

omit [NumberField K] in
private theorem poly_eq_lem_4 (P : (𝓞 K)[X]) (t z : Ω) :
    value_2 ((algebraMap AlgebraicNumbers Ω).comp i) t z (Polynomial.C P) =
        aeval t (P.map (i.comp (algebraMap (𝓞 K) K))) := by
  simp [value_2, aeval_def, eval₂_map, RingHom.comp_assoc]

private theorem artin_galois_eq_zero_of_poly_lem {b : AlgebraicNumbers} (hb : value_2 i b 0 (Polynomial.C M.Δ) = 0) :
    (M.R.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
  obtain ⟨n, hn⟩ := M.zeros
  have h := Polynomial.map_dvd i hn
  rw [Polynomial.map_pow, Polynomial.map_map, Polynomial.map_map] at h
  have hΔ : (M.Δ.map (i.comp (algebraMap (𝓞 K) K))).eval b = 0 := by
    simpa [value_2, eval_map] using hb
  obtain ⟨q, hq⟩ := h
  have := congrArg (eval b) hq
  rw [eval_pow, eval_mul, hΔ, zero_mul] at this
  rcases Nat.eq_zero_or_pos n with rfl | core_arithmetic_le_lem_1142
  · simp at this
  · exact (pow_eq_zero_iff core_arithmetic_le_lem_1142.ne').mp this

private theorem deriv_ne_zero_of_poly_lem {b : AlgebraicNumbers} (hb : value_2 i b 0 (Polynomial.C M.Δ) = 0) :
    (derivative (M.R.map (i.comp (algebraMap (𝓞 K) K)))).eval b ≠ 0 := by
  have hs := M.separable.map (f := i)
  rw [Polynomial.map_map] at hs
  exact hs.eval₂_derivative_ne_zero (RingHom.id _) (artin_galois_eq_zero_of_poly_lem M i hb)

private theorem matrix_linear_prop_lem_376 (c c' : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) :
    M.wittPrimeDef_2 i C y (c + c') = M.wittPrimeDef_2 i C y c + M.wittPrimeDef_2 i C y c' := by
  simp only [ArtinGaloisNs80.wittPrimeDef_2, Pi.add_apply, add_smul, Finset.sum_add_distrib, add_div]
  exact C.artin_galois_eq_lem_1496 _ _ _ _ _

private theorem artin_galois_eq_lem_5190 (a : AlgebraicNumbers) (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) :
    M.wittPrimeDef_2 i C y (a • c) = a • M.wittPrimeDef_2 i C y c := by
  simp only [ArtinGaloisNs80.wittPrimeDef_2, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, smul_div_assoc]
  exact C.artin_galois_le_lem_750 _ _ _ _ _

private theorem artin_galois_le_lem_2070 (h_step_hyp_56518 : NcardAbsStruct32) (hPK : DerivStruct6) (hU : ArtinGaloisNs3092)
    (hg : M.ArtinGaloisNs1996 i C y) {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ} (core_arithmetic_eq_lem_15176 : C.Over v b e) (he : 2 ≤ e)
    (c : Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) : v.1 (M.wittPrimeDef_2 i C y c) ≤ 1 := by
  obtain ⟨hb, -⟩ := hU K δ Λ M i Ω C y v b e hg core_arithmetic_eq_lem_15176 he
  have ht := artin_galois_le_lem_3526 C core_arithmetic_eq_lem_15176
  have hy := C.val_le_of_prime_spectrum_lem_26 ht (M.schemes_curves_prop_lem_1572 i C y hg)
  have h_le_hyp_8584 : e ≤ δ := ((h_step_hyp_56518 Ω C).2.1 v b e core_arithmetic_eq_lem_15176).trans (M.artin_galois_le_lem_2798 i C y hg).2
  unfold ArtinGaloisNs80.wittPrimeDef_2
  rw [poly_eq_lem_4 i M.R, poly_eq_lem_4 i M.Δ]
  refine (hPK Ω C v b e δ (2 * δ ^ 4) _ _ core_arithmetic_eq_lem_15176 h_le_hyp_8584 (artin_galois_eq_zero_of_poly_lem M i hb)
      (deriv_ne_zero_of_poly_lem M i hb)).1 ?_
  have hinj : Function.Injective (i.comp (algebraMap (𝓞 K) K)) :=
    i.injective.comp (FaithfulSMul.algebraMap_injective _ _)
  have h_le_hyp_10234 : M.Δ.map (i.comp (algebraMap (𝓞 K) K)) ≠ 0 :=
    (Polynomial.map_ne_zero_iff hinj).mpr M.ne_zero
  obtain ⟨m, hm, zmodDef_48⟩ := nat_deg_exists_lem_40 C core_arithmetic_eq_lem_15176 h_le_hyp_10234
  have IsPolyCoeffNatDegLePred6 : M.Δ.natDegree ≤ 2 * δ ^ 3 := by
    have := (M.sized.2.2.1.2 0).1
    rwa [coeff_C_zero] at this
  have hem : e * m ≤ 2 * δ ^ 4 := by
    calc e * m ≤ δ * (2 * δ ^ 3) := Nat.mul_le_mul h_le_hyp_8584 (hm.trans (natDegree_map_le.trans IsPolyCoeffNatDegLePred6))
      _ = 2 * δ ^ 4 := by ring
  have hS : v.1 (∑ p : Fin (2 * δ ^ 3 + 1) × Fin δ,
      c p • (C.t ^ (p.1 : ℕ) * y ^ (p.2 : ℕ))) ≤ 1 := by
    refine Valuation.map_sum_le _ fun p _ => (artin_galois_eq_zero_lem_396 v _ _).trans ?_
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' ht _) (pow_le_one' hy _)
  rw [map_div₀, zmodDef_48, div_eq_mul_inv, ← exp_neg, neg_neg]
  calc _ ≤ 1 * exp ((e * m : ℕ) : ℤ) := mul_le_mul_left hS _
    _ ≤ exp ((2 * δ ^ 4 : ℕ) : ℤ) := by
      rw [one_mul, exp_le_exp]
      exact_mod_cast hem

theorem ArtinGaloisNs80.submodule_ne_lem_2 (h_step_hyp_56518 : NcardAbsStruct32) (h_le_hyp_1704 : ArtinGaloisStruct418) (hPK : DerivStruct6)
    (hU : ArtinGaloisNs3092) (hg : M.ArtinGaloisNs1996 i C y) {v : Place Ω} {b : AlgebraicNumbers} {e : ℕ} (core_arithmetic_eq_lem_15176 : C.Over v b e)
    (he : 2 ≤ e) :
    ∃ W : Submodule AlgebraicNumbers (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers), W ≠ ⊤ ∧
      ∀ c ∉ W, v.1 (C.d (M.wittPrimeDef_2 i C y c)) = exp (e - 1 : ℤ) := by
  obtain ⟨hb, c₀, hc₀⟩ := hU K δ Λ M i Ω C y v b e hg core_arithmetic_eq_lem_15176 he
  have h_le_hyp_8584 : e ≤ δ := ((h_step_hyp_56518 Ω C).2.1 v b e core_arithmetic_eq_lem_15176).trans (M.artin_galois_le_lem_2798 i C y hg).2
  let W : Submodule AlgebraicNumbers (Fin (2 * δ ^ 3 + 1) × Fin δ → AlgebraicNumbers) :=
    { carrier := {c | v.1 (C.d (M.wittPrimeDef_2 i C y c)) < exp (e - 1 : ℤ)}
      add_mem' := fun {c c'} hc hc' => by
        show v.1 (C.d (M.wittPrimeDef_2 i C y (c + c'))) < _
        rw [matrix_linear_prop_lem_376, map_add]
        exact Valuation.map_add_lt _ hc hc'
      zero_mem' := by
        have h0 := artin_galois_eq_lem_5190 M i C y 0 0
        simp only [zero_smul] at h0
        show v.1 (C.d (M.wittPrimeDef_2 i C y 0)) < _
        rw [h0, map_zero, map_zero]
        exact exp_pos
      smul_mem' := fun a c hc => by
        show v.1 (C.d (M.wittPrimeDef_2 i C y (a • c))) < _
        rw [artin_galois_eq_lem_5190, Derivation.map_smul]
        exact (artin_galois_eq_zero_lem_396 v a _).trans_lt hc }
  have hk₀ : v.1 (M.wittPrimeDef_2 i C y c₀) = exp (-1 : ℤ) := by
    unfold ArtinGaloisNs80.wittPrimeDef_2
    rw [poly_eq_lem_4 i M.R]
    refine ((hPK Ω C v b e δ (2 * δ ^ 4) _ _ core_arithmetic_eq_lem_15176 h_le_hyp_8584 (artin_galois_eq_zero_of_poly_lem M i hb)
      (deriv_ne_zero_of_poly_lem M i hb)).2 ?_).trans hc₀
    rw [hc₀, exp_le_one_iff]
    norm_num
  have h_step_hyp_37188 : c₀ ∉ W := by
    intro h
    have h' : v.1 (C.d (M.wittPrimeDef_2 i C y c₀)) < exp (e - 1 : ℤ) := h
    rw [C.artin_galois_eq_lem_1012 h_le_hyp_1704 core_arithmetic_eq_lem_15176 hk₀] at h'
    exact lt_irrefl _ h'
  refine ⟨W, fun h => h_step_hyp_37188 (h ▸ Submodule.mem_top), fun c hc => ?_⟩
  exact le_antisymm (C.artin_galois_le_lem_448 h_le_hyp_1704 core_arithmetic_eq_lem_15176
      (artin_galois_le_lem_2070 M i C y h_step_hyp_56518 hPK hU hg core_arithmetic_eq_lem_15176 he c))
    (not_lt.mp fun h => hc h)

end ExplicitBounds.ArtinGaloisNs1930
