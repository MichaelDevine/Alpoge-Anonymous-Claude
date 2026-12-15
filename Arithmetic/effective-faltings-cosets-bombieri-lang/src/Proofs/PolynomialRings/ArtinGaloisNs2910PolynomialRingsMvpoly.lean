module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2910
open Arithmetic2.V.EffectiveForm MvPolynomial

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 {σ τ : Type} {a : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : Bounded2 a P) : Bounded2 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem matrix_linear_prop_of_inj_lem {σ τ K : Type} [CommRing K] {s : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {t : τ → K} (h : Exceptional s (t ∘ f)) : Exceptional s t := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_eq_hyp_7448⟩ := h
  refine ⟨rename f H, ?_, polynomial_rings_prop_of_mvpoly_poly_lem_1020 hf h_step_hyp_60686, by rwa [aeval_rename]⟩
  exact fun h0 => h_ne_zero_hyp_280 (rename_injective f hf (by rw [h0, map_zero]))

private theorem coeff_le_of_mvpoly_poly_lem_60 {σ : Type} {s : ℕ} {H : MvPolynomial σ ℤ} (hH : Bounded2 s H)
    (d : σ →₀ ℕ) : (H.coeff d).natAbs ≤ 2 ^ s := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · rw [notMem_support_iff.1 hd]
    simp

private theorem poly_eq_of_mvpoly_lem_64 {σ K : Type} [Unique σ] [CommRing K] (x : K) (H : MvPolynomial σ ℤ) :
    aeval (fun _ : σ => x) H = Polynomial.aeval x (uniqueAlgEquiv ℤ σ H) := by
  have : (aeval fun _ : σ => x) = (Polynomial.aeval x).comp (uniqueAlgEquiv ℤ σ).toAlgHom := by
    ext i
    simp [uniqueAlgEquiv_apply]
  exact congrArg (fun φ : MvPolynomial σ ℤ →ₐ[ℤ] K => φ H) this

theorem polynomial_rings_le_lem_434 {σ K : Type} [Unique σ] [Field K] [CharZero K] {s : ℕ} {q : ℚ}
    (hq : Exceptional s fun _ : σ => (q : K)) :
    ∃ m : ℤ, ((2 ^ s).factorial : ℚ) * q = m ∧ m.natAbs ≤ (2 ^ s).factorial * 2 ^ (s + 1) := by
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_le_hyp_4384⟩ := hq
  set p : Polynomial ℤ := uniqueAlgEquiv ℤ σ H with hp
  have hp0 : p ≠ 0 := fun h => h_ne_zero_hyp_280 ((uniqueAlgEquiv ℤ σ).injective (by rw [← hp, h, map_zero]))
  have hcoeff : ∀ i, (p.coeff i).natAbs ≤ 2 ^ s := fun i => by
    rw [hp, coeff_uniqueAlgEquiv]
    exact coeff_le_of_mvpoly_poly_lem_60 h_step_hyp_60686 _
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : Polynomial.aeval q p = 0 := by
    have h1 : algebraMap ℚ K (Polynomial.aeval q p) = 0 := by
      rw [← Polynomial.aeval_algebraMap_apply, eq_ratCast, ← poly_eq_of_mvpoly_lem_64]
      exact h_le_hyp_4384
    exact (map_eq_zero_iff _ (algebraMap ℚ K).injective).1 h1
  set d : ℤ := (IsFractionRing.den ℤ q : ℤ) with hd
  have core_arithmetic_exists_lem_828 : d ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have h_ne_zero_hyp_500 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp0
  have h_dvd_hyp_88 : d ∣ p.leadingCoeff := den_dvd_of_is_root witt_subspace_prop_of_mvpoly_poly_lem_138
  have h_le_hyp_7622 : d.natAbs ≤ 2 ^ s :=
    (Nat.le_of_dvd (Int.natAbs_pos.2 h_ne_zero_hyp_500) (Int.natAbs_dvd_natAbs.2 h_dvd_hyp_88)).trans (hcoeff _)
  have artin_galois_eq_lem_6832 : d ∣ ((2 ^ s).factorial : ℤ) :=
    Int.dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 core_arithmetic_exists_lem_828) h_le_hyp_7622)
  obtain ⟨c, hc⟩ := artin_galois_eq_lem_6832
  have hnd : ((IsFractionRing.num ℤ q : ℤ) : ℚ) / (d : ℚ) = q := IsFractionRing.mk'_num_den' ℤ q
  have hm : ((2 ^ s).factorial : ℚ) * q = ((c * IsFractionRing.num ℤ q : ℤ) : ℚ) := by
    have h_le_hyp_5720 : (d : ℚ) ≠ 0 := by exact_mod_cast core_arithmetic_exists_lem_828
    have hc' : ((2 ^ s).factorial : ℚ) = (d : ℚ) * c := by exact_mod_cast hc
    have h_diff_hyp_96 : (d : ℚ) * q = (IsFractionRing.num ℤ q : ℤ) := by
      conv_lhs => rw [← hnd]
      field_simp
    rw [hc', mul_comm (d : ℚ), mul_assoc, h_diff_hyp_96]
    push_cast
    ring
  refine ⟨_, hm, ?_⟩
  set pr : Polynomial ℝ := p.map (Int.castRingHom ℝ) with hpr
  have h_ne_zero_hyp_398 : pr ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℝ).injective_int).2 hp0
  have h_step_hyp_32484 : pr.IsRoot (q : ℝ) := by
    have h1 : Polynomial.aeval (algebraMap ℚ ℝ q) p = 0 := by
      rw [Polynomial.aeval_algebraMap_apply, witt_subspace_prop_of_mvpoly_poly_lem_138, map_zero]
    rw [eq_ratCast, Polynomial.aeval_def] at h1
    rw [Polynomial.IsRoot, hpr, Polynomial.eval_map]
    convert h1
  have hlt := Polynomial.IsRoot.norm_lt_cauchyBound h_ne_zero_hyp_398 h_step_hyp_32484
  have hcb : (Polynomial.cauchyBound pr : ℝ) ≤ 2 ^ s + 1 := by
    have hsup : (Finset.range pr.natDegree).sup (fun i => ‖pr.coeff i‖₊) ≤ 2 ^ s := by
      refine Finset.sup_le fun i _ => ?_
      rw [← NNReal.coe_le_coe, coe_nnnorm, hpr, Polynomial.coeff_map, eq_intCast, Real.norm_eq_abs,
        NNReal.coe_pow, NNReal.coe_ofNat, ← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hcoeff i
    have hlc : 1 ≤ ‖pr.leadingCoeff‖₊ := by
      rw [← NNReal.coe_le_coe, coe_nnnorm, hpr,
        Polynomial.leadingCoeff_map_of_injective (Int.castRingHom ℝ).injective_int, eq_intCast,
        Real.norm_eq_abs, NNReal.coe_one, ← Int.cast_abs]
      exact_mod_cast Int.one_le_abs h_ne_zero_hyp_500
    have : Polynomial.cauchyBound pr ≤ 2 ^ s + 1 := by
      unfold Polynomial.cauchyBound
      gcongr
      exact (div_le_self (zero_le) hlc).trans hsup
    exact_mod_cast this
  have hqr : |(q : ℝ)| < 2 ^ s + 1 := by
    have h := NNReal.coe_lt_coe.2 hlt
    rw [coe_nnnorm, Real.norm_eq_abs] at h
    exact h.trans_le hcb
  have key : ((c * IsFractionRing.num ℤ q).natAbs : ℝ) < (2 ^ s).factorial * (2 ^ s + 1) := by
    have h2 : (((c * IsFractionRing.num ℤ q : ℤ) : ℚ) : ℝ) = (2 ^ s).factorial * (q : ℝ) := by
      rw [← hm]; push_cast; ring
    rw [Nat.cast_natAbs, Int.cast_abs, ← Rat.cast_intCast, h2, abs_mul, Nat.abs_cast]
    exact mul_lt_mul_of_pos_left hqr (by positivity)
  have h3 : ((2 ^ s).factorial : ℝ) * (2 ^ s + 1) ≤ (2 ^ s).factorial * 2 ^ (s + 1) := by
    have : (2 : ℝ) ^ s + 1 ≤ 2 ^ (s + 1) := by
      rw [pow_succ]; linarith [one_le_pow₀ (M₀ := ℝ) (a := 2) (by norm_num) (n := s)]
    exact mul_le_mul_of_nonneg_left this (by positivity)
  exact_mod_cast (key.trans_le h3).le

end Corollaries.LogCotangent.ArtinGaloisNs2910
