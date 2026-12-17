module
public import Proofs.MvPolynomial.MvpolyPolyMatrix48

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs6323
open aux_sym_5167.V.aux_sym_7037 MvPolynomial

private theorem aux_sym_10023 {σ τ : Type} {a : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {P : MvPolynomial σ ℤ} (hP : aux_sym_388 a P) : aux_sym_388 a (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun x _ y _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem aux_lem_624 {σ τ K : Type} [CommRing K] {s : ℕ} {f : σ → τ} (hf : Function.Injective f)
    {t : τ → K} (h : aux_sym_6190 s (t ∘ f)) : aux_sym_6190 s t := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_42719⟩ := h
  refine ⟨rename f H, ?_, aux_sym_10023 hf h_step_53716, by rwa [aeval_rename]⟩
  exact fun h0 => h_step_8519 (rename_injective f hf (by rw [h0, map_zero]))

private theorem coeff_le_of_mvpoly_lem_32 {σ : Type} {s : ℕ} {H : MvPolynomial σ ℤ} (hH : aux_sym_388 s H)
    (d : σ →₀ ℕ) : (H.coeff d).natAbs ≤ 2 ^ s := by
  by_cases hd : d ∈ H.support
  · exact (Finset.single_le_sum (f := fun a => (H.coeff a).natAbs) (fun _ _ => Nat.zero_le _) hd).trans hH.2
  · rw [notMem_support_iff.1 hd]
    simp

private theorem poly_aeval_eq_of_mvpoly_lem_10 {σ K : Type} [Unique σ] [CommRing K] (x : K) (H : MvPolynomial σ ℤ) :
    aeval (fun _ : σ => x) H = Polynomial.aeval x (uniqueAlgEquiv ℤ σ H) := by
  have : (aeval fun _ : σ => x) = (Polynomial.aeval x).comp (uniqueAlgEquiv ℤ σ).toAlgHom := by
    ext i
    simp [uniqueAlgEquiv_apply]
  exact congrArg (fun φ : MvPolynomial σ ℤ →ₐ[ℤ] K => φ H) this

theorem aux_le_lem_2407 {σ K : Type} [Unique σ] [Field K] [CharZero K] {s : ℕ} {q : ℚ}
    (hq : aux_sym_6190 s fun _ : σ => (q : K)) :
    ∃ m : ℤ, ((2 ^ s).factorial : ℚ) * q = m ∧ m.natAbs ≤ (2 ^ s).factorial * 2 ^ (s + 1) := by
  obtain ⟨H, h_step_8519, h_step_53716, h_step_16007⟩ := hq
  set p : Polynomial ℤ := uniqueAlgEquiv ℤ σ H with hp
  have hp0 : p ≠ 0 := fun h => h_step_8519 ((uniqueAlgEquiv ℤ σ).injective (by rw [← hp, h, map_zero]))
  have hcoeff : ∀ i, (p.coeff i).natAbs ≤ 2 ^ s := fun i => by
    rw [hp, coeff_uniqueAlgEquiv]
    exact coeff_le_of_mvpoly_lem_32 h_step_53716 _
  have aux_sym_5102 : Polynomial.aeval q p = 0 := by
    have h1 : algebraMap ℚ K (Polynomial.aeval q p) = 0 := by
      rw [← Polynomial.aeval_algebraMap_apply, eq_ratCast, ← poly_aeval_eq_of_mvpoly_lem_10]
      exact h_step_16007
    exact (map_eq_zero_iff _ (algebraMap ℚ K).injective).1 h1
  set d : ℤ := (IsFractionRing.den ℤ q : ℤ) with hd
  have aux_sym_6653 : d ≠ 0 := nonZeroDivisors.coe_ne_zero _
  have h_step_14708 : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp0
  have h_step_18693 : d ∣ p.leadingCoeff := den_dvd_of_is_root aux_sym_5102
  have h_step_27260 : d.natAbs ≤ 2 ^ s :=
    (Nat.le_of_dvd (Int.natAbs_pos.2 h_step_14708) (Int.natAbs_dvd_natAbs.2 h_step_18693)).trans (hcoeff _)
  have aux_sym_7270 : d ∣ ((2 ^ s).factorial : ℤ) :=
    Int.dvd_natCast.2 (Nat.dvd_factorial (Int.natAbs_pos.2 aux_sym_6653) h_step_27260)
  obtain ⟨c, hc⟩ := aux_sym_7270
  have hnd : ((IsFractionRing.num ℤ q : ℤ) : ℚ) / (d : ℚ) = q := IsFractionRing.mk'_num_den' ℤ q
  have hm : ((2 ^ s).factorial : ℚ) * q = ((c * IsFractionRing.num ℤ q : ℤ) : ℚ) := by
    have h_step_20583 : (d : ℚ) ≠ 0 := by exact_mod_cast aux_sym_6653
    have hc' : ((2 ^ s).factorial : ℚ) = (d : ℚ) * c := by exact_mod_cast hc
    have h_step_49406 : (d : ℚ) * q = (IsFractionRing.num ℤ q : ℤ) := by
      conv_lhs => rw [← hnd]
      field_simp
    rw [hc', mul_comm (d : ℚ), mul_assoc, h_step_49406]
    push_cast
    ring
  refine ⟨_, hm, ?_⟩
  set pr : Polynomial ℝ := p.map (Int.castRingHom ℝ) with hpr
  have h_step_11788 : pr ≠ 0 := (Polynomial.map_ne_zero_iff (Int.castRingHom ℝ).injective_int).2 hp0
  have h_step_28632 : pr.IsRoot (q : ℝ) := by
    have h1 : Polynomial.aeval (algebraMap ℚ ℝ q) p = 0 := by
      rw [Polynomial.aeval_algebraMap_apply, aux_sym_5102, map_zero]
    rw [eq_ratCast, Polynomial.aeval_def] at h1
    rw [Polynomial.IsRoot, hpr, Polynomial.eval_map]
    convert h1
  have hlt := Polynomial.IsRoot.norm_lt_cauchyBound h_step_11788 h_step_28632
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
      exact_mod_cast Int.one_le_abs h_step_14708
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

end AuxNs3019.AuxNs3294.AuxNs6323
