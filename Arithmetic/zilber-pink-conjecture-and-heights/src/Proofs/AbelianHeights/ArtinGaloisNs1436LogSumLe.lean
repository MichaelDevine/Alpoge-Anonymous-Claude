import Mathlib
import Proofs.AbelianHeights.AbelianHeightsNs446AffineHeight
import Proofs.AbelianHeights.AbelianHeightsNs446RingPolynomialRingsLe
import Proofs.AbelianHeights.CorePrimeSpectrumPrime
import Proofs.AbelianHeights.VAbs186
import Proofs.WittSubspace.GMvpolyPolySupp
import Proofs.ArtinGalois.FFramesFrame
import Proofs.AbelianHeights.GLogHeightFinrank
import Proofs.AbelianHeights.FAbelianHeightsEq
import Proofs.ArtinGalois.ArtinGaloisFramesNs2FramesArtinGaloisNe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AbelianHeightsNs446.F.ArtinGaloisNs1436

open AbelianHeightsNs446 AbelianHeightsNs446.F AbelianHeightsNs446.G NumberField IsDedekindDomain

theorem log_sum_le_of_prime_lem_56 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (M : ℕ) (hM : ∀ p ∈ P, p ≤ M) :
    ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) := by
  have hsub : P ⊆ (Finset.range (M + 1)).filter Nat.Prime := by
    intro p hp
    exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hM p hp)), hP p hp⟩
  have h1 : ∑ p ∈ P, Real.log p ≤ ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p hp _ => Real.log_nonneg (by
      exact_mod_cast (Finset.mem_filter.1 hp).2.one_le))
  have h2 : ∑ p ∈ (Finset.range (M + 1)).filter Nat.Prime, Real.log p = Real.log (primorial M : ℝ) := by
    unfold primorial
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Finset.mem_filter.1 hp).2.ne_zero
  have h3 : (primorial M : ℝ) ≤ (4 : ℝ) ^ M := by exact_mod_cast primorial_le_four_pow M
  have h4 : (0 : ℝ) < (primorial M : ℝ) := by exact_mod_cast primorial_pos M
  have h5 : Real.log (primorial M : ℝ) ≤ M * Real.log 4 := by
    rw [← Real.log_pow]; exact Real.log_le_log h4 h3
  have core_arithmetic_eq_lem_23628 : Real.log 4 ≤ 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    have := Real.log_two_lt_d9
    push_cast
    linarith
  have h7 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  nlinarith

theorem sum_eq_lem_334 (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (n : ℕ) (hn : 0 < n) (hd : ∀ p ∈ P, p ∣ n) :
    ∑ p ∈ P, Real.log p ≤ Real.log n := by
  have h1 : ∏ p ∈ P, p ∣ n := Finset.prod_primes_dvd n (fun p hp => (hP p hp).prime) hd
  have h2 : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd hn h1
  have h3 : ∑ p ∈ P, Real.log p = Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hP p hp).ne_zero
  rw [h3]
  apply Real.log_le_log
  · exact_mod_cast Finset.prod_pos (fun p hp => (hP p hp).pos)
  · exact_mod_cast h2

theorem abelian_heights_eq_lem_338 : IsAbelianHeightsEqPred74 := by
  intro h_norm_lt_hyp_26 val_fld_2760 h_step_hyp_39566 h_step_hyp_31214 h_log_hyp_526 K _ _ W _ N T h_step_hyp_62178 fr absSumDef_12 h_le_hyp_4358
  classical
  have h_le_hyp_1950 := h_step_hyp_62178.1
  have hM1 : 1 ≤ Core.abelianHeightsDef_240 absSumDef_12 := Nat.one_le_pow _ _ (by omega)
  by_cases val_fld_3076 : 5 ≤ N
  swap
  · right; left
    have h4 : (N : ℝ) ≤ 4 := by exact_mod_cast (by omega : N ≤ 4)
    have hM : (1 : ℝ) ≤ (Core.abelianHeightsDef_240 absSumDef_12 : ℝ) := by exact_mod_cast hM1
    have : (1 : ℝ) ≤ (Core.abelianHeightsDef_240 absSumDef_12 : ℝ) ^ 9 := one_le_pow₀ hM
    linarith
  rcases h_norm_lt_hyp_26 K W N T h_step_hyp_62178 val_fld_3076 fr absSumDef_12 h_le_hyp_4358 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  right; right
  obtain ⟨submodule_le_lem_172, h_step_hyp_49662, hsub, -⟩ := h_step_hyp_39566 K W N T h_step_hyp_62178 fr
  have hK0 : fr.artinGaloisDef_810 ≠ 0 := fun h => ArtinGaloisFramesNs2.artin_galois_ne_zero_lem_422 fr (congrArg Subtype.val h)
  have hK1 : fr.artinGaloisDef_810 ≠ 1 := fun h => ArtinGaloisFramesNs2.artin_galois_ne_lem_22 fr (congrArg Subtype.val h)
  obtain ⟨h_step_hyp_14068, S, hS, hRS⟩ := h_step_hyp_31214 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 hK0 hK1
  let ι : CoreArithmeticNs2718 W →+* SchemesCurvesNs922 fr T :=
    (algebraMap (CoreArithmeticNs2718 W) (AlgebraicClosure K)).codRestrict (SchemesCurvesNs922 fr T) (fun a => hsub a a.2)
  have hD := (val_fld_2760 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 (SchemesCurvesNs922 fr T) ι).2
  have core_arithmetic_le_lem_1142 : 1 ≤ Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) := Module.finrank_pos
  have h_finrank_hyp_36 : Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) ≤ Module.finrank ℚ (CoreArithmeticNs2718 W) :=
    LinearMap.finrank_le_finrank_of_injective (f := (artinGaloisDef_174 fr.artinGaloisDef_810).val.toLinearMap) Subtype.val_injective
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < (Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) := by exact_mod_cast Module.finrank_pos
  have h_log_sum_mem_hyp_26 : ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) =
      (Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) * finrankLogDef_8 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 := by
    rw [hRS]; field_simp
  generalize Core.abelianHeightsDef_240 absSumDef_12 = M at *
  set P := (discr (artinGaloisDef_174 fr.artinGaloisDef_810)).natAbs.primeFactors with h_step_hyp_50862
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  let schemes_curves_prop_lem_1272 : ℕ → Prop := fun p => ∃ v : HeightOneSpectrum (𝓞 (CoreArithmeticNs2718 W)), (p : 𝓞 (CoreArithmeticNs2718 W)) ∈ v.asIdeal ∧
    ¬ (v.valuation (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 = 1 ∧ v.valuation (CoreArithmeticNs2718 W) (1 - fr.artinGaloisDef_810) = 1)
  have e1 := Finset.sum_filter_add_sum_filter_not P (fun p => p ≤ M) (fun p => Real.log p)
  have e2 := Finset.sum_filter_add_sum_filter_not (P.filter (fun p => ¬ p ≤ M)) (fun p => p ∣ 6 * N)
    (fun p => Real.log p)
  have matrix_linear_eq_lem_9940 := Finset.sum_filter_add_sum_filter_not
    ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)) schemes_curves_prop_lem_1272 (fun p => Real.log p)
  have mvpoly_poly_eq_lem_1986 : ∑ p ∈ P.filter (fun p => p ≤ M), Real.log p ≤ 2 * (M : ℝ) :=
    log_sum_le_of_prime_lem_56 _ (fun p hp => hPp p (Finset.mem_filter.1 hp).1) M (fun p hp => (Finset.mem_filter.1 hp).2)
  have polynomial_rings_eq_lem_4406 : ∑ p ∈ (P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N), Real.log p ≤
      Real.log (6 * N) := by
    have := sum_eq_lem_334 ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => p ∣ 6 * N))
      (fun p hp => hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1) (6 * N) (by omega)
      (fun p hp => (Finset.mem_filter.1 hp).2)
    simpa using this
  have polynomial_rings_eq_lem_3516 : ∑ p ∈ ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter schemes_curves_prop_lem_1272, Real.log p ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
    set MatrixLinearNs1582 := ((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter schemes_curves_prop_lem_1272 with val_fld_1626
    have h_prime_mem_hyp : ∀ p ∈ MatrixLinearNs1582, p.Prime := fun p hp =>
      hPp p (Finset.mem_filter.1 (Finset.mem_filter.1 (Finset.mem_filter.1 hp).1).1).1
    have hch : ∀ p ∈ MatrixLinearNs1582, ∃ v ∈ S, (p : 𝓞 (CoreArithmeticNs2718 W)) ∈ v.asIdeal := by
      intro p hp
      obtain ⟨v, core_arithmetic_eq_lem_15176, hb⟩ := (Finset.mem_filter.1 hp).2
      refine ⟨v, (hS v).2 ?_, core_arithmetic_eq_lem_15176⟩
      by_contra hcon
      push Not at hcon
      exact hb hcon
    choose v0 h_step_hyp_30078 h_step_hyp_50968 using hch
    have hinj : ∀ x ∈ MatrixLinearNs1582.attach, ∀ y ∈ MatrixLinearNs1582.attach, v0 x.1 x.2 = v0 y.1 y.2 → x = y := by
      intro x _ y _ hxy
      have hy := h_step_hyp_50968 y.1 y.2
      rw [← hxy] at hy
      have h5 := ((h_log_hyp_526 (CoreArithmeticNs2718 W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (h_prime_mem_hyp x.1 x.2) (h_step_hyp_50968 x.1 x.2)).2 (y.1 : ℤ)
      have core_arithmetic_eq_lem_23628 : ((x.1 : ℕ) : ℤ) ∣ ((y.1 : ℕ) : ℤ) := h5.1 (by simpa using hy)
      have h7 : x.1 ∣ y.1 := by exact_mod_cast core_arithmetic_eq_lem_23628
      exact Subtype.ext ((Nat.prime_dvd_prime_iff_eq (h_prime_mem_hyp x.1 x.2) (h_prime_mem_hyp y.1 y.2)).1 h7)
    calc ∑ p ∈ MatrixLinearNs1582, Real.log p = ∑ x ∈ MatrixLinearNs1582.attach, Real.log (x.1 : ℝ) :=
          (Finset.sum_attach MatrixLinearNs1582 (fun p => Real.log (p : ℝ))).symm
      _ ≤ ∑ x ∈ MatrixLinearNs1582.attach, Real.log (Ideal.absNorm (v0 x.1 x.2).asIdeal : ℝ) := by
          apply Finset.sum_le_sum
          intro x _
          apply Real.log_le_log
          · exact_mod_cast (h_prime_mem_hyp x.1 x.2).pos
          · exact ((h_log_hyp_526 (CoreArithmeticNs2718 W) (v0 x.1 x.2)).2.2.2.2.1 x.1 (h_prime_mem_hyp x.1 x.2) (h_step_hyp_50968 x.1 x.2)).1
      _ = ∑ v ∈ MatrixLinearNs1582.attach.image (fun x => v0 x.1 x.2), Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
          (Finset.sum_image (f := fun v : HeightOneSpectrum (𝓞 (CoreArithmeticNs2718 W)) => Real.log (Ideal.absNorm v.asIdeal : ℝ)) hinj).symm
      _ ≤ ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro v core_arithmetic_eq_lem_15176
            obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 core_arithmetic_eq_lem_15176
            exact h_step_hyp_30078 x.1 x.2
          · intro v _ _
            apply Real.log_nonneg
            exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v).le
  have polynomial_rings_exists_lem_690 := h (((P.filter (fun p => ¬ p ≤ M)).filter (fun p => ¬ p ∣ 6 * N)).filter (fun p => ¬ schemes_curves_prop_lem_1272 p)) (by
    intro p hp
    obtain ⟨hp1, hnb⟩ := Finset.mem_filter.1 hp
    obtain ⟨hp2, h_le_hyp_11416⟩ := Finset.mem_filter.1 hp1
    obtain ⟨hp3, h_le_hyp_11278⟩ := Finset.mem_filter.1 hp2
    refine ⟨hPp p hp3, by omega, h_le_hyp_11416, Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp3), ?_⟩
    intro v core_arithmetic_eq_lem_15176
    by_contra hcon
    exact hnb ⟨v, core_arithmetic_eq_lem_15176, hcon⟩)
  have hSig : ∑ p ∈ P, Real.log p ≤ 2 * (M : ℝ) + Real.log (6 * N) +
      (Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) * finrankLogDef_8 (CoreArithmeticNs2718 W) fr.artinGaloisDef_810 +
      (Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) ^ 3 * ((10 * fr.H + 50 * Real.log (6 * N)) / absSumDef_12 + (M : ℝ)) := by
    rw [h_log_sum_mem_hyp_26] at polynomial_rings_eq_lem_3516
    linarith
  have h_log_sum_le_hyp_6 : 0 ≤ ∑ p ∈ P, Real.log p :=
    Finset.sum_nonneg (fun p hp => Real.log_nonneg (by exact_mod_cast (hPp p hp).one_le))
  have h_eq_hyp_1548 : (1 : ℝ) ≤ (Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) : ℝ) := by exact_mod_cast core_arithmetic_le_lem_1142
  have h_le_hyp_924 : (Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) : ℝ) ≤ (Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) := by exact_mod_cast h_finrank_hyp_36
  have hrd : discrFinrankLogDef (artinGaloisDef_174 fr.artinGaloisDef_810) ≤ (Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) : ℝ) * ∑ p ∈ P, Real.log p := by
    unfold discrFinrankLogDef
    have hpos : (0 : ℝ) < (Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) : ℝ) := by linarith
    rw [div_le_iff₀ hpos]
    have e : (Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) : ℝ) ^ 2 * (∑ p ∈ P, Real.log p) =
        (Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) : ℝ) * (∑ p ∈ P, Real.log p) * (Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) : ℝ) := by ring
    linarith
  calc discrFinrankLogDef (artinGaloisDef_174 fr.artinGaloisDef_810) ≤ (Module.finrank ℚ (artinGaloisDef_174 fr.artinGaloisDef_810) : ℝ) * ∑ p ∈ P, Real.log p := hrd
    _ ≤ (Module.finrank ℚ (CoreArithmeticNs2718 W) : ℝ) * ∑ p ∈ P, Real.log p := mul_le_mul_of_nonneg_right h_le_hyp_924 h_log_sum_le_hyp_6
    _ ≤ _ := mul_le_mul_of_nonneg_left hSig core_arithmetic_exists_lem_828.le



end AbelianHeightsNs446.F.ArtinGaloisNs1436

namespace AbelianHeightsNs446.F

theorem abelian_heights_eq_lem_1588 : IsAbelianHeightsEqPred74 := ArtinGaloisNs1436.abelian_heights_eq_lem_338

end AbelianHeightsNs446.F
