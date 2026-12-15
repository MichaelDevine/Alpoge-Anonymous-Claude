module

public import Proofs.PolynomialRings.AbelianHeightsNs378NcardLePred2

noncomputable section

namespace Corollaries.AbelianHeightsNs378

open NumberField Height IsDedekindDomain Real Module AbcStatement Corollaries.ArtinGaloisNs490

variable {L : Type} [Field L] [NumberField L]

private theorem val_lt_of_prime_spectrum_lem_10 {x : L} (hx : x ≠ 0) {v : HeightOneSpectrum (𝓞 L)}
    (h : v.valuation L x < 1) : 1 < v.valuation L x⁻¹ := by
  rw [map_inv₀]
  by_contra hle
  push Not at hle
  have h1 : v.valuation L x * (v.valuation L x)⁻¹ = 1 :=
    mul_inv_cancel₀ ((Valuation.ne_zero_iff _).mpr hx)
  have h2 : v.valuation L x * (v.valuation L x)⁻¹ ≤ v.valuation L x * 1 := by gcongr
  rw [h1, mul_one] at h2
  exact lt_irrefl _ (lt_of_le_of_lt h2 h)

private theorem prime_spectrum_fin_place_inj_finite_lem_2 :
    Function.Injective (FinitePlace.mk : HeightOneSpectrum (𝓞 L) → FinitePlace L) := by
  intro a b h
  have := congrArg FinitePlace.maximalIdeal h
  rwa [FinitePlace.maximalIdeal_mk, FinitePlace.maximalIdeal_mk] at this

private theorem prime_spectrum_val_abs_ne_lem_6 {x : L} (hx : x ≠ 0) :
    {v : HeightOneSpectrum (𝓞 L) | v.valuation L x ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 L) x).union
    (HeightOneSpectrum.Support.finite (𝓞 L) x⁻¹)).subset ?_
  intro v core_arithmetic_eq_lem_15176
  simp only [Set.mem_ofPred_eq] at core_arithmetic_eq_lem_15176
  simp only [Set.mem_union, HeightOneSpectrum.Support, Set.mem_ofPred_eq]
  rcases lt_or_gt_of_ne core_arithmetic_eq_lem_15176 with h | h
  · exact Or.inr (val_lt_of_prime_spectrum_lem_10 hx h)
  · exact Or.inl h

private theorem fin_place_ideal_norm_le_of_prime_spectrum_val_lem_6 {x : L} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 L))
    (core_arithmetic_eq_lem_15176 : v.valuation L x < 1) :
    (Ideal.absNorm v.asIdeal : ℝ) ≤ FinitePlace.mk v x⁻¹ := by
  have coeff_ne_zero_of_val_lem : v.valuation L x⁻¹ ≠ 0 := (Valuation.ne_zero_iff _).mpr (inv_ne_zero hx)
  have hgt : 1 < v.valuation L x⁻¹ := val_lt_of_prime_spectrum_lem_10 hx core_arithmetic_eq_lem_15176
  have hu : 1 < WithZero.unzero coeff_ne_zero_of_val_lem := by
    rw [← WithZero.coe_lt_coe, WithZero.coe_unzero]
    simpa using hgt
  have hn : (1 : ℤ) ≤ Multiplicative.toAdd (WithZero.unzero coeff_ne_zero_of_val_lem) := by
    have := Multiplicative.toAdd_lt.mpr hu
    simp only [toAdd_one] at this
    omega
  have hN : (1 : ℝ) ≤ Ideal.absNorm v.asIdeal := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', WithZeroMulInt.toNNReal_neg_apply _ coeff_ne_zero_of_val_lem]
  push_cast
  calc (Ideal.absNorm v.asIdeal : ℝ) = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℤ) :=
        (zpow_one _).symm
    _ ≤ _ := zpow_le_zpow_right₀ hN hn

private theorem prime_spectrum_log_height_ideal_norm_le_lem {y : L} (hy : y ≠ 0) :
    ∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : v.valuation L y < 1),
      Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ logHeight₁ y := by
  classical
  have hS : {v : HeightOneSpectrum (𝓞 L) | v.valuation L y < 1}.Finite :=
    (prime_spectrum_val_abs_ne_lem_6 hy).subset (fun v core_arithmetic_eq_lem_15176 => ne_of_lt core_arithmetic_eq_lem_15176)
  have h_step_hyp_21172 : y⁻¹ ≠ 0 := inv_ne_zero hy
  have hf1 : ∀ w : FinitePlace L, 1 ≤ max (w y⁻¹) 1 := fun w => le_max_right _ _
  have hfin : (Function.mulSupport fun w : FinitePlace L => max (w y⁻¹) 1).Finite := by
    refine (FinitePlace.hasFiniteMulSupport h_step_hyp_21172).subset ?_
    intro w hw
    simp only [Function.mem_mulSupport] at hw ⊢
    intro h
    apply hw
    simp [h]
  have hinj : Set.InjOn (FinitePlace.mk : HeightOneSpectrum (𝓞 L) → FinitePlace L)
      {v : HeightOneSpectrum (𝓞 L) | v.valuation L y < 1} := prime_spectrum_fin_place_inj_finite_lem_2.injOn
  have mvpoly_poly_tot_deg_le_lem_206 : (∏ᶠ w : FinitePlace L, max (w y⁻¹) 1) =
      ∏ w ∈ hS.toFinset.image FinitePlace.mk ∪ hfin.toFinset, max (w y⁻¹) 1 := by
    refine finprod_eq_prod_of_mulSupport_subset _ ?_
    intro w hw
    simp only [Finset.coe_union, Set.mem_union, Set.Finite.coe_toFinset]
    exact Or.inr hw
  calc ∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : v.valuation L y < 1),
        Real.log (Ideal.absNorm v.asIdeal : ℝ)
      = ∑ v ∈ hS.toFinset, Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
        finsum_mem_eq_finite_toFinset_sum _ hS
    _ ≤ ∑ v ∈ hS.toFinset, Real.log (max (FinitePlace.mk v y⁻¹) 1) := by
        apply Finset.sum_le_sum
        intro v core_arithmetic_eq_lem_15176
        have h_mem_hyp_2832 : v.valuation L y < 1 := hS.mem_toFinset.mp core_arithmetic_eq_lem_15176
        have hN : (0 : ℝ) < Ideal.absNorm v.asIdeal := by
          exact_mod_cast Nat.pos_of_ne_zero (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h))
        exact Real.log_le_log hN ((fin_place_ideal_norm_le_of_prime_spectrum_val_lem_6 hy v h_mem_hyp_2832).trans (le_max_left _ _))
    _ = ∑ w ∈ hS.toFinset.image FinitePlace.mk, Real.log (max (w y⁻¹) 1) := by
        rw [Finset.sum_image]
        intro a ha b hb h
        exact hinj (hS.mem_toFinset.mp ha) (hS.mem_toFinset.mp hb) h
    _ ≤ ∑ w ∈ hS.toFinset.image FinitePlace.mk ∪ hfin.toFinset, Real.log (max (w y⁻¹) 1) :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          (fun w _ _ => Real.log_nonneg (hf1 w))
    _ = Real.log (∏ᶠ w : FinitePlace L, max (w y⁻¹) 1) := by
        rw [mvpoly_poly_tot_deg_le_lem_206, Real.log_prod]
        intro w _
        exact (lt_of_lt_of_le zero_lt_one (hf1 w)).ne'
    _ ≤ logHeight₁ y := by
        rw [← logHeight₁_inv y]
        change _ ≤ Real.log (mulHeight₁ y⁻¹)
        rw [NumberField.mulHeight₁_eq]
        have hA : 1 ≤ ∏ v : InfinitePlace L, max (v y⁻¹) 1 ^ v.mult :=
          Finset.prod_induction _ (fun a => 1 ≤ a)
            (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
            le_rfl (fun v _ => one_le_pow₀ (le_max_right _ _))
        have hB : 0 < ∏ᶠ w : FinitePlace L, max (w y⁻¹) 1 := by
          rw [mvpoly_poly_tot_deg_le_lem_206]
          exact Finset.prod_pos (fun w _ => lt_of_lt_of_le zero_lt_one (hf1 w))
        exact Real.log_le_log hB (le_mul_of_one_le_left hB.le hA)

private theorem sum_le_of_abs_lem_18 {α ι : Type} [Fintype ι] (f : α → ℝ)
    (hf : ∀ a, 0 ≤ f a) (P : α → Prop) (Q : ι → α → Prop) (hQ : ∀ i, {a | Q i a}.Finite)
    (hPQ : ∀ a, P a → ∃ i, Q i a) :
    ∑ᶠ (a) (_ : P a), f a ≤ ∑ i, ∑ᶠ (a) (_ : Q i a), f a := by
  classical
  set T : Finset α := Finset.univ.biUnion fun i => (hQ i).toFinset with hT
  have h_mem_hyp_4026 : ∀ i a, Q i a → a ∈ T := fun i a h => by
    rw [hT, Finset.mem_biUnion]
    exact ⟨i, Finset.mem_univ _, (hQ i).mem_toFinset.mpr h⟩
  have hP : ∑ᶠ (a) (_ : P a), f a = ∑ a ∈ T.filter P, f a := by
    refine finsum_cond_eq_sum_of_cond_iff f (fun {a} _ => ?_)
    rw [Finset.mem_filter]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    obtain ⟨i, hi⟩ := hPQ a h
    exact h_mem_hyp_4026 i a hi
  have hQi : ∀ i, ∑ᶠ (a) (_ : Q i a), f a = ∑ a ∈ T, if Q i a then f a else 0 := by
    intro i
    rw [← Finset.sum_filter]
    refine finsum_cond_eq_sum_of_cond_iff f (fun {a} _ => ?_)
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨h_mem_hyp_4026 i a h, h⟩, fun h => h.2⟩
  rw [hP, Finset.sum_congr rfl (fun i _ => hQi i), Finset.sum_comm]
  calc ∑ a ∈ T.filter P, f a ≤ ∑ a ∈ T, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun a _ _ => hf a)
    _ ≤ ∑ a ∈ T, ∑ i, if Q i a then f a else 0 := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [hT, Finset.mem_biUnion] at ha
        obtain ⟨i, -, hi⟩ := ha
        have hi' : Q i a := (hQ i).mem_toFinset.mp hi
        calc f a = if Q i a then f a else 0 := by simp [hi']
          _ ≤ _ := Finset.single_le_sum (f := fun j => if Q j a then f a else 0)
              (fun j _ => by split_ifs <;> simp [hf a]) (Finset.mem_univ i)

private theorem prime_spectrum_fin_place_ideal_norm_ne_zero_lem (v : HeightOneSpectrum (𝓞 L)) :
    0 ≤ Real.log (Ideal.absNorm v.asIdeal : ℝ) :=
  Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)))

private theorem artin_galois_ne_zero_lem_782 {t : L} {v : HeightOneSpectrum (𝓞 L)}
    (h : 1 < v.valuation L t) : v.valuation L t⁻¹ < 1 := by
  rw [map_inv₀]
  exact inv_lt_one_of_one_lt₀ h

private theorem prime_spectrum_log_height_ideal_norm_ne_lem {t : L} (ht : t ≠ 0) :
    ∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : v.valuation L t ≠ 1),
      Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤ 2 * logHeight₁ t := by
  have hfin : ∀ s : L, s ≠ 0 → {v : HeightOneSpectrum (𝓞 L) | v.valuation L s < 1}.Finite :=
    fun s hs => (prime_spectrum_val_abs_ne_lem_6 hs).subset (fun v core_arithmetic_eq_lem_15176 => ne_of_lt core_arithmetic_eq_lem_15176)
  have hcov := sum_le_of_abs_lem_18 (fun v : HeightOneSpectrum (𝓞 L) =>
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) prime_spectrum_fin_place_ideal_norm_ne_zero_lem
    (fun v => v.valuation L t ≠ 1)
    (fun (b : Bool) v => v.valuation L (if b then t else t⁻¹) < 1)
    (fun b => by
      cases b with
      | false => exact hfin _ (inv_ne_zero ht)
      | true => exact hfin _ ht)
    (fun v core_arithmetic_eq_lem_15176 => by
      rcases lt_or_gt_of_ne core_arithmetic_eq_lem_15176 with h | h
      · exact ⟨true, by simpa using h⟩
      · exact ⟨false, by simpa using artin_galois_ne_zero_lem_782 h⟩)
  refine hcov.trans ?_
  rw [Fintype.sum_bool]
  simp only [ite_true, Bool.false_eq_true, ite_false]
  have h1 := prime_spectrum_log_height_ideal_norm_le_lem ht
  have h2 := prime_spectrum_log_height_ideal_norm_le_lem (inv_ne_zero ht)
  rw [logHeight₁_inv] at h2
  linarith


public theorem witt_subspace_eq_lem_1862 : PolynomialRingsStruct228 := by
  intro L _ _ N e he
  classical
  set g : Fin N × Fin N → L := fun p => if p.1 = p.2 then e p.1 else e p.1 - e p.2 with hg
  have hg0 : ∀ p, g p ≠ 0 := by
    rintro ⟨a, b⟩
    simp only [hg]
    split_ifs with h
    · exact he.2 a
    · exact sub_ne_zero.mpr (fun h' => h (he.1 h'))
  have hcov := sum_le_of_abs_lem_18 (fun v : HeightOneSpectrum (𝓞 L) =>
      Real.log (Ideal.absNorm v.asIdeal : ℝ)) prime_spectrum_fin_place_ideal_norm_ne_zero_lem
    (fun v => ¬ CoreArithmeticNs1506 e v) (fun p v => v.valuation L (g p) ≠ 1)
    (fun p => prime_spectrum_val_abs_ne_lem_6 (hg0 p))
    (fun v core_arithmetic_eq_lem_15176 => by
      unfold CoreArithmeticNs1506 at core_arithmetic_eq_lem_15176
      push Not at core_arithmetic_eq_lem_15176
      obtain ⟨a, ha⟩ := core_arithmetic_eq_lem_15176
      by_cases h1 : v.valuation L (e a) = 1
      · obtain ⟨b, hab, hb⟩ := ha h1
        exact ⟨(a, b), by simpa [hg, hab] using hb⟩
      · exact ⟨(a, a), by simpa [hg] using h1⟩)
  have hD : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have hgp : ∀ p : Fin N × Fin N, logHeight₁ (g p) ≤
      (finrank ℚ L : ℝ) * Real.log 2 + logHeight₁ (e p.1) + logHeight₁ (e p.2) := by
    rintro ⟨a, b⟩
    have ha := zero_le_logHeight₁ (e a)
    have hb := zero_le_logHeight₁ (e b)
    have h2 : 0 ≤ (finrank ℚ L : ℝ) * Real.log 2 := by positivity
    simp only [hg]
    split_ifs
    · linarith
    · have := logHeight₁_sub_le (e a) (e b)
      rwa [NumberField.totalWeight_eq_finrank] at this
  set S := ∑ a, logHeight₁ (e a) with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun a _ => zero_le_logHeight₁ (e a)
  have hsum : ∑ p : Fin N × Fin N,
      ((finrank ℚ L : ℝ) * Real.log 2 + logHeight₁ (e p.1) + logHeight₁ (e p.2)) =
      (N : ℝ) ^ 2 * ((finrank ℚ L : ℝ) * Real.log 2) + N * S + N * S := by
    simp only [Fintype.sum_prod_type, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, hS,
      Finset.mul_sum]
    ring
  have matrix_eq_zero_lem_168 : sumDef_416 e * finrank ℚ L = S := by
    rw [sumDef_416, Finset.sum_mul, hS]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ht, div_mul_cancel₀ _ hD.ne']
  have h_eq_hyp_1326 : ∑ᶠ (v : HeightOneSpectrum (𝓞 L)) (_ : ¬ CoreArithmeticNs1506 e v),
      Real.log (Ideal.absNorm v.asIdeal : ℝ) ≤
      2 * ((N : ℝ) ^ 2 * ((finrank ℚ L : ℝ) * Real.log 2) + N * S + N * S) := by
    refine hcov.trans ?_
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_le_sum fun p _ =>
      (prime_spectrum_log_height_ideal_norm_ne_lem (hg0 p)).trans (by linarith [hgp p])
  rw [primeSpectrumIdealNormIdealDef_16, div_le_iff₀ hD]
  have h_eq_hyp_322 : ((4 * N + 2) * sumDef_416 e + 2 * N ^ 2) * (finrank ℚ L : ℝ) =
      (4 * N + 2) * S + 2 * N ^ 2 * finrank ℚ L := by
    rw [← matrix_eq_zero_lem_168]
    ring
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  have h_log_hyp_218 : (N : ℝ) ^ 2 * ((finrank ℚ L : ℝ) * Real.log 2) ≤ N ^ 2 * finrank ℚ L := by
    rw [← mul_assoc]
    exact mul_le_of_le_one_right (by positivity) diff_on_diff_exists_lem_8
  rw [h_eq_hyp_322]
  nlinarith [mul_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N) hS0]

end Corollaries.AbelianHeightsNs378
