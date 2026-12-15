module

public import Proofs.AbelianHeights.AbelianHeightsNs156CoreArithmeticNs3112
public import Proofs.AbelianHeights.MatrixLinearNs1572CongruenceAbelianHeightsLt
public import Proofs.AbelianHeights.MatrixLinearNs1572FinPlaceIdeal
public import Proofs.AbelianHeights.CorollariesFinPlaceIdeal
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNePart5
public import Proofs.WittSubspace.CorollariesWittSubspaceEq

public section

namespace Corollaries.AbelianHeightsNs156

open NumberField IsDedekindDomain Module Polynomial AbcStatement Arithmetic2.V.EffectiveForm MatrixLinearNs1572

variable {F : Type} [Field F] [NumberField F]

private theorem prime_spectrum_val_abs_lt_lem_2 (y : F) :
    {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F y}.Finite :=
  HeightOneSpectrum.Support.finite (𝓞 F) y

private theorem prime_spectrum_val_abs_lt_lem_4 {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y < 1}.Finite :=
  (prime_spectrum_val_abs_lt_lem_2 y⁻¹).subset fun v core_arithmetic_eq_lem_15176 => by
    simp only [Set.mem_ofPred_eq, map_inv₀] at core_arithmetic_eq_lem_15176 ⊢
    exact one_lt_inv₀ ((Valuation.pos_iff _).2 hy) |>.2 core_arithmetic_eq_lem_15176

private theorem sum_mem_lem_356 {α : Type*} {P : α → Prop}
    [DecidablePred P] {T : Finset α} (hT : ∀ v, P v → v ∈ T) (g : α → ℝ) :
    ∑ᶠ (v) (_ : P v), g v = ∑ v ∈ T, if P v then g v else 0 := by
  rw [← Finset.sum_filter]
  exact finsum_cond_eq_sum_of_cond_iff _ fun {v} _ => by simpa using hT v

private theorem ideal_norm_ideal_lt_of_prime_spectrum_val_lem_2 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, 1 < v.valuation F y → v ∈ T) :
    ∑ v ∈ T, (if 1 < v.valuation F y then 1 else 0 : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * IsPrimeSpectrumIdealNormIdealLtPred8 y := by
  rw [IsPrimeSpectrumIdealNormIdealLtPred8, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    sum_mem_lem_356 hT]
  simp only [ite_mul, one_mul, zero_mul]

private theorem ideal_norm_ideal_lt_of_prime_spectrum_val_lem {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (if v.valuation F y < 1 then 1 else 0 : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * abelianHeightsDef_184 y := by
  rw [abelianHeightsDef_184, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne'),
    sum_mem_lem_356 hT]
  simp only [ite_mul, one_mul, zero_mul]

private theorem val_lt_of_prime_spectrum_lem_28 {v : HeightOneSpectrum (𝓞 F)} {y : F}
    (h : primeSpectrumValPrimeSpectrumDef v y ≠ 0) : v.valuation F y < 1 := by
  have hy : v.valuation F y ≠ 0 := fun hy => h (by simp [primeSpectrumValPrimeSpectrumDef, hy])
  rw [← WithZero.exp_log hy, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  unfold primeSpectrumValPrimeSpectrumDef at h
  omega

private theorem ideal_norm_ideal_mem_of_prime_spectrum_val_lem_6 {y : F} {T : Finset (HeightOneSpectrum (𝓞 F))}
    (hT : ∀ v, v.valuation F y < 1 → v ∈ T) :
    ∑ v ∈ T, (primeSpectrumValPrimeSpectrumDef v y : ℝ) * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * valDef_12 y := by
  rw [valDef_12, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 finrank_pos.ne')]
  refine (finsum_eq_sum_of_support_subset _ fun v core_arithmetic_eq_lem_15176 => hT v ?_).symm
  exact val_lt_of_prime_spectrum_lem_28 (Nat.cast_ne_zero.1 (left_ne_zero_of_mul core_arithmetic_eq_lem_15176))

open scoped Classical in
private noncomputable def primeSpectrumDef_52 (τ : F ≃ₐ[ℚ] F) {M : ℕ} (p : Fin M → F)
    (A B : F[X]) (v : HeightOneSpectrum (𝓞 F)) (z : F) : ℝ :=
  (if 1 < v.valuation F z then 1 else 0) + (if 1 < v.valuation F (τ z) then 1 else 0) +
    ((∑ i, (primeSpectrumValPrimeSpectrumDef v (z - p i) : ℝ)) + primeSpectrumValPrimeSpectrumDef v (abelianHeightsDef_716 A B z (τ z))) / 2 +
      ∑ ρ ∈ artinGaloisDef_966 τ p \ Finset.univ.image p, (if v.valuation F (z - ρ) < 1 then 1 else 0)

private theorem abelian_heights_le_of_prime_spectrum_lem_20 (τ : F ≃ₐ[ℚ] F) {M : ℕ} (p : Fin M → F) (A B : F[X])
    (v : HeightOneSpectrum (𝓞 F)) (z : F) : 0 ≤ primeSpectrumDef_52 τ p A B v z := by
  unfold primeSpectrumDef_52
  positivity

private theorem abelian_heights_le_lem_396 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) :
    2 * (4 * g ^ 2 + 4 * g + 2) * (2 * g + 1) ≤ G' g := by
  have h₁ : g + 1000 ≤ G^[2 + 1] g := hG.1.log_le_lem_14 (hG.1.core_arithmetic_le_lem_262 2 g) (hG.1.core_arithmetic_le_lem_2840 g)
  have h₂ : 4 ≤ G^[2 + 1] g := hG.1.up ((by norm_num : 4 ≤ 1000).trans (hG.1.core_arithmetic_le_lem_2840 g))
    (by norm_num)
  refine hG.le (le_trans ?_ (hG.1.artin_galois_le_of_nat_deg_lem h₁ h₂)) (by norm_num)
  ring_nf
  nlinarith [Nat.zero_le g, Nat.zero_le (g ^ 2), Nat.zero_le (g ^ 3), Nat.zero_le (g ^ 4)]

open scoped Classical in
theorem abelian_heights_le_lem_538 : IsAbelianHeightsEqPred366 := by
  intro G G' hG h_step_hyp_61488 g F _ _ τ M p A B hM hp hA hB hpL z hsq hz h_step_hyp_58444
  have h_le_hyp_12994 : ∀ ρ ∈ artinGaloisDef_966 τ p, ht ρ ≤ g := by
    intro ρ hρ
    rcases Finset.mem_union.1 hρ with h | h <;> obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 h
    · exact hp i
    · exact (witt_subspace_eq_lem_2014 F τ (p i)).le.trans (hp i)
  have h_card_le_hyp_412 : (artinGaloisDef_966 τ p).card ≤ 2 * g := by
    refine (Finset.card_union_le _ _).trans ?_
    have h₁ := Finset.card_image_le (s := Finset.univ) (f := p)
    have h₂ := Finset.card_image_le (s := Finset.univ) (f := fun i => τ (p i))
    simp only [Finset.card_univ, Fintype.card_fin] at h₁ h₂
    omega
  set Y : Finset F := artinGaloisDef_966 τ p ∪
    (artinGaloisDef_966 τ p ×ˢ artinGaloisDef_966 τ p).image (fun x => x.1 - x.2) ∪
      (Finset.range (g + 1)).image A.coeff ∪ (Finset.range (g + 1)).image B.coeff with hY
  have h_card_le_hyp_222 : Y.card ≤ 4 * g ^ 2 + 4 * g + 2 := by
    have hD : ((artinGaloisDef_966 τ p ×ˢ artinGaloisDef_966 τ p).image fun x : F × F => x.1 - x.2).card ≤
        2 * g * (2 * g) :=
      Finset.card_image_le.trans (Finset.card_product _ _ ▸ Nat.mul_le_mul h_card_le_hyp_412 h_card_le_hyp_412)
    have hC (P : F[X]) : ((Finset.range (g + 1)).image P.coeff).card ≤ g + 1 :=
      Finset.card_image_le.trans (Finset.card_range _).le
    calc Y.card ≤ 2 * g + 2 * g * (2 * g) + (g + 1) + (g + 1) :=
          (Finset.card_union_le _ _).trans (Nat.add_le_add ((Finset.card_union_le _ _).trans
            (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add h_card_le_hyp_412 hD))
              (hC A))) (hC B))
      _ = 4 * g ^ 2 + 4 * g + 2 := by ring
  have h_le_hyp_6784 : ∀ y ∈ Y, ht y ≤ 2 * g + 1 := by
    have diff_on_diff_exists_lem_8 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · rcases Finset.mem_union.1 hy with hy | hy
      · rcases Finset.mem_union.1 hy with hy | hy
        · linarith [h_le_hyp_12994 y hy]
        · obtain ⟨⟨ρ, ρ'⟩, h_le_hyp_794, rfl⟩ := Finset.mem_image.1 hy
          obtain ⟨hρ, h_le_hyp_10960⟩ := Finset.mem_product.1 h_le_hyp_794
          linarith [abelian_heights_le_lem_870 ρ ρ', h_le_hyp_12994 ρ hρ, h_le_hyp_12994 ρ' h_le_hyp_10960]
      · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
        linarith [hA.2 k]
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hy
      linarith [hB.2 k]
  obtain ⟨S, h_eq_hyp_4264, h_step_hyp_25010⟩ := h_step_hyp_61488 F Y (2 * g + 1) h_le_hyp_6784
  have h_step_hyp_58940 (v : HeightOneSpectrum (𝓞 F)) (core_arithmetic_eq_lem_15176 : v ∉ S) :
      (∀ ρ ∈ artinGaloisDef_966 τ p, v.valuation F ρ ≤ 1) ∧
      (∀ ρ ∈ artinGaloisDef_966 τ p, ∀ ρ' ∈ artinGaloisDef_966 τ p, ρ ≠ ρ' → v.valuation F (ρ - ρ') = 1) ∧
      (∀ k, v.valuation F (A.coeff k) ≤ 1) ∧ ∀ k, v.valuation F (B.coeff k) ≤ 1 := by
    have hunit (y : F) (hy : y ∈ Y) : v.valuation F y ≤ 1 := by
      by_cases h0 : y = 0
      · simp [h0]
      · exact (h_step_hyp_25010 v core_arithmetic_eq_lem_15176 y hy h0).le
    have hcoeff (P : F[X]) (hP : MatrixLinearNs1500 g P)
        (hmem : ∀ k ≤ g, P.coeff k ∈ Y) (k : ℕ) : v.valuation F (P.coeff k) ≤ 1 := by
      by_cases hk : k ≤ g
      · exact hunit _ (hmem k hk)
      · rw [coeff_eq_zero_of_natDegree_lt (by have := hP.1; omega)]
        simp
    refine ⟨fun ρ hρ => hunit ρ (by rw [hY]; simp [hρ]), fun ρ hρ ρ' h_le_hyp_10960 coeff_ne_zero_of_val_lem => ?_,
      hcoeff A hA fun k hk => ?_, hcoeff B hB fun k hk => ?_⟩
    · refine h_step_hyp_25010 v core_arithmetic_eq_lem_15176 _ ?_ (sub_ne_zero.2 coeff_ne_zero_of_val_lem)
      rw [hY]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem (fun x : F × F => x.1 - x.2) (Finset.mk_mem_product hρ h_le_hyp_10960))))
    · rw [hY]
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))))
    · rw [hY]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  have hzρ (ρ : F) (hρ : ρ ∈ artinGaloisDef_966 τ p) : z - ρ ≠ 0 :=
    fun h => hz (sub_eq_zero.1 h ▸ hρ)
  have h_norm_lt_hyp_2 (i : Fin M) : z - p i ≠ 0 :=
    hzρ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i)))
  have hL (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ Real.log (Ideal.absNorm v.asIdeal) :=
    Real.log_natCast_nonneg _
  have h_lt_hyp_842 : (0 : ℝ) < finrank ℚ F := Nat.cast_pos.2 finrank_pos
  have hT : {v : HeightOneSpectrum (𝓞 F) | 1 < v.valuation F z ∨ 1 < v.valuation F (τ z) ∨
      (∃ ρ ∈ artinGaloisDef_966 τ p, v.valuation F (z - ρ) < 1) ∨
        v.valuation F (abelianHeightsDef_716 A B z (τ z)) < 1}.Finite := by
    simp only [Set.ofPred_or]
    exact (prime_spectrum_val_abs_lt_lem_2 z).union ((prime_spectrum_val_abs_lt_lem_2 _).union
      ((((artinGaloisDef_966 τ p).finite_toSet.biUnion fun ρ hρ =>
        prime_spectrum_val_abs_lt_lem_4 (hzρ ρ hρ)).subset fun v core_arithmetic_eq_lem_15176 => by
          obtain ⟨ρ, hρ, h⟩ := core_arithmetic_eq_lem_15176
          exact Set.mem_biUnion hρ h).union (prime_spectrum_val_abs_lt_lem_4 h_step_hyp_58444)))
  set T := hT.toFinset
  have h_abs_le_hyp_20 : {v : HeightOneSpectrum (𝓞 F) |
      1 < v.valuation F z ∨ ∃ ρ ∈ artinGaloisDef_966 τ p, v.valuation F (z - ρ) < 1} ⊆
      {v | 1 < v.valuation F z ∨ 1 < v.valuation F (τ z) ∨
        (∃ ρ ∈ artinGaloisDef_966 τ p, v.valuation F (z - ρ) < 1) ∨
          v.valuation F (abelianHeightsDef_716 A B z (τ z)) < 1} := by
    rintro v (h | h)
    exacts [Or.inl h, Or.inr (Or.inr (Or.inl h))]
  have hK := hT.subset h_abs_le_hyp_20
  have hlocal : ∀ v ∈ hK.toFinset, v ∉ S → Real.log (Ideal.absNorm v.asIdeal) ≤
      primeSpectrumDef_52 τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) := by
    intro v h_step_hyp_7498 h_mem_hyp_2832
    obtain ⟨h1, h2, h3, h4⟩ := h_step_hyp_58940 v h_mem_hyp_2832
    exact le_mul_of_one_le_left (hL v) (abelian_heights_mem_lem_58 F τ M p A B v z h1 h2 h3 h4
      hpL hsq hz h_step_hyp_58444 (hK.mem_toFinset.1 h_step_hyp_7498))
  have h_card_hyp_132 : ∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal) ≤
      ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
        ∑ v ∈ T, primeSpectrumDef_52 τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) := by
    rw [← Finset.sum_filter_add_sum_filter_not hK.toFinset (· ∈ S)]
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg
      (fun v core_arithmetic_eq_lem_15176 => (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2) fun v _ _ => hL v) ?_
    refine (Finset.sum_le_sum fun v core_arithmetic_eq_lem_15176 => hlocal v (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).1
      (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).2).trans (Finset.sum_le_sum_of_subset_of_nonneg ?_
        fun v _ _ => mul_nonneg (abelian_heights_le_of_prime_spectrum_lem_20 ..) (hL v))
    intro v core_arithmetic_eq_lem_15176
    exact hT.mem_toFinset.2 (h_abs_le_hyp_20 (hK.mem_toFinset.1 (Finset.mem_filter.1 core_arithmetic_eq_lem_15176).1))
  have hsplit : ∑ v ∈ T, primeSpectrumDef_52 τ p A B v z * Real.log (Ideal.absNorm v.asIdeal) =
      finrank ℚ F * (IsPrimeSpectrumIdealNormIdealLtPred8 z + IsPrimeSpectrumIdealNormIdealLtPred8 (τ z) +
        (∑ i, valDef_12 (z - p i) + valDef_12 (abelianHeightsDef_716 A B z (τ z))) / 2 +
          ∑ ρ ∈ artinGaloisDef_966 τ p \ Finset.univ.image p, abelianHeightsDef_184 (z - ρ)) := by
    simp only [primeSpectrumDef_52, add_mul, div_mul_eq_mul_div, Finset.sum_mul,
      Finset.sum_add_distrib, ← Finset.sum_div]
    rw [Finset.sum_comm (s := T), Finset.sum_comm (s := T),
      ideal_norm_ideal_lt_of_prime_spectrum_val_lem_2 fun v h => hT.mem_toFinset.2 (Or.inl h),
      ideal_norm_ideal_lt_of_prime_spectrum_val_lem_2 fun v h => hT.mem_toFinset.2 (Or.inr (Or.inl h)),
      ideal_norm_ideal_mem_of_prime_spectrum_val_lem_6 fun v h => hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inr h))),
      Finset.sum_congr rfl fun i _ => ideal_norm_ideal_mem_of_prime_spectrum_val_lem_6 fun v h =>
        hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨p i, ?_, h⟩))),
      Finset.sum_congr rfl fun ρ hρ => ideal_norm_ideal_lt_of_prime_spectrum_val_lem fun v h =>
        hT.mem_toFinset.2 (Or.inr (Or.inr (Or.inl ⟨ρ, (Finset.mem_sdiff.1 hρ).1, h⟩)))]
    · rw [← Finset.mul_sum, ← Finset.mul_sum]
      ring
    exact Finset.mem_union_left _ (Finset.mem_image_of_mem p (Finset.mem_univ i))
  have h_le_hyp_3772 : IsPrimeSpectrumIdealNormIdealLtPred8 z + IsPrimeSpectrumIdealNormIdealLtPred8 (τ z) +
      (∑ i, valDef_12 (z - p i) + valDef_12 (abelianHeightsDef_716 A B z (τ z))) / 2 +
        ∑ ρ ∈ artinGaloisDef_966 τ p \ Finset.univ.image p, abelianHeightsDef_184 (z - ρ) ≤
      ht z + ht (τ z) + ((∑ i, ht (z - p i)) + ht (abelianHeightsDef_716 A B z (τ z))) / 2 +
        ∑ ρ ∈ artinGaloisDef_966 τ p \ Finset.univ.image p, ht (z - ρ) := by
    gcongr with i _ ρ hρ
    exacts [abelian_heights_eq_lem_702 F z, abelian_heights_eq_lem_702 F (τ z),
      (log_height_eq_lem_54 F _).2 (h_norm_lt_hyp_2 i), (log_height_eq_lem_54 F _).2 h_step_hyp_58444,
      prime_spectrum_fin_place_log_height_lt_lem F _ (hzρ ρ (Finset.mem_sdiff.1 hρ).1)]
  have h_step_hyp_57512 : primeSpectrumIdealNormIdealDef_10 S ≤ G' g := by
    have hN : ((2 * (4 * g ^ 2 + 4 * g + 2) * (2 * g + 1) : ℕ) : ℝ) ≤ G' g :=
      by exact_mod_cast abelian_heights_le_lem_396 hG g
    have h_exists_hyp_348 : (Y.card : ℝ) ≤ 4 * g ^ 2 + 4 * g + 2 := by exact_mod_cast h_card_le_hyp_222
    push_cast at hN
    nlinarith [h_eq_hyp_4264, (Nat.cast_nonneg g : (0 : ℝ) ≤ g)]
  calc IsPrimeSpectrumIdealNormIdealExistsPred44 (artinGaloisDef_966 τ p) z
      = (∑ v ∈ hK.toFinset, Real.log (Ideal.absNorm v.asIdeal)) / finrank ℚ F := by
        rw [← finsum_mem_eq_finite_toFinset_sum]
        rfl
    _ ≤ (∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) +
          finrank ℚ F * (ht z + ht (τ z) + ((∑ i, ht (z - p i)) +
            ht (abelianHeightsDef_716 A B z (τ z))) / 2 +
              ∑ ρ ∈ artinGaloisDef_966 τ p \ Finset.univ.image p, ht (z - ρ))) / finrank ℚ F := by
        gcongr
        exact h_card_hyp_132.trans (by rw [hsplit]; gcongr)
    _ = primeSpectrumIdealNormIdealDef_10 S + (ht z + ht (τ z) + ((∑ i, ht (z - p i)) +
            ht (abelianHeightsDef_716 A B z (τ z))) / 2 +
              ∑ ρ ∈ artinGaloisDef_966 τ p \ Finset.univ.image p, ht (z - ρ)) := by
        rw [add_div, mul_div_cancel_left₀ _ h_lt_hyp_842.ne', primeSpectrumIdealNormIdealDef_10]
    _ ≤ _ := by linarith

end Corollaries.AbelianHeightsNs156
