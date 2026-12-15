module
public import Proofs.AbelianHeights.MatrixLinearNs12MatrixPrimePred4
public import Proofs.AbelianHeights.CoreArithmeticNs3806AbelianHeightsEq

@[expose] public section

noncomputable section

namespace Arithmetic2.Variants.MatrixLinearNs12

open AbcStatement Corollaries IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

namespace AbelianHeightsNs382

variable {F : Type} [Field F] [NumberField F]

theorem convex_measure_nonempty_lem {K : Type} [Field K] (σ : K →+* ℂ) :
    ∃ ι : AlgebraicClosure K →+* ℂ, ∀ a, ι (algebraMap K _ a) = σ a := by
  let _ := σ.toAlgebra
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom,
    fun a ↦ (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).commutes a⟩

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1330 (W : WeierstrassCurve F) (φ : F →+* ℂ) :
    1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
  have h := congrArg φ W.c_relation
  simpa [map_ofNat] using h

theorem abelian_heights_ne_lem_26 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (φ : F →+* ℂ) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 := by
  intro h
  have h1 := polynomial_rings_eq_of_mvpoly_poly_lem_1330 W φ
  rw [h, sub_self, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · norm_num at h1
  · exact hΔ ((map_eq_zero φ).1 h1)

theorem abelian_heights_ne_lem_28 (W : WeierstrassCurve F) (φ : F →+* ℂ) :
    φ (jInv W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1330, jInv, map_div₀, map_pow, mul_div_mul_left _ _ (by norm_num : (1728 : ℂ) ≠ 0)]

theorem discr_eq_lem_84 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (φ : F →+* ℂ) (τ : ℍ)
    (μ : ℂ) (hM : IsAbelianHeightsNeZeroPred52 (φ W.c₄) (φ W.c₆) τ μ) :
    φ (jInv W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 := by
  obtain ⟨hμ, h4, core_arithmetic_eq_lem_23628⟩ := hM
  have hD : φ W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    have h1 := polynomial_rings_eq_of_mvpoly_poly_lem_1330 W φ
    rw [h4, core_arithmetic_eq_lem_23628, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq] at *
    linear_combination h1 / 1728
  have h_step_hyp_55418 : φ W.Δ ≠ 0 := (map_ne_zero φ).2 hΔ
  have hd : ModularForm.discriminant τ ≠ 0 := by
    intro h; rw [h, mul_zero] at hD; exact h_step_hyp_55418 hD
  rw [jInv, map_div₀, map_pow, hD, h4]
  field_simp

theorem finrank_le_of_prime_spectrum_prime_lem_4 (w : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (core_arithmetic_eq_lem_15176 : w.valuation F (p : F) < 1) : valPrimeSpectrumDef_6 w (p : F) ≤ finrank ℚ F := by
  rw [Arithmetic2.AbelianHeightsNs198.CoreArithmeticNs3806.abelian_heights_eq_lem_1020 F w p hp core_arithmetic_eq_lem_15176]
  have := Arithmetic2.AbelianHeightsNs198.CoreArithmeticNs3806.AbelianHeightsNs330.ideal_prop_of_prime_spectrum_prime_lem w hp core_arithmetic_eq_lem_15176
  have : Fact p.Prime := ⟨hp⟩
  have : (Ideal.span {(p : ℤ)}).IsPrime :=
    (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr (Nat.prime_iff_prime_int.mp hp)
  let _ : Fintype ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)) := Fintype.ofFinite _
  have hsum := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 F)
  rw [NumberField.RingOfIntegers.rank] at hsum
  have hle : w.asIdeal.ramificationIdx ℤ * w.asIdeal.inertiaDeg ℤ ≤ finrank ℚ F := by
    rw [← hsum]
    exact Finset.single_le_sum (f := fun P : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F) ↦
      P.1.ramificationIdx ℤ * P.1.inertiaDeg ℤ) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ (⟨w.asIdeal, w.isPrime, inferInstance⟩ : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F)))
  have hf : 0 < w.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos _ ℤ
  have : w.asIdeal.ramificationIdx ℤ ≤ finrank ℚ F := le_trans (Nat.le_mul_of_pos_right _ hf) hle
  exact_mod_cast this

theorem fin_place_ideal_le_lem {x : F} (h : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x ≤ 1)
    (v : FinitePlace F) : v x ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)).2 (h _)

theorem abelian_heights_not_of_prime_spectrum_finrank_lem (h_sum_hyp_356 : PrimeSpectrumFinrankPrimeStruct) (W : WeierstrassCurve F) {p : ℕ}
    (w : HeightOneSpectrum (𝓞 F)) (hΔ : W.Δ ≠ 0) (hp : p.Prime) (h_le_hyp_11598 : 20 ≤ p)
    (hd : 2 * finrank ℚ F + 1 < p) (hN : IsAbelianHeightsExistsPred46 W p)
    (hj : 1 < w.valuation F (jInv W)) (core_arithmetic_eq_lem_15176 : w.valuation F (p : F) ≠ 1) : False := by
  have hle : w.valuation F (p : F) ≤ 1 := by
    simpa using w.valuation_le_one (K := F) (p : 𝓞 F)
  have hlt := lt_of_le_of_ne hle core_arithmetic_eq_lem_15176
  have h1 := h_sum_hyp_356 F W p w hΔ hp h_le_hyp_11598 hd hN hlt
  have h2 := finrank_le_of_prime_spectrum_prime_lem_4 w hp hlt
  have h3 : valPrimeSpectrumDef_6 w (jInv W) ≤ -1 := by
    have h0 : w.valuation F (jInv W) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hj)
    have h4 := (WithZero.log_lt_log one_ne_zero h0).2 hj
    rw [WithZero.log_one] at h4
    unfold valPrimeSpectrumDef_6
    omega
  have hp2 : (20 : ℤ) ≤ p := by exact_mod_cast h_le_hyp_11598
  have hd' : 2 * (finrank ℚ F : ℤ) + 1 < p := by exact_mod_cast hd
  have hP : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hP]

theorem val_iff_lem_104 {x : F} {M : ℝ} (hfin : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x ≤ 1)
    (hinf : ∀ σ : F →+* ℂ, log (max 1 ‖σ x‖) ≤ M) : ht x ≤ M := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hf : ∑ᶠ v : FinitePlace F, log⁺ (v x) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ (posLog_eq_zero_iff _).2 (by
      rw [abs_of_nonneg (apply_nonneg _ _)]; exact fin_place_ideal_le_lem hfin v)
  have hi : ∑ v : InfinitePlace F, (v.mult : ℝ) * log⁺ (v x) ≤
      ∑ v : InfinitePlace F, (v.mult : ℝ) * M := by
    refine Finset.sum_le_sum fun v _ ↦ mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [posLog_eq_log_max_one (apply_nonneg _ _), ← InfinitePlace.norm_embedding_eq]
    exact hinf _
  have hsum : ∑ v : InfinitePlace F, (v.mult : ℝ) * M = finrank ℚ F * M := by
    rw [← Finset.sum_mul, ← InfinitePlace.sum_mult_eq]
    push_cast
    rfl
  unfold ht
  rw [NumberField.logHeight₁_eq, hf, add_zero, div_le_iff₀ hd, mul_comm]
  exact hi.trans hsum.le

private def IsAbelianHeightsLePred4 (m : ℕ) : ℕ := 2 ^ m

private theorem abelian_heights_le_lem_128 (m : ℕ) (h : 16 ≤ m) : (2 : ℕ) ^ 16 ≤ IsAbelianHeightsLePred4 m :=
  Nat.pow_le_pow_right (by norm_num) h

theorem core_arithmetic_le_lem_6176 : (2 : ℕ) ^ 16 ≤ abelianHeightsDef_344 := abelian_heights_le_lem_128 (2 ^ 160) (by norm_num)

theorem abelian_heights_le_lem_344 {p : ℕ} (hp : abelianHeightsDef_344 ≤ p) : 8 ≤ log p := by
  have h_norm_lt_hyp_22 : (2 : ℝ) ^ 16 ≤ p := by
    exact_mod_cast core_arithmetic_le_lem_6176.trans hp
  have h := Real.log_le_log (by positivity) h_norm_lt_hyp_22
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

theorem abelian_heights_le_lem_1032 {p : ℕ} (hp : abelianHeightsDef_344 ≤ p) : 20 ≤ p := by
  have := core_arithmetic_le_lem_6176
  omega

theorem MatrixStruct106 {L : ℝ} (hL : 8 ≤ L) : 7 * L ^ 20 + 100 ≤ L ^ 21 := by
  have h1 : (100 : ℝ) ≤ L ^ 20 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 20)
  have h2 : 8 * L ^ 20 ≤ L * L ^ 20 := mul_le_mul_of_nonneg_right hL (by positivity)
  have h3 : L ^ 21 = L * L ^ 20 := by ring
  linarith

theorem abelian_heights_eq_of_matrix_prime_lem_10 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) :
    ρ (-1) * ρ (-1) = 1 := by
  rw [← map_mul]; simp

theorem core_arithmetic_eq_of_matrix_prime_lem_24 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    matrixZmodDef_28 ρ g (fun y ↦ φ y * c) x = matrixZmodDef_28 ρ g φ x * c := by
  simp only [matrixZmodDef_28, Finset.sum_mul, mul_assoc]

theorem abelian_heights_eq_of_matrix_prime_lem {p n s k : ℕ} [Fact p.Prime] (hMod : IsMatrixPrimeZmodExistsPred6) {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (h_le_hyp_11598 : 20 ≤ p) (hT : IsPrimeZmodDvdPred p n s k)
    (hS : IsCoprimeSumExistsPred2 n κ) (hW : IsMatrixZmodMatrixExistsPred2 ρ) (τ : ℍ) :
    matrixZmodDef_28 ρ (-1) (matrixDef_484 κ τ) = matrixDef_484 κ τ := by
  have hk : Even k := by
    rcases hT.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  funext x
  have h := (hMod p n s k κ ρ h_le_hyp_11598 hT hS hW).1 (-1) τ x
  have hη : ModularForm.eta τ ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)
  have hl : ((fun τ ↦ contDef_28 κ s τ x) ∣[(k : ℤ)] (-1 : SL(2, ℤ))) τ = contDef_28 κ s τ x := by
    have hd : denom (SpecialLinearGroup.toGL (-1 : SL(2, ℤ))) (τ : ℂ) = -1 := by
      simp [denom, SpecialLinearGroup.toGL]
    have hz : (-1 : ℂ) ^ (-(k : ℤ)) = 1 := by
      rw [_root_.zpow_neg, zpow_natCast, hk.neg_one_pow, inv_one]
    rw [ModularForm.SL_slash_apply, hd, ModularGroup.SL_neg_smul, one_smul, hz, mul_one]
  have hm : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j; simp
  rw [hl, hm] at h
  have h' := core_arithmetic_eq_of_matrix_prime_lem_24 ρ (-1) (matrixDef_484 κ τ) (ModularForm.eta τ ^ s) x
  have h'' : matrixDef_484 κ τ x * ModularForm.eta τ ^ s =
      matrixZmodDef_28 ρ (-1) (matrixDef_484 κ τ) x * ModularForm.eta τ ^ s := by
    rw [← h']; exact h
  exact (mul_right_cancel₀ hη h'').symm

end AbelianHeightsNs382

open AbelianHeightsNs382 in
theorem abelian_heights_eq_lem_1914 : AbelianHeightsNs382 := by
  intro cardDef_78 h_sum_hyp_356 h_eq_hyp_6460 hMod h_eq_hyp_1070 F _ _ W p n s k _ κ ρ hΔ h_finrank_le_hyp_52 hd hN hT hS hW
  have h_le_hyp_11598 := abelian_heights_le_lem_1032 h_finrank_le_hyp_52
  have hp : p.Prime := Fact.out
  by_cases h_step_hyp_59630 : ∃ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (jInv W)
  · obtain ⟨w, hw⟩ := h_step_hyp_59630
    by_cases core_arithmetic_eq_lem_15176 : w.valuation F (p : F) = 1
    · right
      obtain ⟨ι, -⟩ := convex_measure_nonempty_lem (Classical.arbitrary (InfinitePlace F)).embedding
      obtain ⟨τ, μ, hτ, hM, -, -⟩ := hMod (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆))
        (abelian_heights_ne_lem_26 W hΔ (ι.comp (algebraMap F _)))
      exact ⟨ι, τ, μ, hτ, hM, fun J matrix_eq_zero_lem_168 ↦ cardDef_78 p n s k κ ρ J F (ι.comp (algebraMap F _)) (jInv W) τ w
        h_finrank_le_hyp_52 hT hS hW matrix_eq_zero_lem_168 (discr_eq_lem_84 W hΔ (ι.comp (algebraMap F _)) τ μ hM) hw core_arithmetic_eq_lem_15176⟩
    · exact (abelian_heights_not_of_prime_spectrum_finrank_lem h_sum_hyp_356 W w hΔ hp h_le_hyp_11598 hd hN hw core_arithmetic_eq_lem_15176).elim
  · push Not at h_step_hyp_59630
    by_cases h_step_hyp_47216 : ∀ σ : F →+* ℂ, log (max 1 ‖σ (jInv W)‖) ≤ 7 * log p ^ 20 + 100
    · exact Or.inl ((val_iff_lem_104 h_step_hyp_59630 h_step_hyp_47216).trans (MatrixStruct106 (abelian_heights_le_lem_344 h_finrank_le_hyp_52)))
    · right
      push Not at h_step_hyp_47216
      obtain ⟨σ, hσ⟩ := h_step_hyp_47216
      obtain ⟨ι, hι⟩ := convex_measure_nonempty_lem σ
      obtain ⟨τ, μ, hτ, hM, -, diff_on_diff_exists_lem_8⟩ := hMod (σ W.c₄) (σ W.c₆) (abelian_heights_ne_lem_26 W hΔ σ)
      rw [← abelian_heights_ne_lem_28] at diff_on_diff_exists_lem_8
      have core_arithmetic_eq_of_has_deriv_lem : log p ^ 20 ≤ τ.im := by linarith
      refine ⟨ι, τ, μ, hτ, by rw [hι, hι]; exact hM, fun J matrix_eq_zero_lem_168 ↦ ?_⟩
      exact h_eq_hyp_6460 p n κ ρ J τ h_finrank_le_hyp_52 hT.1 hS hW (abelian_heights_eq_of_matrix_prime_lem_10 ρ) (abelian_heights_eq_of_matrix_prime_lem h_eq_hyp_1070 h_le_hyp_11598 hT hS hW τ)
        matrix_eq_zero_lem_168 hτ core_arithmetic_eq_of_has_deriv_lem

end Arithmetic2.Variants.MatrixLinearNs12
