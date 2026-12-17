module
public import Proofs.Weierstrass.WeierstrassNumberFieldMatrix35
public import Proofs.NumberField.NumberFieldIdealAlgHom5

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs105.aux_sym_66

open aux_sym_4157 AuxNs3019 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups ModularForm Classical

namespace AuxNs4496

variable {F : Type} [Field F] [NumberField F]

theorem aux_lem_131 {K : Type} [Field K] (σ : K →+* ℂ) :
    ∃ ι : AlgebraicClosure K →+* ℂ, ∀ a, ι (algebraMap K _ a) = σ a := by
  let _ := σ.toAlgebra
  exact ⟨(IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).toRingHom,
    fun a ↦ (IsAlgClosed.lift : AlgebraicClosure K →ₐ[K] ℂ).commutes a⟩

theorem aux_eq_lem_15883 (W : WeierstrassCurve F) (φ : F →+* ℂ) :
    1728 * φ W.Δ = φ W.c₄ ^ 3 - φ W.c₆ ^ 2 := by
  have h := congrArg φ W.c_relation
  simpa [map_ofNat] using h

theorem ne_of_weierstrass_ring_hom_lem_2 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (φ : F →+* ℂ) :
    φ W.c₄ ^ 3 ≠ φ W.c₆ ^ 2 := by
  intro h
  have h1 := aux_eq_lem_15883 W φ
  rw [h, sub_self, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · norm_num at h1
  · exact hΔ ((map_eq_zero φ).1 h1)

theorem of_weierstrass_ring_hom_lem_2 (W : WeierstrassCurve F) (φ : F →+* ℂ) :
    φ (aux_sym_4971 W) = 1728 * φ W.c₄ ^ 3 / (φ W.c₄ ^ 3 - φ W.c₆ ^ 2) := by
  rw [← aux_eq_lem_15883, aux_sym_4971, map_div₀, map_pow, mul_div_mul_left _ _ (by norm_num : (1728 : ℂ) ≠ 0)]

theorem eq_of_weierstrass_ring_hom_lem_25 (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (φ : F →+* ℂ) (τ : ℍ)
    (μ : ℂ) (hM : auxDef_8123 (φ W.c₄) (φ W.c₆) τ μ) :
    φ (aux_sym_4971 W) * ModularForm.discriminant τ = ModularForm.E₄ τ ^ 3 := by
  obtain ⟨hμ, h4, aux_sym_10106⟩ := hM
  have hD : φ W.Δ = μ ^ 12 * ModularForm.discriminant τ := by
    have h1 := aux_eq_lem_15883 W φ
    rw [h4, aux_sym_10106, ModularForm.discriminant_eq_E₄_cube_sub_E₆_sq] at *
    linear_combination h1 / 1728
  have h_step_49070 : φ W.Δ ≠ 0 := (map_ne_zero φ).2 hΔ
  have hd : ModularForm.discriminant τ ≠ 0 := by
    intro h; rw [h, mul_zero] at hD; exact h_step_49070 hD
  rw [aux_sym_4971, map_div₀, map_pow, hD, h4]
  field_simp

theorem finrank_le_of_prime_lem_2 (w : HeightOneSpectrum (𝓞 F)) {p : ℕ} (hp : p.Prime)
    (aux_sym_6589 : w.valuation F (p : F) < 1) : aux_sym_7900 w (p : F) ≤ finrank ℚ F := by
  rw [aux_sym_5167.AuxNs2404.AuxNs6557.aux_lem_10378 F w p hp aux_sym_6589]
  have := aux_sym_5167.AuxNs2404.AuxNs6557.AuxNs3878.ideal_of_prime_lem_5 w hp aux_sym_6589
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

theorem aux_sym_810 {x : F} (h : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x ≤ 1)
    (v : FinitePlace F) : v x ≤ 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def]
  exact_mod_cast (WithZeroMulInt.toNNReal_le_one_iff (HeightOneSpectrum.one_lt_absNorm_nnreal _)).2 (h _)

theorem of_weierstrass_finrank_lem (h_step_54536 : weierstrassNumberFieldFinrankDef_6) (W : WeierstrassCurve F) {p : ℕ}
    (w : HeightOneSpectrum (𝓞 F)) (hΔ : W.Δ ≠ 0) (hp : p.Prime) (h_step_41701 : 20 ≤ p)
    (hd : 2 * finrank ℚ F + 1 < p) (hN : weierstrassDef_14 W p)
    (hj : 1 < w.valuation F (aux_sym_4971 W)) (aux_sym_6589 : w.valuation F (p : F) ≠ 1) : False := by
  have hle : w.valuation F (p : F) ≤ 1 := by
    simpa using w.valuation_le_one (K := F) (p : 𝓞 F)
  have hlt := lt_of_le_of_ne hle aux_sym_6589
  have h1 := h_step_54536 F W p w hΔ hp h_step_41701 hd hN hlt
  have h2 := finrank_le_of_prime_lem_2 w hp hlt
  have h3 : aux_sym_7900 w (aux_sym_4971 W) ≤ -1 := by
    have h0 : w.valuation F (aux_sym_4971 W) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hj)
    have h4 := (WithZero.log_lt_log one_ne_zero h0).2 hj
    rw [WithZero.log_one] at h4
    unfold aux_sym_7900
    omega
  have hp2 : (20 : ℤ) ≤ p := by exact_mod_cast h_step_41701
  have hd' : 2 * (finrank ℚ F : ℤ) + 1 < p := by exact_mod_cast hd
  have hP : (0 : ℤ) ≤ (p : ℤ) ^ 2 - 1 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h3 hP]

theorem aux_sym_2116 {x : F} {M : ℝ} (hfin : ∀ w : HeightOneSpectrum (𝓞 F), w.valuation F x ≤ 1)
    (hinf : ∀ σ : F →+* ℂ, log (max 1 ‖σ x‖) ≤ M) : ht x ≤ M := by
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hf : ∑ᶠ v : FinitePlace F, log⁺ (v x) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ (posLog_eq_zero_iff _).2 (by
      rw [abs_of_nonneg (apply_nonneg _ _)]; exact aux_sym_810 hfin v)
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

private def auxDef_396 (m : ℕ) : ℕ := 2 ^ m

private theorem aux_le_lem_1030 (m : ℕ) (h : 16 ≤ m) : (2 : ℕ) ^ 16 ≤ auxDef_396 m :=
  Nat.pow_le_pow_right (by norm_num) h

theorem aux_sym_10032 : (2 : ℕ) ^ 16 ≤ auxDef_5059 := aux_le_lem_1030 (2 ^ 160) (by norm_num)

theorem log_le_lem_209 {p : ℕ} (hp : auxDef_5059 ≤ p) : 8 ≤ log p := by
  have h_step_17156 : (2 : ℝ) ^ 16 ≤ p := by
    exact_mod_cast aux_sym_10032.trans hp
  have h := Real.log_le_log (by positivity) h_step_17156
  rw [Real.log_pow] at h
  have := Real.log_two_gt_d9
  push_cast at h
  linarith

theorem aux_le_lem_9276 {p : ℕ} (hp : auxDef_5059 ≤ p) : 20 ≤ p := by
  have := aux_sym_10032
  omega

theorem aux_le_lem_8521 {L : ℝ} (hL : 8 ≤ L) : 7 * L ^ 20 + 100 ≤ L ^ 21 := by
  have h1 : (100 : ℝ) ≤ L ^ 20 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hL 20)
  have h2 : 8 * L ^ 20 ≤ L * L ^ 20 := mul_le_mul_of_nonneg_right hL (by positivity)
  have h3 : L ^ 21 = L * L ^ 20 := by ring
  linarith

theorem eq_of_matrix_zmod_lem_68 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ) :
    ρ (-1) * ρ (-1) = 1 := by
  rw [← map_mul]; simp

theorem eq_of_zmod_complex_lem_10 {p : ℕ} [Fact p.Prime] (ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ)
    (g : SL(2, ZMod p)) (φ : (Fin 3 → ZMod p) → ℂ) (c : ℂ) (x : Fin 3 → ZMod p) :
    aux_sym_9481 ρ g (fun y ↦ φ y * c) x = aux_sym_9481 ρ g φ x * c := by
  simp only [aux_sym_9481, Finset.sum_mul, mul_assoc]

theorem eq_of_matrix_zmod_lem_7 {p n s k : ℕ} [Fact p.Prime] (hMod : matrixZmodPrimeDef_13) {κ : (Fin 3 → ℤ) → ℤ}
    {ρ : SL(2, ZMod p) →* Matrix (ZMod p) (ZMod p) ℂ} (h_step_41701 : 20 ≤ p) (hT : auxDef_9115 p n s k)
    (hS : complexExpSumDef_7 n κ) (hW : matrixZmodComplexDef_7 ρ) (τ : ℍ) :
    aux_sym_9481 ρ (-1) (aux_sym_5297 κ τ) = aux_sym_5297 κ τ := by
  have hk : Even k := by
    rcases hT.2.2 with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> decide
  funext x
  have h := (hMod p n s k κ ρ h_step_41701 hT hS hW).1 (-1) τ x
  have hη : ModularForm.eta τ ^ s ≠ 0 := pow_ne_zero _ (ModularForm.eta_ne_zero τ.2)
  have hl : ((fun τ ↦ aux_sym_4133 κ s τ x) ∣[(k : ℤ)] (-1 : SL(2, ℤ))) τ = aux_sym_4133 κ s τ x := by
    have hd : denom (SpecialLinearGroup.toGL (-1 : SL(2, ℤ))) (τ : ℂ) = -1 := by
      simp [denom, SpecialLinearGroup.toGL]
    have hz : (-1 : ℂ) ^ (-(k : ℤ)) = 1 := by
      rw [_root_.zpow_neg, zpow_natCast, hk.neg_one_pow, inv_one]
    rw [ModularForm.SL_slash_apply, hd, ModularGroup.SL_neg_smul, one_smul, hz, mul_one]
  have hm : SpecialLinearGroup.map (Int.castRingHom (ZMod p)) (-1 : SL(2, ℤ)) = -1 := by
    ext i j; simp
  rw [hl, hm] at h
  have h' := eq_of_zmod_complex_lem_10 ρ (-1) (aux_sym_5297 κ τ) (ModularForm.eta τ ^ s) x
  have h'' : aux_sym_5297 κ τ x * ModularForm.eta τ ^ s =
      aux_sym_9481 ρ (-1) (aux_sym_5297 κ τ) x * ModularForm.eta τ ^ s := by
    rw [← h']; exact h
  exact (mul_right_cancel₀ hη h'').symm

end AuxNs4496

open AuxNs4496 in
theorem aux_lem_19679 : AuxNs4496 := by
  intro aux_sym_7634 h_step_54536 h_step_37224 hMod h_step_6216 F _ _ W p n s k _ κ ρ hΔ h_step_16030 hd hN hT hS hW
  have h_step_41701 := aux_le_lem_9276 h_step_16030
  have hp : p.Prime := Fact.out
  by_cases h_step_52772 : ∃ w : HeightOneSpectrum (𝓞 F), 1 < w.valuation F (aux_sym_4971 W)
  · obtain ⟨w, hw⟩ := h_step_52772
    by_cases aux_sym_6589 : w.valuation F (p : F) = 1
    · right
      obtain ⟨ι, -⟩ := aux_lem_131 (Classical.arbitrary (InfinitePlace F)).embedding
      obtain ⟨τ, μ, hτ, hM, -, -⟩ := hMod (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆))
        (ne_of_weierstrass_ring_hom_lem_2 W hΔ (ι.comp (algebraMap F _)))
      exact ⟨ι, τ, μ, hτ, hM, fun J aux_sym_5952 ↦ aux_sym_7634 p n s k κ ρ J F (ι.comp (algebraMap F _)) (aux_sym_4971 W) τ w
        h_step_16030 hT hS hW aux_sym_5952 (eq_of_weierstrass_ring_hom_lem_25 W hΔ (ι.comp (algebraMap F _)) τ μ hM) hw aux_sym_6589⟩
    · exact (of_weierstrass_finrank_lem h_step_54536 W w hΔ hp h_step_41701 hd hN hw aux_sym_6589).elim
  · push Not at h_step_52772
    by_cases h_step_41736 : ∀ σ : F →+* ℂ, log (max 1 ‖σ (aux_sym_4971 W)‖) ≤ 7 * log p ^ 20 + 100
    · exact Or.inl ((aux_sym_2116 h_step_52772 h_step_41736).trans (aux_le_lem_8521 (log_le_lem_209 h_step_16030)))
    · right
      push Not at h_step_41736
      obtain ⟨σ, hσ⟩ := h_step_41736
      obtain ⟨ι, hι⟩ := aux_lem_131 σ
      obtain ⟨τ, μ, hτ, hM, -, aux_sym_5417⟩ := hMod (σ W.c₄) (σ W.c₆) (ne_of_weierstrass_ring_hom_lem_2 W hΔ σ)
      rw [← of_weierstrass_ring_hom_lem_2] at aux_sym_5417
      have aux_sym_6739 : log p ^ 20 ≤ τ.im := by linarith
      refine ⟨ι, τ, μ, hτ, by rw [hι, hι]; exact hM, fun J aux_sym_5952 ↦ ?_⟩
      exact h_step_37224 p n κ ρ J τ h_step_16030 hT.1 hS hW (eq_of_matrix_zmod_lem_68 ρ) (eq_of_matrix_zmod_lem_7 h_step_6216 h_step_41701 hT hS hW τ)
        aux_sym_5952 hτ aux_sym_6739

end aux_sym_5167.AuxNs105.aux_sym_66
