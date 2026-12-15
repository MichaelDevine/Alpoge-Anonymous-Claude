module

public import Proofs.ArtinGalois.ArtinGaloisNs38DataZmodZmod186
public import Proofs.ArtinGalois.QuantitativeFamilyConvexMeasureNs2052
public import Proofs.ArtinGalois.ArtinGaloisNs1290GaloisPrimeEq
public import Proofs.ArtinGalois.ArtinGaloisNs1290ArtinGaloisPrime

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField

noncomputable section

namespace ArtinDedekindLSeries.ArtinGaloisNs38

open AnalyticZeroFree AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

set_option maxHeartbeats 800000 in
open Classical in
theorem ArtinGaloisNs3200.artin_galois_prop_of_card_lem_44 {w : CombinatoricsGraphNs232 L} {ω : ConvexMeasureNs10} {S G Θ B e : ℝ} {n g : ℕ} (hreg : w.ConvexMeasureNs2052 ω S G)
    (hg : (2 : ℝ) ^ g ≤ S ^ ((1 : ℝ) / 4)) (hΘ : 1 ≤ Θ) (h_eq_hyp_5222 : Θ ≤ S) {σ : Type} [Fintype σ]
    (h_step_hyp_31686 : (2 : ℝ) ^ (g + 1) * Fintype.card (σ × (L ≃ₐ[ℚ] L)) ≤ S)
    {q q₁ : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (q₁ α)] (hq₁ : ∀ α, q₁ α = q α * ⌈S ^ 20⌉₊ ^ (2 * g))
    (h_eq_hyp_5914 : w.ArtinGaloisNs1154 ω S n fun i : σ × Fin (2 ^ g) => q i.1) (h_step_hyp_45774 : w.ArtinGaloisNs1154 ω S n q₁)
    (h_eq_hyp_6070 : ∀ α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ q α)
    {a : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} (ha : ConvexMeasureShapesNs ω S n a)
    (h_mem_hyp_3554 : ∀ P ∈ ω.S, ∀ i m μ, (a P i m μ : ℝ) ≤ Θ) {c₀ : ℝ≥0} (hc₀ : 0 < c₀) (h_le_hyp_5606 : c₀ ≤ 1)
    (hB : B + g * S ^ 46 ≤ G) (he : (2 : ℝ) ^ g * (e + 3 * g / S) ≤ 1)
    (h : ArtinGaloisNs3200 w ω S n (fun P i => c₀ • a P i) q₁ B e) :
    ArtinGaloisNs3200 w ω S n (fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
        c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - i.1.2)))
      (fun i => q i.1) ((2 : ℝ) ^ g / Θ * (B + g * S ^ 46)) ((2 : ℝ) ^ g / Θ * (e + 3 * g / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have h_eq_hyp_4984 : (0 : ℝ) < Θ := by linarith
  have h_le_hyp_14602 : (0 : ℝ) ≤ S ^ 30 := by positivity
  have h_le_hyp_10350 : (0 : ℝ) ≤ c₀ := c₀.2
  have h_le_hyp_5498 : (c₀ : ℝ) ≤ 1 := h_le_hyp_5606
  set h_card_hyp_20 : ℝ := (Fintype.card (σ × (L ≃ₐ[ℚ] L)) : ℝ) with h_eq_hyp_352
  have h_le_hyp_5414 : 0 ≤ h_card_hyp_20 := Nat.cast_nonneg _
  have h_step_hyp_46952 : ∀ r : ℕ, (Fintype.card ((σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) : ℝ) = 2 ^ r * h_card_hyp_20 := fun r => by
    rw [h_eq_hyp_352]
    simp only [Fintype.card_prod, Fintype.card_fin]
    push_cast
    ring
  have h_step_hyp_2866 : (2 : ℝ) ^ g ≤ S := by
    refine hg.trans ?_
    have := Real.rpow_le_rpow_of_exponent_le hS1 (by norm_num : (1 : ℝ) / 4 ≤ 1)
    rwa [Real.rpow_one] at this
  have he1 : e + 3 * g / S ≤ 1 := by
    rcases le_or_gt (e + 3 * g / S) 0 with hx | hx
    · linarith
    · have : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
      nlinarith
  have h3g : (3 * g : ℝ) * S ^ 30 ≤ g * S ^ 46 := by
    have h_le_hyp_14428 : 3 * S ^ 30 ≤ S ^ 46 := by
      have h_norm_lt_hyp_22 : S ≤ S ^ 16 := le_self_pow₀ hS1 (by norm_num)
      have : S ^ 46 = S ^ 30 * S ^ 16 := by ring
      rw [this]
      nlinarith
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    nlinarith
  obtain ⟨c0, hc0⟩ : ∃ c : ℕ, c = ⌈S ^ 20⌉₊ := ⟨_, rfl⟩
  have h_le_hyp_6530 : S ^ 20 ≤ c0 := hc0 ▸ Nat.le_ceil _
  have h_le_hyp_5660 : 0 < c0 := hc0 ▸ Nat.ceil_pos.2 (by positivity)
  have h_mem_hyp_2086 : ∀ α, 0 < q α := fun α => Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_step_hyp_48448 : ∀ k α, NeZero (q α * c0 ^ k) := fun k α => ⟨(Nat.mul_pos (h_mem_hyp_2086 α) (pow_pos h_le_hyp_5660 k)).ne'⟩
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_le_hyp_7970 : ∀ k ≤ 2 * g, w.ArtinGaloisNs1154 ω S n fun α => q α * c0 ^ k := fun k hk α => by
    have hlo : q α ≤ q α * c0 ^ k := Nat.le_mul_of_pos_right _ (pow_pos h_le_hyp_5660 k)
    have hhi : q α * c0 ^ k ≤ q₁ α := by
      rw [hq₁ α, ← hc0]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_hyp_5660 hk)
    refine ⟨(mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast (h_mem_hyp_2086 α).trans_le hlo)
      (by exact_mod_cast hhi)) core_arithmetic_exists_lem_828).trans (h_step_hyp_45774 α).1, fun P hP => ((h_eq_hyp_5914 (α, ⟨0, by positivity⟩)).2 P hP).trans ?_⟩
    exact_mod_cast hlo
  have h_abs_hyp_38 : ∀ k α, ((q α * c0 ^ k : ℕ) : ℝ) * S ^ 20 ≤ ((q α * c0 ^ (k + 1) : ℕ) : ℝ) := fun k α => by
    push_cast
    have : (0 : ℝ) ≤ q α * c0 ^ k := by positivity
    calc (q α : ℝ) * c0 ^ k * S ^ 20 ≤ q α * c0 ^ k * c0 := mul_le_mul_of_nonneg_left h_le_hyp_6530 this
      _ = q α * c0 ^ (k + 1) := by ring
  have h_mem_hyp_2300 : ∀ k α, ∀ P ∈ ω.S, (Fintype.card w.D : ℝ) * (P : ℝ) ^ n * S ^ 20 ≤ ((q α * c0 ^ k : ℕ) : ℝ) :=
    fun k α P hP => (h_eq_hyp_6070 α P hP).trans (by exact_mod_cast Nat.le_mul_of_pos_right _ (pow_pos h_le_hyp_5660 k))
  set A : Nat.Primes → σ × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0 := fun P i => c₀ • a P i with h_step_hyp_60346
  set T : ℝ≥0 := c₀ * Θ.toNNReal with hT
  have h_exp_le_hyp_2 : (T : ℝ) ≤ Θ := by
    rw [hT, NNReal.coe_mul, Real.coe_toNNReal _ h_le_hyp_6660]
    nlinarith
  have hA : ConvexMeasureShapesNs ω S n A := by
    refine ⟨fun P hP => ⟨fun i => ((ha.1 P hP).1 i).sum_mem_lem_8 c₀, fun i m μ => ?_⟩, ha.2.1, ha.2.2⟩
    have h1 := (ha.1 P hP).2 i m μ
    have h0 : (0 : ℝ) ≤ a P i m μ := (a P i m μ).2
    show ((c₀ * a P i m μ : ℝ≥0) : ℝ) ≤ S
    push_cast
    nlinarith
  have h_le_hyp_1160 : ∀ P ∈ ω.S, ∀ i m μ, A P i m μ ≤ T := fun P hP i m μ => by
    have : a P i m μ ≤ Θ.toNNReal := by
      rw [Real.le_toNNReal_iff_coe_le h_le_hyp_6660]
      exact h_mem_hyp_3554 P hP i m μ
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have card_le_lem_1152 : ∀ r, r ≤ g → ArtinGaloisNs3200 w ω S n (fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
      card_le_lem_910 (T / 2 ^ r) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => q i.1 * c0 ^ (2 * (g - r)))
      (B + 3 * r * S ^ 30) (e + 3 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      let e0 : σ ≃ σ × Fin (2 ^ 0) := ⟨fun α => (α, ⟨0, by norm_num⟩), Prod.fst, fun _ => rfl, fun x =>
        Prod.ext rfl (Fin.ext (by have := x.2.2; simp only [pow_zero, Nat.lt_one_iff] at this; simp))⟩
      have h0 : ArtinGaloisNs3200 w ω S n A (fun α => q (e0 α).1 * c0 ^ (2 * (g - 0))) B e :=
        ArtinGaloisNs1290.artin_galois_prop_of_prime_lem_50 h fun α => by simp [e0, hq₁, hc0]
      have h1 := ArtinGaloisNs1290.artin_galois_eq_of_prime_lem_46 hA e0 (q' := fun i => q i.1 * c0 ^ (2 * (g - 0))) h0
      refine ArtinGaloisNs1290.artin_galois_prop_of_prime_lem_56 (ArtinGaloisNs1290.artin_galois_prop_of_prime_lem_72 h1 fun P hP => ?_) (by simp) (by simp)
      funext ⟨⟨α, k⟩, τ⟩ m μ
      have hk : (k : ℕ) = 0 := by
        have := k.2
        simp only [pow_zero, Nat.lt_one_iff] at this
        exact this
      show A P (α, τ) m μ = card_le_lem_910 (T / 2 ^ 0) (k : ℕ) (A P (α, τ) m μ)
      simp only [card_le_lem_910, hk, pow_zero, div_one, Nat.cast_zero, zero_mul, tsub_zero]
      exact (min_eq_right (h_le_hyp_1160 P hP _ m μ)).symm
    | succ r ih =>
      intro hr1
      have polynomial_rings_eq_lem_2624 : T / 2 ^ r = 2 * (T / 2 ^ (r + 1)) := by
        apply NNReal.eq
        push_cast
        ring
      have ih' := ArtinGaloisNs1290.artin_galois_prop_of_prime_lem_72 (ih (by omega)) (b := fun P (i : (σ × Fin (2 ^ r)) × (L ≃ₐ[ℚ] L)) m μ =>
        card_le_lem_910 (2 * (T / 2 ^ (r + 1))) i.1.2 (A P (i.1.1, i.2) m μ)) fun P _ => by rw [polynomial_rings_eq_lem_2624]
      have h_mem_hyp_936 : (r : ℝ) + 1 ≤ g := by exact_mod_cast hr1
      have hs : 2 * ((T / 2 ^ (r + 1) : ℝ≥0) : ℝ) ≤ S := by
        have h1 : 2 * ((T / 2 ^ (r + 1) : ℝ≥0) : ℝ) = T / 2 ^ r := by
          push_cast
          ring
        rw [h1]
        have : (T : ℝ) / 2 ^ r ≤ T := div_le_self T.2 (one_le_pow₀ (by norm_num))
        linarith
      have hcard : (2 : ℝ) ^ (r + 2) * h_card_hyp_20 ≤ S := by
        have := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show r + 2 ≤ g + 1 by omega)) h_le_hyp_5414
        linarith
      have e1 : 2 * (g - r) = (2 * (g - r) - 1) + 1 := by omega
      have e2 : 2 * (g - r) - 1 = 2 * (g - (r + 1)) + 1 := by omega
      have hB' : B + 3 * r * S ^ 30 + S ^ 30 ≤ G := by
        have : (3 * r + 1 : ℝ) * S ^ 30 ≤ 3 * g * S ^ 30 := by
          apply mul_le_mul_of_nonneg_right _ h_le_hyp_14602
          linarith
        nlinarith
      have matrix_linear_eq_zero_lem_1192 : e + 3 * r / S + 1 / S ≤ 1 := by
        have h1 : (3 * (r : ℝ) + 1) / S ≤ 3 * g / S := by
          gcongr
          linarith
        have h2 : e + 3 * r / S + 1 / S = e + (3 * r + 1) / S := by ring
        linarith
      have h_eq_hyp_7540 := ArtinGaloisNs1290.artin_galois_prop_of_prime_card_lem hreg hA hs hcard (Q₀ := fun α => q α * c0 ^ (2 * (g - r)))
        (Q₁ := fun α => q α * c0 ^ (2 * (g - r) - 1)) (Q₂ := fun α => q α * c0 ^ (2 * (g - (r + 1))))
        (h_le_hyp_7970 _ (by omega)) (h_le_hyp_7970 _ (by omega)) (h_le_hyp_7970 _ (by omega))
        (fun α => by have := h_abs_hyp_38 (2 * (g - r) - 1) α; rwa [← e1] at this)
        (fun α => by have := h_abs_hyp_38 (2 * (g - (r + 1))) α; rwa [← e2] at this) (h_mem_hyp_2300 _) hB' matrix_linear_eq_zero_lem_1192 ih'
      refine ArtinGaloisNs1290.artin_galois_prop_of_prime_lem_56 h_eq_hyp_7540 ?_ ?_
      · push_cast
        linarith
      · push_cast
        have : 3 * ((r : ℝ) + 1) / S = 3 * r / S + 3 / S := by ring
        linarith
  have hH : ArtinGaloisNs3200 w ω S n (fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      card_le_lem_910 (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ)) (fun i => q i.1) (B + 3 * g * S ^ 30) (e + 3 * g / S) :=
    ArtinGaloisNs1290.artin_galois_prop_of_prime_lem_50 (card_le_lem_1152 g le_rfl) fun i => by simp
  set cc : ℝ≥0 := ((2 : ℝ) ^ g / Θ).toNNReal with h_step_hyp_51028
  have hcc : (cc : ℝ) = 2 ^ g / Θ := Real.coe_toNNReal _ (by positivity)
  have h_step_hyp_58692 : (cc : ℝ) ≤ 2 ^ g := by
    rw [hcc]
    exact div_le_self (by positivity) hΘ
  have coreArithmeticDef_2274 : ∀ (j : ℕ) (x : ℝ≥0), cc * card_le_lem_910 (T / 2 ^ g) j (c₀ * x) =
      c₀ * min 1 (Real.toNNReal ((2 : ℝ) ^ g * x / Θ - j)) := fun j x => by
    rw [hT, mul_div_assoc, ArtinGaloisNs1290.galois_prime_eq_lem, mul_left_comm, h_step_hyp_51028, convex_measure_eq_lem_3592 h_eq_hyp_4984 g j x]
  have h_eq_hyp_8072 : ConvexMeasureShapesNs ω S n fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      card_le_lem_910 (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).card_le_lem_910 _ _, fun i m μ => ?_⟩, ?_, hA.2.2⟩
    · have h1 := NNReal.coe_le_coe.2 (convex_measure_le_lem_1480 (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ))
      have h2 : ((T / 2 ^ g : ℝ≥0) : ℝ) ≤ T := by
        push_cast
        exact div_le_self T.2 (one_le_pow₀ (by norm_num))
      linarith
    · rw [h_step_hyp_46952]
      have h2 : (2 : ℝ) ^ (g + 1) * h_card_hyp_20 = 2 * (2 ^ g * h_card_hyp_20) := by ring
      have h0 : (0 : ℝ) ≤ 2 ^ g * h_card_hyp_20 := by positivity
      linarith
  have h_lt_hyp_1386 : ConvexMeasureShapesNs ω S n (cc • fun P (i : (σ × Fin (2 ^ g)) × (L ≃ₐ[ℚ] L)) m μ =>
      card_le_lem_910 (T / 2 ^ g) i.1.2 (A P (i.1.1, i.2) m μ)) := by
    refine ⟨fun P hP => ⟨fun i => ((hA.1 P hP).1 (i.1.1, i.2)).card_le_lem_910 _ _ |>.sum_mem_lem_8 cc, fun i m μ => ?_⟩,
      h_eq_hyp_8072.2.1, hA.2.2⟩
    show ((cc * card_le_lem_910 (T / 2 ^ g) i.1.2 (c₀ * a P (i.1.1, i.2) m μ) : ℝ≥0) : ℝ) ≤ S
    rw [coreArithmeticDef_2274]
    have h1 : ((min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - (i.1.2 : ℕ))) : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast min_le_left _ _
    have h0 : (0 : ℝ) ≤ ((min 1 (Real.toNNReal ((2 : ℝ) ^ g * a P (i.1.1, i.2) m μ / Θ - (i.1.2 : ℕ))) : ℝ≥0) : ℝ) :=
      NNReal.coe_nonneg _
    rw [NNReal.coe_mul]
    linarith [mul_le_of_le_one_left h0 h_le_hyp_5498]
  have hce : (cc : ℝ) * (e + 3 * g / S) ≤ 1 := by
    rw [hcc]
    rcases le_or_gt (e + 3 * g / S) 0 with hx | hx
    · have : (0 : ℝ) ≤ 2 ^ g / Θ := by positivity
      nlinarith
    · have : (2 : ℝ) ^ g / Θ ≤ 2 ^ g := div_le_self (by positivity) hΘ
      nlinarith
  have hfin := ArtinGaloisNs1290.artin_galois_prop_of_prime_card_lem_18 hreg h_eq_hyp_8072 (by linarith) h_lt_hyp_1386 (q := fun i : σ × Fin (2 ^ g) => q i.1) h_eq_hyp_5914
    (fun i => h_eq_hyp_6070 i.1) (by linarith) he1 hce hH
  refine ArtinGaloisNs1290.artin_galois_prop_of_prime_lem_56 (ArtinGaloisNs1290.artin_galois_prop_of_prime_lem_72 hfin fun P _ => ?_) ?_ ?_
  · funext i m μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact coreArithmeticDef_2274 _ _
  · rw [hcc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hcc]

end ArtinDedekindLSeries.ArtinGaloisNs38
