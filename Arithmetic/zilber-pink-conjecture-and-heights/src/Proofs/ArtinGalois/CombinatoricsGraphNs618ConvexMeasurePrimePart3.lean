module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ZmodExists30
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureMemPart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisPrimePart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ShapesSwap
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasurePrime

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_prop_of_prime_lem_4 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S G Θ B e : ℝ} {n h q q₁ : ℕ} [NeZero q] [NeZero q₁]
    {β : L ≃ₐ[ℚ] L}
    (hreg : w.ConvexMeasureNs2052 ω S G) (hh : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4)) (hΘ : 1 ≤ Θ) (h_eq_hyp_5222 : Θ ≤ S)
    (hq₁ : q₁ = q * ⌈S ^ 20⌉₊ ^ (2 * h)) (h_eq_hyp_5914 : w.ArtinGaloisNs1154 ω S n fun _ : Fin (2 ^ h) => q)
    (h_step_hyp_45774 : w.ArtinGaloisNs1154 ω S n fun _ : Unit => q₁) {a : Nat.Primes → ℕ → ℝ → ℝ≥0}
    (ha : ∀ P ∈ ω.S, ConvexMeasureNs1910 n (a P)) (h_mem_hyp_3554 : ∀ P ∈ ω.S, ∀ m μ, (a P m μ : ℝ) ≤ Θ)
    (hB : B + h * S ^ 46 ≤ G) (he : (2 : ℝ) ^ h * (e + 3 * h / S) ≤ 1)
    (h_mem_hyp_342 : w.ConvexMeasureNs74 ω S n (fun P (_ : Unit) => a P) β (fun _ => q₁) B e) :
    w.ConvexMeasureNs74 ω S n (fun P (α : Fin (2 ^ h)) m μ => min 1 (Real.toNNReal ((2 : ℝ) ^ h * a P m μ / Θ - α))) β
      (fun _ => q) ((2 : ℝ) ^ h / Θ * (B + h * S ^ 46)) ((2 : ℝ) ^ h / Θ * (e + 3 * h / S) + 1 / S) := by
  have hS : (100 : ℝ) ≤ S := hreg.1.1
  have hS0 : (0 : ℝ) < S := by linarith
  have h_le_hyp_6660 : (0 : ℝ) ≤ Θ := by linarith
  have hω : w.ArtinGaloisNs846 ω := hreg.2.1
  have h_step_hyp_6958 : 2 * (2 : ℝ) ^ h ≤ S := by
    set u := S ^ ((1 : ℝ) / 4) with hu
    have hu0 : 0 ≤ u := Real.rpow_nonneg hS0.le _
    have h_lt_hyp_562 : u ^ 4 = S := by
      rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hS0.le]
      norm_num
    have hu2 : 2 ≤ u := by
      by_contra hc'
      have hc : u < 2 := lt_of_not_ge hc'
      have := pow_lt_pow_left₀ hc hu0 (by norm_num : (4 : ℕ) ≠ 0)
      norm_num at this
      linarith
    have hu3 : (8 : ℝ) ≤ u ^ 3 := by
      have := pow_le_pow_left₀ (by norm_num) hu2 3
      norm_num at this
      linarith
    have : 2 * u ≤ u ^ 4 := by nlinarith
    linarith
  have h_le_hyp_14602 : (0 : ℝ) ≤ S ^ 30 := by positivity
  have he1 : e + 3 * h / S ≤ 1 := by
    rcases le_or_gt (e + 3 * h / S) 0 with hx | hx
    · linarith
    · have : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
      nlinarith
  have h_eq_hyp_6446 : (3 * h : ℝ) * S ^ 30 ≤ h * S ^ 46 := by
    have h_le_hyp_14428 : 3 * S ^ 30 ≤ S ^ 46 := by
      have h_norm_lt_hyp_22 : S ≤ S ^ 16 := le_self_pow₀ (by linarith) (by norm_num)
      have : S ^ 46 = S ^ 30 * S ^ 16 := by ring
      rw [this]
      nlinarith
    have : (0 : ℝ) ≤ h := Nat.cast_nonneg _
    nlinarith
  set c0 : ℕ := ⌈S ^ 20⌉₊ with hc0
  have h_le_hyp_6530 : S ^ 20 ≤ c0 := Nat.le_ceil _
  have h_le_hyp_5660 : 0 < c0 := Nat.ceil_pos.2 (by positivity)
  have h_mem_hyp_2086 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h_step_hyp_48448 : ∀ k, NeZero (q * c0 ^ k) := fun k => ⟨(Nat.mul_pos h_mem_hyp_2086 (pow_pos h_le_hyp_5660 k)).ne'⟩
  have h_step_hyp_18252 : w.ArtinGaloisNs1154 ω S n fun _ : Unit => q := fun _ => h_eq_hyp_5914 ⟨0, by positivity⟩
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_le_hyp_6672 : ∀ k ≤ 2 * h, w.ArtinGaloisNs1154 ω S n fun _ : Unit => q * c0 ^ k := fun k hk _ => by
    have hlo : q ≤ q * c0 ^ k := Nat.le_mul_of_pos_right _ (pow_pos h_le_hyp_5660 k)
    have hhi : q * c0 ^ k ≤ q₁ := hq₁ ▸ Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h_le_hyp_5660 hk)
    refine ⟨(mul_le_mul_of_nonneg_left (Real.log_le_log (by exact_mod_cast h_mem_hyp_2086.trans_le hlo)
      (by exact_mod_cast hhi)) core_arithmetic_exists_lem_828).trans (h_step_hyp_45774 ()).1, fun P hP => ((h_step_hyp_18252 ()).2 P hP).trans ?_⟩
    exact_mod_cast hlo
  have h_step_hyp_34326 : ∀ k, ((q * c0 ^ k : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (k + 1) : ℕ) : ℝ) := fun k => by
    push_cast
    have : (0 : ℝ) ≤ q * c0 ^ k := by positivity
    calc (q : ℝ) * c0 ^ k * S ^ 20 ≤ q * c0 ^ k * c0 := mul_le_mul_of_nonneg_left h_le_hyp_6530 this
      _ = q * c0 ^ (k + 1) := by ring
  have h_log_hyp_70 : Real.log q ≤ S := by
    have h1 : (1 : ℝ) ≤ Fintype.card w.D := by exact_mod_cast w.card_le_lem_8
    have h0 : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast h_mem_hyp_2086)
    nlinarith [(h_step_hyp_18252 ()).1]
  have h_le_hyp_10786 : ∀ P ∈ ω.S, (n : ℝ) * Real.log ((P : ℕ) : ℝ) ≤ S := fun P hP => by
    have h1 := (h_step_hyp_18252 ()).2 P hP
    have hP0 : (0 : ℝ) < ((P : ℕ) : ℝ) ^ n := by
      have : (0 : ℝ) < ((P : ℕ) : ℝ) := by exact_mod_cast P.2.pos
      positivity
    have h_le_hyp_4048 : (1 : ℝ) ≤ S ^ 20 := one_le_pow₀ (by linarith)
    have : ((P : ℕ) : ℝ) ^ n ≤ q := by nlinarith
    calc (n : ℝ) * Real.log ((P : ℕ) : ℝ) = Real.log (((P : ℕ) : ℝ) ^ n) := by rw [Real.log_pow]
      _ ≤ Real.log q := Real.log_le_log hP0 this
      _ ≤ S := h_log_hyp_70
  have card_le_lem_1152 : ∀ r, r ≤ h → w.ConvexMeasureNs74 ω S n (fun P (j : Fin (2 ^ r)) m μ => card_le_lem_910 (Θ.toNNReal / 2 ^ r) j (a P m μ))
      β (fun _ => q * c0 ^ (2 * (h - r))) (B + 3 * r * S ^ 30) (e + 3 * r / S) := by
    intro r
    induction r with
    | zero =>
      intro _
      have e0 : Unit ≃ Fin (2 ^ 0) := ⟨fun _ => ⟨0, by norm_num⟩, fun _ => (), fun _ => rfl, fun k =>
        Fin.ext (by have := k.2; simp only [pow_zero, Nat.lt_one_iff] at this; simp [this])⟩
      have h_eq_hyp_506 : ConvexMeasureShapesNs ω S n fun P (_ : Unit) => a P :=
        ⟨fun P hP => ⟨fun _ => ha P hP, fun _ m μ => (h_mem_hyp_3554 P hP m μ).trans h_eq_hyp_5222⟩, by simp; linarith, h_le_hyp_10786⟩
      have h0 := ConvexMeasureNs618.convex_measure_prop_of_prime_lem_52 e0 (q := fun _ => q * c0 ^ (2 * (h - 0))) (p := fun _ => q₁)
        (fun _ => by simp [hq₁]) h_eq_hyp_506 (a' := fun P (j : Fin (2 ^ 0)) m μ => card_le_lem_910 (Θ.toNNReal / 2 ^ 0) j (a P m μ))
        (fun P hP _ => by
          funext m μ
          have hx : a P m μ ≤ Θ.toNNReal := by
            rw [Real.le_toNNReal_iff_coe_le h_le_hyp_6660]
            exact h_mem_hyp_3554 P hP m μ
          have hj : ((e0 () : Fin (2 ^ 0)) : ℕ) = 0 := by
            have := (e0 ()).2
            simp only [pow_zero, Nat.lt_one_iff] at this
            exact this
          simp only [hj, card_le_lem_910, pow_zero, div_one, Nat.cast_zero, zero_mul, tsub_zero]
          exact (min_eq_right hx).symm) h_mem_hyp_342
      exact h0.mono (by simp) (by simp)
    | succ r ih =>
      intro hr1
      have ih' := ih (by omega)
      have polynomial_rings_eq_lem_2624 : Θ.toNNReal / 2 ^ r = 2 * (Θ.toNNReal / 2 ^ (r + 1)) := by
        apply NNReal.eq
        push_cast
        ring
      rw [polynomial_rings_eq_lem_2624] at ih'
      have h_mem_hyp_936 : (r : ℝ) + 1 ≤ h := by exact_mod_cast hr1
      have ht : 2 * ((Θ.toNNReal / 2 ^ (r + 1) : ℝ≥0) : ℝ) ≤ S := by
        have h1 : 2 * ((Θ.toNNReal / 2 ^ (r + 1) : ℝ≥0) : ℝ) = Θ / 2 ^ r := by
          rw [NNReal.coe_div, Real.coe_toNNReal _ h_le_hyp_6660]
          push_cast
          ring
        rw [h1]
        exact (div_le_self h_le_hyp_6660 (one_le_pow₀ (by norm_num))).trans h_eq_hyp_5222
      have hr : 2 * (2 : ℝ) ^ (r + 1) ≤ S := by
        have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hr1
        linarith
      have e1 : 2 * (h - r) = (2 * (h - r) - 1) + 1 := by omega
      have e2 : 2 * (h - r) - 1 = 2 * (h - (r + 1)) + 1 := by omega
      have matrix_linear_le_lem_662 : ((q * c0 ^ (2 * (h - r) - 1) : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (2 * (h - r)) : ℕ) : ℝ) := by
        have := h_step_hyp_34326 (2 * (h - r) - 1)
        rwa [← e1] at this
      have h12 : ((q * c0 ^ (2 * (h - (r + 1))) : ℕ) : ℝ) * S ^ 20 ≤ ((q * c0 ^ (2 * (h - r) - 1) : ℕ) : ℝ) := by
        have := h_step_hyp_34326 (2 * (h - (r + 1)))
        rwa [← e2] at this
      have hB' : B + 3 * r * S ^ 30 + 2 * S ^ 30 ≤ G := by
        nlinarith [mul_le_mul_of_nonneg_right h_mem_hyp_936 h_le_hyp_14602]
      have matrix_linear_eq_zero_lem_1192 : e + 3 * r / S + 2 / S ≤ 1 := by
        have h1 : (3 * (r : ℝ) + 2) / S ≤ 3 * h / S := by
          gcongr
          linarith
        have h2 : e + 3 * r / S + 2 / S = e + (3 * r + 2) / S := by ring
        linarith
      have h_eq_hyp_7540 := CombinatoricsGraphNs232.ConvexMeasureNs74.convex_measure_prop_of_log_prime_lem_2 hreg ha h_le_hyp_10786 ht hr (Q₀ := q * c0 ^ (2 * (h - r)))
        (Q₁ := q * c0 ^ (2 * (h - r) - 1)) (Q₂ := q * c0 ^ (2 * (h - (r + 1)))) (h_le_hyp_6672 _ (by omega))
        (h_le_hyp_6672 _ (by omega)) (h_le_hyp_6672 _ (by omega)) matrix_linear_le_lem_662 h12 hB' matrix_linear_eq_zero_lem_1192 ih'
      refine h_eq_hyp_7540.mono ?_ ?_
      · push_cast
        linarith
      · push_cast
        have : 3 * ((r : ℝ) + 1) / S = 3 * r / S + 3 / S := by ring
        linarith
  have hH : w.ConvexMeasureNs74 ω S n (fun P (j : Fin (2 ^ h)) m μ => card_le_lem_910 (Θ.toNNReal / 2 ^ h) j (a P m μ)) β (fun _ => q)
      (B + 3 * h * S ^ 30) (e + 3 * h / S) := (card_le_lem_1152 h le_rfl).artin_galois_prop_of_prime_lem_48 (by funext; simp)
  have h_eq_hyp_4984 : 0 < Θ := by linarith
  set c : ℝ≥0 := ((2 : ℝ) ^ h / Θ).toNNReal with h_step_hyp_53444
  have hc : (c : ℝ) = 2 ^ h / Θ := Real.coe_toNNReal _ (by positivity)
  have hcle : (c : ℝ) ≤ 2 ^ h := by
    rw [hc]
    exact div_le_self (by positivity) hΘ
  have h_step_hyp_4584 : ConvexMeasureShapesNs ω S n fun P (j : Fin (2 ^ h)) m μ => card_le_lem_910 (Θ.toNNReal / 2 ^ h) j (a P m μ) := by
    refine ⟨fun P hP => ⟨fun j => (ha P hP).card_le_lem_910 _ _, fun j m μ => ?_⟩, ?_, h_le_hyp_10786⟩
    · have h1 : ((card_le_lem_910 (Θ.toNNReal / 2 ^ h) j (a P m μ) : ℝ≥0) : ℝ) ≤ ((Θ.toNNReal / 2 ^ h : ℝ≥0) : ℝ) :=
        NNReal.coe_le_coe.2 (convex_measure_le_lem_1480 _ _ _)
      have h2 : ((Θ.toNNReal / 2 ^ h : ℝ≥0) : ℝ) ≤ Θ := by
        rw [NNReal.coe_div, Real.coe_toNNReal _ h_le_hyp_6660]
        push_cast
        exact div_le_self h_le_hyp_6660 (one_le_pow₀ (by norm_num))
      linarith
    · simp only [Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      linarith
  have h_lt_hyp_1386 : ConvexMeasureShapesNs ω S n (c • fun P (j : Fin (2 ^ h)) m μ => card_le_lem_910 (Θ.toNNReal / 2 ^ h) j (a P m μ)) := by
    refine ⟨fun P hP => ⟨fun j => ((ha P hP).card_le_lem_910 _ _).sum_mem_lem_8 c, fun j m μ => ?_⟩, h_step_hyp_4584.2.1, h_le_hyp_10786⟩
    show ((c * card_le_lem_910 (Θ.toNNReal / 2 ^ h) j (a P m μ) : ℝ≥0) : ℝ) ≤ S
    rw [h_step_hyp_53444, convex_measure_eq_lem_3592 h_eq_hyp_4984]
    have : ((min 1 (Real.toNNReal ((2 : ℝ) ^ h * a P m μ / Θ - (j : ℕ))) : ℝ≥0) : ℝ) ≤ 1 := by
      exact_mod_cast min_le_left _ _
    linarith
  have hce : (c : ℝ) * (e + 3 * h / S) ≤ 1 := by
    rw [hc]
    rcases le_or_gt (e + 3 * h / S) 0 with hx | hx
    · have : (0 : ℝ) ≤ 2 ^ h / Θ := by positivity
      nlinarith
    · have : (2 : ℝ) ^ h / Θ ≤ 2 ^ h := div_le_self (by positivity) hΘ
      nlinarith
  have hfin : w.ConvexMeasureNs74 ω S n (c • fun P (j : Fin (2 ^ h)) m μ => card_le_lem_910 (Θ.toNNReal / 2 ^ h) j (a P m μ)) β
      (fun _ => q) (c * (B + 3 * h * S ^ 30)) (c * (e + 3 * h / S) + 1 / S) := by
    intro X hX
    exact (hH X hX).smul hreg (artin_galois_prop_lem_3100 w (by linarith) hω h_step_hyp_4584 h_eq_hyp_5914 hX) (by linarith)
      (artin_galois_prop_lem_3100 w (by linarith) hω h_lt_hyp_1386 h_eq_hyp_5914 hX) (by linarith) he1 hce
  refine (hfin.artin_galois_prop_of_prime_lem_44 fun P _ => ?_).mono ?_ ?_
  · funext j m μ
    simp only [Pi.smul_apply, smul_eq_mul]
    exact convex_measure_eq_lem_3592 h_eq_hyp_4984 h j (a P m μ)
  · rw [hc]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  · rw [hc]

end AnalyticZeroFree.Field.Quantitative
