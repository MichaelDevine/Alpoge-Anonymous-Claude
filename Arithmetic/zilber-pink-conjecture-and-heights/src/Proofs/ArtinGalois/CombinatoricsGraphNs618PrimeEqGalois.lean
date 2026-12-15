module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs2920
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpSqrt
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExpPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasurePrimePart3
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogHeightLe
public import Proofs.ArtinGalois.CombinatoricsGraphNs618MonoPart2
public import Proofs.CoreArithmetic.AnalyticZeroFreeAbs2
public import Proofs.CoreArithmetic.ConvexMeasureNs2242CoreArithmeticLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart11

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.WittSubspaceNs8

private theorem prime_eq_of_galois_lem {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10)
    {S : ℝ} (hS : 0 ≤ S) (h : ℕ) (β : L ≃ₐ[ℚ] L) {q : ℕ} [NeZero q] (ℓ h₀ l : ℝ) (j : ℤ) {B e : ℝ}
    (hB : 0 ≤ B) (he : 0 ≤ e) :
    w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => convexMeasureDef_644 fun μ =>
      (absDef_2 (2 ^ h) α (IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)) (1 / 20)
        h₀ l j j μ)).toNNReal) β (fun _ => q) B e := by
  have h_eq_hyp_9734 : (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => convexMeasureDef_644 fun μ =>
      (absDef_2 (2 ^ h) α (IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)) (1 / 20)
        h₀ l j j μ)).toNNReal) = 0 := by
    funext P α n μ
    simp only [ConvexMeasureNs2242.convex_measure_eq_zero_lem_956, absDef_2, convexMeasureDef_644, mul_zero, zero_sub]
    split_ifs <;> simp
  rw [h_eq_hyp_9734]
  intro X _
  exact (w.artin_galois_prop_lem_682 ω hS 1 _).mono hB he

set_option maxHeartbeats 800000 in
theorem exp_prime_le_lem_2 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hP : IsLogExpSqrtExistsPred L) :
    ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (β : L ≃ₐ[ℚ] L) (g : CoreArithmeticNs2422) (Lp m h k Y q : ℕ) [NeZero q] (ℓ S G wd : ℝ)
      (j₁ j₂ : ℤ),
      w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd → ConvexMeasureNs1712 κ ω m ℓ S wd 1 q → 0 ≤ j₁ → j₁ ≤ j₂ →
      g.convexMeasureDef_266 Lp / 2 * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) ≤
        4 * ((m : ℝ) ^ 2 * wd) →
      w.ConvexMeasureNs74 ω S 1 (fun (_ : Nat.Primes) (α : Fin (2 ^ h)) => convexMeasureDef_644 fun μ =>
          (absDef_2 (2 ^ h) α (IsLogLtPred2 ((fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ))) (1 / 20)
            ((m : ℝ) ^ 40)⁻¹ (g.convexMeasureDef_266 Lp / 2) j₁ j₂ μ)).toNNReal) β (fun _ => q)
        ((2 : ℝ) ^ h * (Real.log q * (∫ μ, IsLogLtPred2 ((fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)))
            (1 / 20) ((m : ℝ) ^ 40)⁻¹ (g.convexMeasureDef_266 Lp / 2) j₁ j₂ μ) +
          g.convexMeasureDef_266 Lp / 2 * Real.exp (((j₂ : ℝ) + coreArithmeticDef_400 (1 / 20) ((m : ℝ) ^ 40)⁻¹) * ((m : ℝ) ^ 40)⁻¹) *
            (200 * ℓ) ^ κ))
        ((m : ℝ) ^ 30)⁻¹ := by
  obtain ⟨c, hc⟩ := log_exp_le_of_galois_lem L hP
  refine ⟨c + 50, by omega, ?_⟩
  intro w ω β g Lp m h k Y q _ ℓ S G wd j₁ j₂ h_step_hyp_21180 val_fld_6034 hj₁ hj₁₂ htop
  have hR := h_step_hyp_21180.1
  have hreg : w.ConvexMeasureNs2052 ω S G := h_step_hyp_21180.artin_galois_eq_lem_2404
  rcases hj₁₂.lt_or_eq with hlt | heq
  swap
  · subst heq
    have hj0 : 0 ≤ g.convexMeasureDef_266 Lp := by
      unfold CoreArithmeticNs2422.convexMeasureDef_266 CoreArithmeticNs2422.expDef_32
      have := g.val_fld_5168
      positivity
    have h_step_hyp_7750 : (0 : ℝ) ≤ 200 * ℓ := by linarith [hR.prop_fld_920]
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ Real.log q := Real.log_natCast_nonneg q
    refine prime_eq_of_galois_lem w ω (by linarith [hR.artin_galois_eq_lem_2404.1]) h β _ _ _ j₁ ?_ (by positivity)
    simp only [ConvexMeasureNs2242.convex_measure_eq_zero_lem_956, integral_zero, mul_zero, zero_add]
    positivity
  set h₀ : ℝ := ((m : ℝ) ^ 40)⁻¹ with hh₀
  set ρ : ℕ := coreArithmeticDef_400 (1 / 20) h₀ with hρ
  set j₀ : ℝ := g.convexMeasureDef_266 Lp with prop_fld_236
  set T : ℝ := 4 * ((m : ℝ) ^ 2 * wd) with hT
  set t : ℝ := j₀ / 2 * Real.exp (((j₂ : ℝ) + ρ) * h₀) with ht
  set φ : ℝ → ℝ := IsLogLtPred2 (fun x => (IsConvexMeasureLePred140 (200 * ℓ) (IsConvexMeasureLePred6 (1 / 20)) x : ℝ)) (1 / 20) h₀
    (j₀ / 2) j₁ j₂ with hφ
  have hm : (10 : ℝ) ^ 6 ≤ m := hR.m_ge
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) hm
  have hm0 : (0 : ℝ) < m := by linarith
  have h_lt_hyp_1540 : (0 : ℝ) < (m : ℝ) ^ 40 := by positivity
  have h_le_hyp_7228 : (m : ℝ) ^ 400 ≤ S := (pow_le_pow_right₀ hm1 (by omega)).trans hR.prop_fld_1016
  have hS : (100 : ℝ) ≤ S := hR.artin_galois_eq_lem_2404.1
  have hS1 : (1 : ℝ) ≤ S := by linarith
  have h_le_hyp_5492 : (m : ℝ) ≤ S := (le_self_pow₀ hm1 (by norm_num)).trans h_le_hyp_7228
  have hℓ : (200 : ℝ) ≤ ℓ := hR.prop_fld_920
  have val_fld_5668 : (1 : ℝ) ≤ 200 * ℓ := by linarith
  have h_log_supp_eq_hyp : (200 * ℓ) ^ c ≤ (m : ℝ) := (pow_le_pow_right₀ val_fld_5668 (by omega)).trans hR.prop_fld_428
  have h_mem_hyp_1648 : ℓ ≤ (m : ℝ) := by
    have := (le_self_pow₀ val_fld_5668 (by omega : c + 50 ≠ 0)).trans hR.prop_fld_428
    linarith
  have h_log_hyp_372 := hR.log_le_fld_66
  have h_log_le_hyp_546 : Real.log m ≤ ℓ := (Real.log_le_log hm0 h_le_hyp_5492).trans h_log_hyp_372
  have h_le_hyp_12746 : (h : ℝ) ≤ 10 * ℓ := ConvexMeasureNs2242.core_arithmetic_le_of_log_lem_26 hm0 (by linarith) hR.core_arithmetic_le_lem_2526 h_log_le_hyp_546
  have hpr : 1 ≤ g.expDef_32 Lp := by
    unfold CoreArithmeticNs2422.expDef_32
    exact Real.one_le_exp (by have := g.val_fld_6058; positivity)
  have h_le_hyp_11022 : (1 : ℝ) ≤ S ^ (c + 50) := one_le_pow₀ hS1
  have h_step_hyp_52842 : S ^ (c + 50) ≤ j₀ := by
    have h1 : S ^ (c + 50) ≤ (S * g.expDef_32 Lp) ^ (c + 50) :=
      pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_right (by linarith) hpr) _
    have h2 := hR.prop_fld_2196
    have h3 : g.β ≤ j₀ := by
      rw [prop_fld_236]; unfold CoreArithmeticNs2422.convexMeasureDef_266; exact le_mul_of_one_le_right g.val_fld_5168.le hpr
    linarith
  have h_lt_hyp_1508 : S ^ 50 ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
  have h_le_hyp_12660 : (100 : ℝ) ^ 50 ≤ S ^ 50 := pow_le_pow_left₀ (by norm_num) hS 50
  have h_le_hyp_10684 : 1 ≤ j₀ / 2 := by norm_num at h_le_hyp_12660; linarith
  have h_lt_hyp_480 : 0 < j₀ / 2 := by linarith
  have h_le_hyp_12790 : (0 : ℝ) ≤ j₂ := by exact_mod_cast hj₁.trans hj₁₂
  have h_exp_le_hyp_80 : 1 ≤ Real.exp (((j₂ : ℝ) + ρ) * h₀) :=
    Real.one_le_exp (by positivity)
  have matrix_linear_eq_lem_4026 : j₀ / 2 ≤ t := le_mul_of_one_le_right h_lt_hyp_480.le h_exp_le_hyp_80
  have matrix_linear_exists_lem_1318 : 0 ≤ t := by linarith
  have htS : S ^ 50 / 2 ≤ t := by linarith
  have htT : t ≤ T := htop
  have val_fld_6406 : 2 ≤ T := by norm_num at h_le_hyp_12660; linarith
  have h_step_hyp_47444 : T ^ 4 ≤ G := hR.prop_fld_36
  have h_log_height_hyp_12 : Real.log T ≤ ℓ := by
    have h1 : Real.log (T ^ 4) ≤ Real.log G := Real.log_le_log (by positivity) h_step_hyp_47444
    rw [Real.log_pow] at h1
    have h2 : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
    have := hR.log_le_fld_86
    push_cast at h1
    linarith
  have h_le_hyp_5556 : ((j₂ : ℝ) + ρ) * h₀ ≤ ℓ := by
    have h1 : Real.exp (((j₂ : ℝ) + ρ) * h₀) ≤ T :=
      calc Real.exp (((j₂ : ℝ) + ρ) * h₀) ≤ j₀ / 2 * Real.exp (((j₂ : ℝ) + ρ) * h₀) :=
            le_mul_of_one_le_left (Real.exp_pos _).le h_le_hyp_10684
        _ ≤ T := htT
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rw [Real.log_exp] at h2
    linarith
  have hD0 : (0 : ℝ) ≤ (((j₂ - j₁ : ℤ) : ℝ)) := by exact_mod_cast sub_nonneg.mpr hj₁₂
  have h_prod_le_hyp_10 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ ℓ * (m : ℝ) ^ 40 := by
    have h1 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ (j₂ : ℝ) + ρ := by
      push_cast
      have : (0 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
      have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
      linarith
    calc (((j₂ - j₁ : ℤ) : ℝ)) ≤ (j₂ : ℝ) + ρ := h1
      _ = ((j₂ : ℝ) + ρ) * h₀ * (m : ℝ) ^ 40 := by rw [hh₀, inv_mul_cancel_right₀ h_lt_hyp_1540.ne']
      _ ≤ ℓ * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right h_le_hyp_5556 h_lt_hyp_1540.le
  obtain ⟨P₀, hP₀⟩ : ω.S.Nonempty := by
    by_contra coeff_ne_zero_of_val_lem
    rw [Finset.not_nonempty_iff_eq_empty] at coeff_ne_zero_of_val_lem
    have := ω.artin_galois_eq_of_sum_lem_26
    rw [coeff_ne_zero_of_val_lem, Finset.sum_empty] at this
    norm_num at this
  have h_step_hyp_14172 := hR.thin
  have hTS : 1 ≤ T * S := one_le_mul_of_one_le_of_one_le (by linarith) hS1
  have h_step_hyp_8074 : S ^ (c + 50) ≤ (T * S) ^ (c + 50) :=
    pow_le_pow_left₀ (by linarith) (le_mul_of_one_le_left (by linarith) (by linarith)) _
  have h_le_hyp_6570 : (T * S) ^ (c + 50) ≤ (Y : ℝ) := hR.prop_fld_48
  have h_le_hyp_11368 : (1 : ℝ) ≤ Y := by linarith
  have h_step_hyp_49020 : ∀ P ∈ ω.S, (Y : ℝ) < P ∧ (P : ℝ) ≤ 2 * Y := by
    intro P hP
    obtain ⟨h1, h2⟩ := h_step_hyp_14172 P hP
    refine ⟨by exact_mod_cast h1, h2.trans ?_⟩
    have : (S ^ (c + 50))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h_le_hyp_11022
    calc (Y : ℝ) * (1 + (S ^ (c + 50))⁻¹) ≤ Y * (1 + 1) := by gcongr
      _ = 2 * Y := by ring
  have h_log_hyp_74 : Real.log Y ≤ ℓ :=
    (Real.log_le_log (by linarith) (h_step_hyp_49020 P₀ hP₀).1.le).trans (hR.log_le_fld_20 P₀ hP₀)
  obtain ⟨h_step_hyp_25968, h_log_hyp_70⟩ := val_fld_6034
  have h_le_hyp_11268 : (Y : ℝ) * (T * S) ^ (c + 50) ≤ q := by
    have := h_step_hyp_25968 P₀ hP₀
    rw [pow_one] at this
    exact (mul_le_mul_of_nonneg_right (h_step_hyp_49020 P₀ hP₀).1.le (by positivity)).trans this
  have polynomial_rings_eq_lem_774 : (1 : ℝ) ≤ q := (one_le_mul_of_one_le_of_one_le h_le_hyp_11368 (one_le_pow₀ hTS)).trans h_le_hyp_11268
  have h_log_le_hyp_608 : 0 ≤ Real.log q := Real.log_nonneg polynomial_rings_eq_lem_774
  have val_fld_1558 : 4 * S ^ 20 ≤ (T * S) ^ (c + 50) :=
    calc 4 * S ^ 20 ≤ S * S ^ 20 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = S ^ 21 := by ring
      _ ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
      _ ≤ (T * S) ^ (c + 50) := h_step_hyp_8074
  have h_eq_hyp_1520 : ∀ P ∈ ω.S, 4 * (P : ℝ) ^ 1 * S ^ 20 ≤ q := by
    intro P hP
    have h1 := h_step_hyp_25968 P hP
    have hP0 : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    rw [pow_one] at h1 ⊢
    calc 4 * (P : ℝ) * S ^ 20 = P * (4 * S ^ 20) := by ring
      _ ≤ P * (T * S) ^ (c + 50) := mul_le_mul_of_nonneg_left val_fld_1558 hP0
      _ ≤ q := h1
  obtain ⟨h_le_hyp_1816, D₁, h_le_hyp_13018, h_le_hyp_11480, h_step_hyp_57614⟩ := ConvexMeasureNs2242.log_le_lem_1362 (q := q) (h := h) polynomial_rings_eq_lem_774 hS1 (by linarith) h_log_hyp_372 h_le_hyp_12746
  set q₁ : ℕ := q * ⌈S ^ 20⌉₊ ^ (2 * h) with hq₁
  have : NeZero q₁ := ⟨by
    intro h0
    have : (q₁ : ℝ) = 0 := by exact_mod_cast h0
    linarith⟩
  set z : ℝ := Real.log q₁ with hz
  have h_step_hyp_21172 : 0 ≤ z := by rw [h_step_hyp_57614]; linarith
  have h_le_hyp_10010 : (m : ℝ) * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
    have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_mem_hyp_1648 2
    calc (m : ℝ) * ℓ ^ 2 ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_left this hm0.le
      _ = (m : ℝ) ^ 3 := by ring
  have hz2 : z ≤ 2 * (m : ℝ) ^ 3 := by
    rw [h_step_hyp_57614]
    have : 420 * ℓ ^ 2 ≤ (m : ℝ) ^ 3 := by
      have : ℓ ^ 2 ≤ (m : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) h_mem_hyp_1648 2
      calc 420 * ℓ ^ 2 ≤ 420 * (m : ℝ) ^ 2 := by linarith
        _ ≤ m * (m : ℝ) ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (m : ℝ) ^ 3 := by ring
    linarith
  have h_step_hyp_39642 : 2 * (m : ℝ) ^ 3 ≤ S := by
    calc 2 * (m : ℝ) ^ 3 ≤ m * (m : ℝ) ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = (m : ℝ) ^ 4 := by ring
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_le_hyp_7228
  have hd : (Fintype.card w.D : ℝ) ≤ m := (w.finrank_card_le_lem_22).trans (h_step_hyp_21180.2.2.trans h_mem_hyp_1648)
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have h_norm_lt_hyp_44 : (Fintype.card w.D : ℝ) * z ≤ S := by
    have h1 : (Fintype.card w.D : ℝ) * z ≤ m * (2 * (m : ℝ) ^ 3) :=
      mul_le_mul hd hz2 h_step_hyp_21172 hm0.le
    have h2 : (m : ℝ) * (2 * (m : ℝ) ^ 3) ≤ (m : ℝ) ^ 400 := by
      have h5 : (m : ℝ) * (2 * (m : ℝ) ^ 3) ≤ (m : ℝ) ^ 5 := by
        have : (2 : ℝ) * (m : ℝ) ^ 4 ≤ m * (m : ℝ) ^ 4 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        nlinarith [this]
      exact h5.trans (pow_le_pow_right₀ hm1 (by norm_num))
    linarith
  have h_diff_hyp_96 : (Fintype.card w.D : ℝ) * Real.log q ≤ S :=
    (mul_le_mul_of_nonneg_left h_log_hyp_70 core_arithmetic_exists_lem_828).trans h_step_hyp_21180.combinatorics_graph_le_lem_22
  have h_step_hyp_45774 : w.ArtinGaloisNs1154 ω S 1 (fun _ : Unit => q₁) := fun _ =>
    ⟨h_norm_lt_hyp_44, fun P hP => (h_eq_hyp_1520 P hP).trans h_le_hyp_1816⟩
  have h_eq_hyp_5914 : w.ArtinGaloisNs1154 ω S 1 (fun _ : Fin (2 ^ h) => q) := fun _ =>
    ⟨h_diff_hyp_96, h_eq_hyp_1520⟩
  obtain ⟨b, h_lt_hyp_1746, h_step_hyp_62124, h_le_hyp_6822, h_log_hyp_354⟩ := ConvexMeasureNs2242.log_le_lem_1604 h_le_hyp_11368 hS hℓ h_log_hyp_74 h_log_hyp_372
  have : NeZero b := ⟨h_lt_hyp_1746.ne'⟩
  have h_eq_hyp_462 : ∀ P ∈ ω.S, 8 * (P : ℝ) * S ^ 21 ≤ b := by
    intro P hP
    have h1 := (h_step_hyp_49020 P hP).2
    calc 8 * (P : ℝ) * S ^ 21 ≤ 8 * (2 * Y) * S ^ 21 := by gcongr
      _ = 16 * Y * S ^ 21 := by ring
      _ ≤ b := h_step_hyp_62124
  have h_le_hyp_1676 : b ≤ q₁ := by
    have h1 : (2 : ℝ) ^ 25 * S ^ 21 ≤ (T * S) ^ (c + 50) := by
      have h4 : (100 : ℝ) ^ 4 ≤ S ^ 4 := pow_le_pow_left₀ (by norm_num) hS 4
      calc (2 : ℝ) ^ 25 * S ^ 21 ≤ S ^ 4 * S ^ 21 :=
            mul_le_mul_of_nonneg_right (by norm_num at h4 ⊢; linarith) (by positivity)
        _ = S ^ 25 := by ring
        _ ≤ S ^ (c + 50) := pow_le_pow_right₀ hS1 (by omega)
        _ ≤ (T * S) ^ (c + 50) := h_step_hyp_8074
    have h2 : (b : ℝ) ≤ q₁ :=
      calc (b : ℝ) ≤ 2 ^ 25 * Y * S ^ 21 := h_le_hyp_6822
        _ = Y * (2 ^ 25 * S ^ 21) := by ring
        _ ≤ Y * (T * S) ^ (c + 50) := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ ≤ q := h_le_hyp_11268
        _ ≤ q₁ := h_le_hyp_1816
    exact_mod_cast h2
  have h_lt_hyp_782 : 0 < h₀ := by positivity
  have h_le_hyp_7508 : h₀ ≤ (1 / 20) ^ 2 / 100 := by
    calc h₀ ≤ ((10 : ℝ) ^ 6)⁻¹ := inv_anti₀ (by norm_num) (hm.trans (le_self_pow₀ hm1 (by norm_num)))
      _ ≤ (1 / 20) ^ 2 / 100 := by norm_num
  have h_finrank_le_hyp_28 : (200 * ℓ) ^ c ≤ S ^ ((1 : ℝ) / 4) := by
    apply ConvexMeasureNs2242.core_arithmetic_le_lem_2176 (by positivity)
    calc ((200 * ℓ) ^ c) ^ 4 ≤ (m : ℝ) ^ 4 := pow_le_pow_left₀ (by positivity) h_log_supp_eq_hyp 4
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_le_hyp_7228
  have h_mem_hyp_3828 : (((j₂ - j₁ : ℤ) : ℝ)) ≤ √S := by
    rw [Real.le_sqrt hD0 (by linarith)]
    have : ℓ * (m : ℝ) ^ 40 ≤ (m : ℝ) ^ 41 :=
      calc ℓ * (m : ℝ) ^ 40 ≤ m * (m : ℝ) ^ 40 := mul_le_mul_of_nonneg_right h_mem_hyp_1648 h_lt_hyp_1540.le
        _ = (m : ℝ) ^ 41 := by ring
    calc (((j₂ - j₁ : ℤ) : ℝ)) ^ 2 ≤ ((m : ℝ) ^ 41) ^ 2 := pow_le_pow_left₀ hD0 (h_prod_le_hyp_10.trans this) 2
      _ = (m : ℝ) ^ 82 := by ring
      _ ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
      _ ≤ S := h_le_hyp_7228
  have hSc : S ^ c ≤ j₀ / 2 * Real.exp (j₁ * h₀) := by
    have h1 : 1 ≤ Real.exp (j₁ * h₀) := Real.one_le_exp (by
      have : (0 : ℝ) ≤ j₁ := by exact_mod_cast hj₁
      positivity)
    have h2 : S ^ c * 2 ≤ S ^ (c + 50) := by
      rw [pow_add]
      have : (2 : ℝ) ≤ S ^ 50 := by norm_num at h_le_hyp_12660; linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    calc S ^ c ≤ j₀ / 2 := by linarith
      _ ≤ j₀ / 2 * Real.exp (j₁ * h₀) := le_mul_of_one_le_right h_lt_hyp_480.le h1
  have htY : t ^ c ≤ (Y : ℝ) :=
    (pow_le_pow_left₀ matrix_linear_exists_lem_1318 (htT.trans (le_mul_of_one_le_right (by linarith) hS1)) c).trans
      ((pow_le_pow_right₀ hTS (by omega)).trans h_le_hyp_6570)
  have h_le_hyp_7066 : t ^ 4 ≤ G := (pow_le_pow_left₀ matrix_linear_exists_lem_1318 htT 4).trans h_step_hyp_47444
  have h_eq_hyp_4898 : ω.ConvexMeasureNs78 (t ^ c) (Real.exp (200 * ℓ)) := by
    intro P hP
    refine ⟨htY.trans (h_step_hyp_49020 P hP).1.le, ?_⟩
    have h_lt_hyp_200 : (0 : ℝ) < P := by have := (h_step_hyp_49020 P hP).1; linarith
    rw [← Real.log_le_iff_le_exp h_lt_hyp_200]
    have := hR.log_le_fld_20 P hP
    linarith
  have h_step_hyp_23886 : w.ArtinGaloisNs718 ω Y (S ^ c)⁻¹ :=
    CombinatoricsGraphNs232.ArtinGaloisNs718.mono (w := w) (inv_anti₀ (by positivity) (pow_le_pow_right₀ hS1 (by omega))) h_step_hyp_21180.2.1
  have h_step_hyp_3496 : z ≤ S ^ ((1 : ℝ) / 4) := by
    apply ConvexMeasureNs2242.core_arithmetic_le_lem_2176 h_step_hyp_21172
    calc z ^ 4 ≤ (2 * (m : ℝ) ^ 3) ^ 4 := pow_le_pow_left₀ h_step_hyp_21172 hz2 4
      _ = 16 * (m : ℝ) ^ 12 := by ring
      _ ≤ (m : ℝ) ^ 400 := by
          have : (m : ℝ) ^ 16 ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
          have h_norm_lt_hyp_22 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hm 4
            norm_num at this ⊢; linarith
          have : (16 : ℝ) * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 16 :=
            calc (16 : ℝ) * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 12 :=
                  mul_le_mul_of_nonneg_right h_norm_lt_hyp_22 (by positivity)
              _ = (m : ℝ) ^ 16 := by ring
          linarith
      _ ≤ S := h_le_hyp_7228
  have h_le_hyp_14226 : w.artinGaloisDef_1328 ≤ 200 * ℓ := by linarith [h_step_hyp_21180.2.2]
  have h_eq_hyp_2162 := hc w ω β S G (200 * ℓ) (1 / 20) h₀ (j₀ / 2) z Y b q₁ j₁ j₂ hreg h_le_hyp_14226 (by linarith)
    (h_log_hyp_372.trans (by linarith)) (hR.log_le_fld_86.trans (by linarith)) h_finrank_le_hyp_28 (by norm_num) (by norm_num)
    (by rw [one_div_one_div]; linarith) h_lt_hyp_782 h_le_hyp_7508 hlt h_mem_hyp_3828 h_lt_hyp_480 hSc htY h_le_hyp_7066 h_eq_hyp_4898 h_step_hyp_23886 h_eq_hyp_462 h_log_hyp_354 h_step_hyp_45774 h_le_hyp_1676 le_rfl h_step_hyp_3496
  have hmem := ConvexMeasureNs2242.convex_measure_eq_of_measurable_lem_130 (β := j₀ / 2) val_fld_5668 h_lt_hyp_782 h_le_hyp_7508 j₁ j₂
  have hIS := ConvexMeasureNs2242.exp_integral_le_lem_4 val_fld_5668 h_lt_hyp_782 h_le_hyp_7508 h_lt_hyp_480 j₁ j₂
  obtain ⟨hst, h_step_hyp_32506⟩ := ConvexMeasureNs2242.convex_measure_le_lem_532 (β := j₀ / 2) val_fld_5668 h_lt_hyp_782 h_le_hyp_7508 j₁ j₂
  have h_sum_hyp_174 : ∀ P ∈ ω.S, ConvexMeasureNs1910 1 ((fun (_ : Nat.Primes) => convexMeasureDef_644 fun μ => (φ μ).toNNReal) P) :=
    fun _ _ => hst
  have hΘ : ∀ P ∈ ω.S, ∀ n μ, (((fun (_ : Nat.Primes) => convexMeasureDef_644 fun μ => (φ μ).toNNReal) P n μ : ℝ≥0) : ℝ) ≤ 1 :=
    fun _ _ => h_step_hyp_32506
  have hA : (2 : ℝ) ^ h ≤ S ^ ((1 : ℝ) / 4) := by
    apply ConvexMeasureNs2242.core_arithmetic_le_lem_2176 (by positivity)
    calc ((2 : ℝ) ^ h) ^ 4 ≤ (2 * (m : ℝ) ^ 6) ^ 4 := pow_le_pow_left₀ (by positivity) hR.core_arithmetic_le_lem_2526 4
      _ = 16 * (m : ℝ) ^ 24 := by ring
      _ ≤ (m : ℝ) ^ 400 := by
          have : (m : ℝ) ^ 28 ≤ (m : ℝ) ^ 400 := pow_le_pow_right₀ hm1 (by norm_num)
          have h_norm_lt_hyp_22 : (16 : ℝ) ≤ (m : ℝ) ^ 4 := by
            have := pow_le_pow_left₀ (by norm_num) hm 4
            norm_num at this ⊢; linarith
          have : (16 : ℝ) * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 28 :=
            calc (16 : ℝ) * (m : ℝ) ^ 24 ≤ (m : ℝ) ^ 4 * (m : ℝ) ^ 24 :=
                  mul_le_mul_of_nonneg_right h_norm_lt_hyp_22 (by positivity)
              _ = (m : ℝ) ^ 28 := by ring
          linarith
      _ ≤ S := h_le_hyp_7228
  have h_le_hyp_6862 : (0 : ℝ) ≤ (200 * ℓ) ^ c := by positivity
  have h_sum_hyp_8 := ConvexMeasureNs2242.core_arithmetic_le_lem_2406 (h := h) hm h_le_hyp_7228 h_mem_hyp_1648 h_le_hyp_6862 h_log_supp_eq_hyp hD0 h_prod_le_hyp_10 hR.core_arithmetic_le_lem_2526 h_le_hyp_12746
  have h_step_hyp_20460 : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm1)
  have h_mem_hyp_3180 : 0 ≤ 1 / S := by positivity
  have h_le_hyp_14222 := ConvexMeasureNs2242.core_arithmetic_le_lem_1274 (h := h) (Λ := (200 * ℓ) ^ c) hm h_le_hyp_5492 hS hR.artin_galois_eq_lem_2404.2.1 val_fld_6406 h_step_hyp_47444 hIS.1 hIS.2 htT h_step_hyp_21172 hz2 h_le_hyp_6862 h_log_supp_eq_hyp
    h_mem_hyp_1648 h_le_hyp_12746
  have h_eq_hyp_2028 := convex_measure_prop_of_prime_lem_4 w hreg hA le_rfl hS1 rfl h_eq_hyp_5914 h_step_hyp_45774 h_sum_hyp_174 hΘ h_le_hyp_14222
    (by rw [div_one] at h_sum_hyp_8; linarith) h_eq_hyp_2162
  rw [← ConvexMeasureNs2242.prime_eq_lem_108 (φ := φ) (fun μ => (hmem μ).1)]
  refine h_eq_hyp_2028.log_height_le_lem ?_ ?_
  · rw [div_one]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [pow_add]
    exact ConvexMeasureNs2242.core_arithmetic_le_lem_1376 hm h_le_hyp_5492 hS hℓ h_mem_hyp_1648 htS hIS.1 hIS.2 h_step_hyp_57614 h_le_hyp_11480 hz2
      (one_le_pow₀ val_fld_5668) (pow_le_pow_right₀ val_fld_5668 (by norm_num)) h_le_hyp_12746
  · exact h_sum_hyp_8

end AnalyticZeroFree.Field.Quantitative
