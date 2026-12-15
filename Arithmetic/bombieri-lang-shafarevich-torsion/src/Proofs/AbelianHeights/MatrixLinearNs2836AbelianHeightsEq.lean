module
public import Proofs.MatrixLinear.MatrixLinearNs2836MvpolyPolyMvpoly
public import Proofs.CombinatoricsGraph.PolynomialRingsNs260CombinatoricsGraphLe

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836
open NumberField Height Module Fintype

public theorem abelian_heights_eq_lem_2106 : LogHeightSumStruct := by
  intro F _ _ ι α β γ _ _ _ r ρ s₀ m x θ u v t ℓ D ε C hD hθ hu core_arithmetic_eq_lem_15176 hm hε h_lt_hyp_1338 hC hℓ ht H
  obtain ⟨a, ha⟩ := hθ
  obtain ⟨i, hi⟩ : ∃ i, x (u i) ≠ 0 := Function.ne_iff.mp hu
  have h_ne_zero_hyp_2022 : x ∘ θ ≠ 0 := fun h => ha (congrFun h a)
  haveI : Nonempty (β × α × α) := ⟨(i, a, a)⟩
  set σ : β × α × α → F := fun q => x (u q.1) * x (θ q.2.1) ^ ρ * x (θ q.2.2) with h_step_hyp_62168
  have h_le_hyp_11494 : σ ≠ 0 := fun h => by
    have := congrFun h (i, a, a)
    simp [σ, hi, ha] at this
  have hσ : logHeight σ = logHeight (x ∘ u) + (ρ + 1) * logHeight (x ∘ θ) := by
    have h_le_hyp_12956 : (x ∘ θ) ^ ρ ≠ 0 := fun h => by
      have := congrFun h a
      simp [ha] at this
    have e : σ = fun q : β × (α × α) => (x ∘ u) q.1 * (fun p : α × α => ((x ∘ θ) ^ ρ) p.1 * (x ∘ θ) p.2) q.2 := by
      funext q; simp [σ, mul_assoc]
    have h_le_hyp_8702 : (fun p : α × α => ((x ∘ θ) ^ ρ) p.1 * (x ∘ θ) p.2) ≠ 0 := fun h => by
      have := congrFun h (a, a)
      simp [ha] at this
    rw [e, logHeight_fun_mul_eq hu h_le_hyp_8702, logHeight_fun_mul_eq h_le_hyp_12956 h_ne_zero_hyp_2022, logHeight_pow]
    ring
  have hcard : 1 ≤ card (β × α × α) := Fintype.card_pos_iff.2 ⟨(i, a, a)⟩
  have h_lt_hyp_780 : (1 : ℝ) ≤ card (β × α × α) * (s₀ + 1) := by
    have : (1 : ℝ) ≤ card (β × α × α) := by exact_mod_cast hcard
    nlinarith [(Nat.cast_nonneg s₀ : (0 : ℝ) ≤ s₀)]
  set A : Fin r × (β × α × α) → F := fun matrixLinearDef_888 => (ℓ matrixLinearDef_888.1 matrixLinearDef_888.2 : F) with h_step_hyp_60346
  have htA : t = fun j => ∑ q, A (j, q) * σ q := by
    funext j; rw [ht j]
  have hA : ∀ (w : AbsoluteValue F ℝ) (matrixLinearDef_888 : Fin r × (β × α × α)), w (ℓ matrixLinearDef_888.1 matrixLinearDef_888.2 : F) ≤ s₀ + 1 := by
    intro w matrixLinearDef_888
    refine (PolynomialRingsNs260.abelian_heights_le_lem_666 w _).trans ?_
    have h1 : |ℓ matrixLinearDef_888.1 matrixLinearDef_888.2| ≤ (s₀ : ℤ) + 1 := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast (hℓ matrixLinearDef_888.1 matrixLinearDef_888.2).trans (Nat.le_add_right _ 1)
    rw [← Int.cast_abs]
    exact_mod_cast h1
  have hmul : mulHeight t ≤ ((card (β × α × α) : ℝ) * (s₀ + 1)) ^ totalWeight F * mulHeight σ ^ 1 := by
    refine PolynomialRingsNs260.combinatorics_graph_le_lem_678 h_le_hyp_11494 h_lt_hyp_780 (fun w j => ?_) (fun w hw j => ?_)
    · haveI : Nonempty (Fin r) := ⟨j⟩
      rw [htA, pow_one]
      show w (∑ q, A (j, q) * σ q) ≤ _
      refine (Finite.le_ciSup (fun j => w (∑ q, A (j, q) * σ q)) j).trans
        ((AbsoluteValue.iSup_abv_linearMap_apply_le w A σ).trans ?_)
      rw [Nat.card_eq_fintype_card, mul_assoc, mul_assoc]
      gcongr
      all_goals first | exact Real.iSup_nonneg_of_nonnegHomClass w _ | exact ciSup_le fun matrixLinearDef_888 => hA w matrixLinearDef_888 | positivity
    · haveI : Nonempty (Fin r) := ⟨j⟩
      rw [htA, pow_one]
      show w (∑ q, A (j, q) * σ q) ≤ _
      refine (Finite.le_ciSup (fun j => w (∑ q, A (j, q) * σ q)) j).trans
        ((hw.iSup_abv_linearMap_apply_le A σ).trans ?_)
      exact mul_le_of_le_one_left (Real.iSup_nonneg_of_nonnegHomClass w _)
        (ciSup_le fun matrixLinearDef_888 : Fin r × (β × α × α) =>
          hw.apply_intCast_le_one (n := ℓ matrixLinearDef_888.1 matrixLinearDef_888.2) (by simp) w.map_one (fun a => w.map_neg a))
  have h_eq_hyp_7622 : logHeight t ≤ finrank ℚ F * (Real.log (card (β × α × α)) + Real.log (s₀ + 1)) + logHeight σ := by
    have h := Real.log_le_log (mulHeight_pos _) hmul
    rw [pow_one, Real.log_mul (by positivity) (mulHeight_ne_zero _), Real.log_pow, totalWeight_eq_finrank,
      Real.log_mul (by positivity) (by positivity)] at h
    exact h
  have hL : (fun f : γ × α => (D * x (v f.1) * (D * x (θ f.2))) ^ m) =
      ((D ^ 2) • fun f : γ × α => (x ∘ v) f.1 * (x ∘ θ) f.2) ^ m := by
    funext f; simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, Function.comp]; ring
  rw [hL, logHeight_pow, logHeight_smul_eq_logHeight _ (pow_ne_zero _ hD), logHeight_fun_mul_eq core_arithmetic_eq_lem_15176 h_ne_zero_hyp_2022] at H
  have h_diff_hyp_104 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_eq_hyp_322 : (m : ℝ) * (logHeight (x ∘ v) + logHeight (x ∘ θ)) ≤
      (m + ε) * logHeight t + Real.log |(discr F : ℝ)| + finrank ℚ F * C := by
    have e : (m + ε) * logHeight t / finrank ℚ F + (Real.log |(discr F : ℝ)| / finrank ℚ F + C) =
        ((m + ε) * logHeight t + Real.log |(discr F : ℝ)| + finrank ℚ F * C) / finrank ℚ F := by
      field_simp <;> ring
    rw [e] at H
    exact (div_le_div_iff_of_pos_right h_diff_hyp_104).1 H
  have hB := mul_le_mul_of_nonneg_left (h_eq_hyp_7622.trans_eq (by rw [hσ])) (by positivity : (0 : ℝ) ≤ m + ε)
  have lc : 0 ≤ Real.log (card (β × α × α)) := Real.log_natCast_nonneg _
  have artin_galois_le_lem_820 : 0 ≤ Real.log ((s₀ : ℝ) + 1) := Real.log_nonneg (by linarith [(Nat.cast_nonneg s₀ : (0 : ℝ) ≤ s₀)])
  have hu0 := logHeight_nonneg (x ∘ u)
  have h_le_hyp_10488 := logHeight_nonneg (x ∘ θ)
  have prop_fld_734 : ε ≤ 1 := by nlinarith [(Nat.cast_nonneg ρ : (0 : ℝ) ≤ ρ)]
  have P0 : 0 ≤ (finrank ℚ F : ℝ) * (Real.log (card (β × α × α)) + Real.log (s₀ + 1)) := by positivity
  have h1 : ε * ((finrank ℚ F : ℝ) * (Real.log (card (β × α × α)) + Real.log (s₀ + 1))) ≤
      m * ((finrank ℚ F : ℝ) * (Real.log (card (β × α × α)) + Real.log (s₀ + 1))) :=
    mul_le_mul_of_nonneg_right (by linarith) P0
  have h2 : (finrank ℚ F : ℝ) * C ≤ m * ((finrank ℚ F : ℝ) * C) := le_mul_of_one_le_left (by positivity) hM
  have h3 : ε * logHeight (x ∘ u) ≤ logHeight (x ∘ u) := mul_le_of_le_one_left hu0 prop_fld_734
  have h4 : ε * (ρ + 1) * logHeight (x ∘ θ) ≤ logHeight (x ∘ θ) := mul_le_of_le_one_left h_le_hyp_10488 h_lt_hyp_1338
  have goal : (logHeight (x ∘ v) - (logHeight (x ∘ u) + ρ * logHeight (x ∘ θ) +
      finrank ℚ F * (C + 2 * Real.log (card (β × α × α)) + 2 * Real.log (s₀ + 1)))) * m ≤
      logHeight (x ∘ u) + logHeight (x ∘ θ) + Real.log |(discr F : ℝ)| := by
    nlinarith [h_eq_hyp_322, hB, h1, h2, h3, h4]
  have := (le_div_iff₀ (by linarith : (0 : ℝ) < m)).2 goal
  linarith

end Arithmetic2.AbelianHeights.MatrixLinearNs2836
