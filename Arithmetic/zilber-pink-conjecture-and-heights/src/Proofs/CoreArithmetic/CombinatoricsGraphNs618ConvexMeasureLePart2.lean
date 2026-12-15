module
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CoreArithmeticNs2422
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLePart31

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
namespace AnalyticZeroFree

theorem ConvexMeasureNs10.CoreArithmeticNs198.convex_measure_le_lem_586 {ω : ConvexMeasureNs10} {Y : ℕ} {ζ ζ' : ℝ} (h : ω.CoreArithmeticNs198 Y ζ) (hζ : ζ ≤ ζ') :
    ω.CoreArithmeticNs198 Y ζ' := by
  intro P hP
  obtain ⟨h1, h2⟩ := h P hP
  refine ⟨h1, h2.trans ?_⟩
  have hY : (0 : ℝ) ≤ Y := Nat.cast_nonneg Y
  nlinarith

theorem core_arithmetic_exists_lem_1296 :
    ∃ x₀ : ℝ, ∀ x ≥ x₀, ∀ ζ : ℝ, 0 < ζ → ζ ≤ 1 → 4 / ζ + 8 ≤ x →
      ∃ (ω : ConvexMeasureNs10) (lo : ℕ), x - 1 ≤ lo ∧ (lo : ℝ) ≤ 4 * x ∧ ω.CoreArithmeticNs198 lo ζ ∧
        ω.ConvexMeasureNs78 lo (2 * lo) ∧ ζ * x / 40 ≤ ω.Λ := by
  classical
  obtain ⟨x₁, hx₁⟩ := tensor_liouville_eq_lem_190
  refine ⟨x₁, fun x hx ζ prop_fld_972 hζ1 h_step_hyp_54612 => ?_⟩
  have h_lt_hyp_1204 : 0 < 4 / ζ := div_pos (by norm_num) prop_fld_972
  have h_le_hyp_6580 : 8 ≤ x := by linarith
  obtain ⟨Y, h_step_hyp_44930, h_sum_hyp_258⟩ := hx₁ x hx (ζ / 2) (half_pos prop_fld_972) (by linarith) ∅
    (by simp only [Finset.filter_empty, Finset.sum_empty]; linarith)
  obtain ⟨h_step_hyp_23250, h_val_hyp_214⟩ := h_step_hyp_44930
  set I := Finset.Icc ⌈Y⌉₊ ⌊Y * (1 + ζ / 2)⌋₊ with hI
  set S : Finset Nat.Primes := I.subtype Nat.Prime with hS
  set Λ : ℝ := ∑ P ∈ S, Real.log ((P : ℕ) : ℝ) with hΛ
  have h_step_hyp_6654 : ∑ p ∈ I with (p.Prime ∧ p ∉ (∅ : Finset ℕ)), Real.log p = Λ := by
    have hsub := Finset.sum_subtype_eq_sum_filter (s := I) (fun p : ℕ => Real.log (p : ℝ)) (p := Nat.Prime)
    have hf : (I.filter fun p => p.Prime ∧ p ∉ (∅ : Finset ℕ)) = I.filter Nat.Prime :=
      Finset.filter_congr (fun p _ => by simp)
    rw [hf, hΛ, hS]
    exact hsub.symm
  have h_lt_hyp_2188 : 0 < Λ := by
    have : 0 < ζ / 2 * x / 20 := div_pos (mul_pos (half_pos prop_fld_972) (by linarith)) (by norm_num)
    linarith
  have diff_on_diff_exists_lem_8 : ∀ P : Nat.Primes, 0 ≤ Real.log ((P : ℕ) : ℝ) := fun P => Real.log_natCast_nonneg _
  have h_mem_hyp_3954 : ∀ P ∈ S, ⌈Y⌉₊ ≤ (P : ℕ) ∧ (P : ℕ) ≤ ⌊Y * (1 + ζ / 2)⌋₊ := by
    intro P hP
    rw [hS] at hP
    have h1 : (P : ℕ) ∈ I := (Finset.mem_subtype (p := Nat.Prime) (s := I) (a := P)).1 hP
    exact Finset.mem_Icc.1 h1
  have h_mem_hyp_2608 : 0 ≤ Y := by linarith
  have hceil : Y ≤ (⌈Y⌉₊ : ℝ) := Nat.le_ceil Y
  have h_lt_hyp_784 : (⌈Y⌉₊ : ℝ) < Y + 1 := Nat.ceil_lt_add_one h_mem_hyp_2608
  have hc1 : 1 ≤ ⌈Y⌉₊ := by
    have : (0 : ℝ) < ⌈Y⌉₊ := by linarith
    exact_mod_cast this
  have hlo : (((⌈Y⌉₊ - 1 : ℕ)) : ℝ) = (⌈Y⌉₊ : ℝ) - 1 := by
    rw [Nat.cast_sub hc1, Nat.cast_one]
  let ω : ConvexMeasureNs10 :=
    { S := S
      w := fun P => if P ∈ S then Real.log ((P : ℕ) : ℝ) / Λ else 0
      Λ := Λ
      val_fld_550 := h_lt_hyp_2188
      prop_fld_2172 := by
        intro P hP
        have h1 : ((⌈Y⌉₊ : ℕ) : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast (h_mem_hyp_3954 P hP).1
        have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by linarith
        exact_mod_cast h7
      nonneg := by
        intro P
        by_cases hP : P ∈ S
        · simp only [hP, if_true]
          exact div_nonneg (diff_on_diff_exists_lem_8 P) h_lt_hyp_2188.le
        · simp only [hP, if_false, le_refl]
      supp := by
        intro P hP
        simp only [hP, if_false]
      artin_galois_eq_of_sum_lem_26 := by
        rw [Finset.sum_congr rfl (fun P hP => if_pos hP), ← Finset.sum_div, div_self h_lt_hyp_2188.ne']
      log_card_sum_le_lem_54 := by
        intro P hP
        simp only [hP, if_true, le_refl] }
  refine ⟨ω, ⌈Y⌉₊ - 1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hlo]; linarith
  · rw [hlo]; linarith
  · intro P hP
    have hP' := h_mem_hyp_3954 P hP
    refine ⟨by omega, ?_⟩
    have hfl : ((⌊Y * (1 + ζ / 2)⌋₊ : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      Nat.floor_le (mul_nonneg h_mem_hyp_2608 (by linarith))
    have h_abs_le_hyp_186 : ((P : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      le_trans (by exact_mod_cast hP'.2) hfl
    have h_le_hyp_2178 : 4 + 8 * ζ ≤ Y * ζ := by
      have h1 : (4 / ζ + 8) * ζ ≤ Y * ζ := mul_le_mul_of_nonneg_right (by linarith) prop_fld_972.le
      have h2 : (4 / ζ + 8) * ζ = 4 + 8 * ζ := by field_simp
      linarith
    rw [hlo]
    nlinarith [mul_le_mul_of_nonneg_right hceil (by linarith : (0 : ℝ) ≤ 1 + ζ)]
  · intro P hP
    have hP' := h_mem_hyp_3954 P hP
    have hfl : ((⌊Y * (1 + ζ / 2)⌋₊ : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      Nat.floor_le (mul_nonneg h_mem_hyp_2608 (by linarith))
    have h_abs_le_hyp_186 : ((P : ℕ) : ℝ) ≤ Y * (1 + ζ / 2) :=
      le_trans (by exact_mod_cast hP'.2) hfl
    have h_step_hyp_13910 : (⌈Y⌉₊ : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast hP'.1
    rw [hlo]
    constructor
    · linarith
    · nlinarith [mul_le_mul_of_nonneg_left hζ1 h_mem_hyp_2608]
  · show ζ * x / 40 ≤ Λ
    linarith

end AnalyticZeroFree
