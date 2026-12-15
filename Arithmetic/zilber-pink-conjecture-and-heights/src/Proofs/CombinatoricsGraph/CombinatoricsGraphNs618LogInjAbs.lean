module

public import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeCardExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618SumLe692

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open scoped NNReal
namespace AnalyticZeroFree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs2026

theorem log_inj_abs_exists_lem (ω : ConvexMeasureNs10) {T : ℝ} (hT : 1 ≤ T) (k q₀ : ℕ) [NeZero q₀] {u u' : ℤ}
    (hu : Real.log (1 + |(u : ℝ)|) ≤ T) (hu' : Real.log (1 + |(u' : ℝ)|) ≤ T)
    (hk : Real.log (1 + (k + 2 + q₀ : ℝ)) ≤ T) :
    ∃ (c : Fin k → ℤ) (ul : ZMod q₀ → ℤ), Function.Injective c ∧
      (∀ v, 1 ≤ c v ∧ c v ≤ k + 2 ∧ c v ≠ u ∧ c v ≠ u') ∧
      (∀ v, ((ul v : ℤ) : ZMod q₀) = v ∧ (k : ℤ) + 2 < ul v ∧ ul v ≤ k + 2 + q₀) ∧
      (∀ v, Real.log (1 + |(c v : ℝ)|) ≤ T) ∧ (∀ v, Real.log (1 + |(ul v : ℝ)|) ≤ T) ∧
      ω.ConvexMeasureNs2124 (4 * ((k : ℝ) + 1) ^ 2 * (T + 1) / ω.Λ) fun P =>
        Function.Injective (fun v => (c v : ZMod (P : ℕ))) ∧
          ∀ v, (c v : ZMod (P : ℕ)) ≠ u ∧ (c v : ZMod (P : ℕ)) ≠ u' := by
  classical
  have val_fld_2864 : (0 : ℝ) ≤ T := le_trans zero_le_one hT
  have matrix_linear_eq_lem_5150 : ∀ x : ℝ, 0 ≤ x → Real.log (1 + x) ≤ T → x ≤ Real.exp T := by
    intro x hx h
    have h1 : 1 + x ≤ Real.exp T := (Real.log_le_iff_le_exp (by linarith)).1 h
    linarith
  have h_mem_hyp_2636 : (k : ℝ) + 2 + q₀ ≤ Real.exp T := matrix_linear_eq_lem_5150 _ (by positivity) hk
  have h_step_hyp_4510 : |(u : ℝ)| ≤ Real.exp T := matrix_linear_eq_lem_5150 _ (abs_nonneg _) hu
  have h_abs_hyp_58 : |(u' : ℝ)| ≤ Real.exp T := matrix_linear_eq_lem_5150 _ (abs_nonneg _) hu'
  set S : Finset ℤ := ((Finset.Icc (1 : ℤ) (k + 2)).erase u).erase u' with hS
  have h_card_eq_hyp_50 : (Finset.Icc (1 : ℤ) (k + 2)).card = k + 2 := by
    rw [Int.card_Icc]; omega
  have h_mem_hyp_4330 : k ≤ S.card := by
    have h1 := Finset.pred_card_le_card_erase (s := Finset.Icc (1 : ℤ) (k + 2)) (a := u)
    have h2 := Finset.pred_card_le_card_erase (s := (Finset.Icc (1 : ℤ) (k + 2)).erase u) (a := u')
    rw [h_card_eq_hyp_50] at h1
    rw [hS]; omega
  obtain ⟨t, primeSpectrumIdealPrimeDef, htc⟩ := Finset.exists_subset_card_eq h_mem_hyp_4330
  let c : Fin k → ℤ := fun i => t.orderEmbOfFin htc i
  have polynomial_rings_prop_of_inj_lem_6 : Function.Injective c := (t.orderEmbOfFin htc).injective
  have h_mem_hyp_1054 : ∀ v, c v ∈ S := fun v => primeSpectrumIdealPrimeDef (Finset.orderEmbOfFin_mem t htc v)
  have hc : ∀ v, 1 ≤ c v ∧ c v ≤ k + 2 ∧ c v ≠ u ∧ c v ≠ u' := by
    intro v
    have h := h_mem_hyp_1054 v
    rw [hS, Finset.mem_erase, Finset.mem_erase, Finset.mem_Icc] at h
    exact ⟨h.2.2.1, h.2.2.2, h.2.1, h.1⟩
  have hcR : ∀ v, |(c v : ℝ)| ≤ (k : ℝ) + 2 := by
    intro v
    obtain ⟨h1, h2, -, -⟩ := hc v
    have h_eq_hyp_8490 : (1 : ℝ) ≤ c v := by exact_mod_cast h1
    have h2' : (c v : ℝ) ≤ (k : ℝ) + 2 := by exact_mod_cast h2
    rw [abs_of_nonneg (by linarith)]; exact h2'
  have polynomial_rings_eq_lem_1442 : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg _
  have h_card_hyp_30 : ∀ v, |(c v : ℝ)| ≤ Real.exp T := fun v => by linarith [hcR v]
  let ul : ZMod q₀ → ℤ := fun v =>
    (k : ℤ) + 3 + ((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℤ)
  have hul : ∀ v, ((ul v : ℤ) : ZMod q₀) = v ∧ (k : ℤ) + 2 < ul v ∧ ul v ≤ k + 2 + q₀ := by
    intro v
    have zmodDef_48 := ZMod.val_lt (v - (((k : ℤ) + 3 : ℤ) : ZMod q₀))
    refine ⟨?_, ?_, ?_⟩
    · have hx : ((((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℕ) : ℤ) : ZMod q₀) =
          v - (((k : ℤ) + 3 : ℤ) : ZMod q₀) := by
        rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      change ((((k : ℤ) + 3) + (((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℕ) : ℤ) : ℤ) : ZMod q₀) = v
      rw [Int.cast_add, hx]; ring
    · change (k : ℤ) + 2 < (k : ℤ) + 3 + (((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℕ) : ℤ)
      omega
    · change (k : ℤ) + 3 + (((v - (((k : ℤ) + 3 : ℤ) : ZMod q₀)).val : ℕ) : ℤ) ≤ k + 2 + q₀
      omega
  have h_abs_hyp_34 : ∀ v, |(ul v : ℝ)| ≤ (k : ℝ) + 2 + q₀ := by
    intro v
    obtain ⟨-, h1, h2⟩ := hul v
    have h_eq_hyp_8490 : ((k : ℤ) : ℝ) + 2 < (ul v : ℝ) := by exact_mod_cast h1
    have h2' : (ul v : ℝ) ≤ ((k : ℤ) : ℝ) + 2 + ((q₀ : ℤ) : ℝ) := by exact_mod_cast h2
    push_cast at h_eq_hyp_8490 h2'
    rw [abs_of_nonneg (by positivity)]; exact h2'
  have h_log_le_hyp_1096 : ∀ x : ℝ, 0 ≤ x → x ≤ (k : ℝ) + 2 + q₀ → Real.log (1 + x) ≤ T := fun x hx hxk =>
    le_trans (Real.log_le_log (by linarith) (by linarith)) hk
  obtain ⟨N, s, hsN, h_le_hyp_2026, h_step_hyp_32366, h_eq_hyp_8940, hcard, h_step_hyp_19128⟩ : ∃ (N : Finset ℤ) (s : ℤ), s ∉ N ∧
      (∀ v, c v ∈ insert s N) ∧ u ∈ insert s N ∧ u' ∈ insert s N ∧ N.card ≤ k + 1 ∧
      ∀ x ∈ insert s N, x = u ∨ x = u' ∨ ∃ v, c v = x := by
    by_cases h_step_hyp_24928 : u = u'
    · refine ⟨Finset.univ.image c, u, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
        exact fun v h => (hc v).2.2.1 h
      · intro v; exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ v))
      · exact Finset.mem_insert_self _ _
      · rw [← h_step_hyp_24928]; exact Finset.mem_insert_self _ _
      · exact le_trans Finset.card_image_le (by simp)
      · intro x hx
        rcases Finset.mem_insert.1 hx with h | h
        · exact Or.inl h
        · obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.mem_image.1 h
          exact Or.inr (Or.inr ⟨v, core_arithmetic_eq_lem_15176⟩)
    · refine ⟨insert u (Finset.univ.image c), u', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or, not_exists]
        exact ⟨fun h => h_step_hyp_24928 h.symm, fun v h => (hc v).2.2.2 h⟩
      · intro v
        exact Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_image_of_mem c (Finset.mem_univ v)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact Finset.mem_insert_self _ _
      · exact le_trans (Finset.card_insert_le _ _)
          (by have := (Finset.card_image_le (s := Finset.univ) (f := c)); simp at this; omega)
      · intro x hx
        rcases Finset.mem_insert.1 hx with h | h
        · exact Or.inr (Or.inl h)
        rcases Finset.mem_insert.1 h with h' | h'
        · exact Or.inl h'
        · obtain ⟨v, -, core_arithmetic_eq_lem_15176⟩ := Finset.mem_image.1 h'
          exact Or.inr (Or.inr ⟨v, core_arithmetic_eq_lem_15176⟩)
  have hbound : ∀ x ∈ insert s N, |(x : ℝ)| ≤ Real.exp T := by
    intro x hx
    rcases h_step_hyp_19128 x hx with h | h | ⟨v, h⟩
    · rw [h]; exact h_step_hyp_4510
    · rw [h]; exact h_abs_hyp_58
    · rw [← h]; exact h_card_hyp_30 v
  have h_le_hyp_10888 : (1 : ℝ) ≤ Real.exp T := Real.one_le_exp val_fld_2864
  have hM := log_card_eq_of_abs_lem ω (N := N) (s := s) (Hn := Real.exp T) h_le_hyp_10888
    (fun x hx => hbound x (Finset.mem_insert_of_mem hx)) hsN (hbound s (Finset.mem_insert_self _ _))
  have h_log_eq_hyp_6 : Real.log (2 * Real.exp T) ≤ T + 1 := by
    rw [Real.log_mul (by norm_num) (Real.exp_pos T).ne', Real.log_exp]
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have h_log_le_hyp_998 : 0 ≤ Real.log (2 * Real.exp T) :=
    Real.log_nonneg (by linarith)
  have h_card_le_hyp_260 : ((N.card : ℝ) + 1) ^ 2 ≤ 4 * ((k : ℝ) + 1) ^ 2 := by
    have h : (N.card : ℝ) ≤ k + 1 := by exact_mod_cast hcard
    have h0 : (0 : ℝ) ≤ N.card := Nat.cast_nonneg _
    nlinarith
  have hw : ((N.card : ℝ) + 1) ^ 2 * Real.log (2 * Real.exp T) / ω.Λ ≤
      4 * ((k : ℝ) + 1) ^ 2 * (T + 1) / ω.Λ :=
    (div_le_div_iff_of_pos_right ω.val_fld_550).2 (mul_le_mul h_card_le_hyp_260 h_log_eq_hyp_6 h_log_le_hyp_998 (by positivity))
  refine ⟨c, ul, polynomial_rings_prop_of_inj_lem_6, hc, hul, fun v => h_log_le_hyp_1096 _ (abs_nonneg _) (by linarith [hcR v]),
    fun v => h_log_le_hyp_1096 _ (abs_nonneg _) (h_abs_hyp_34 v), ?_⟩
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hM hw fun P _ hP => ⟨?_, fun v => ⟨?_, ?_⟩⟩
  · intro a b hab
    exact polynomial_rings_prop_of_inj_lem_6 (hP (Finset.mem_coe.2 (h_le_hyp_2026 a)) (Finset.mem_coe.2 (h_le_hyp_2026 b)) hab)
  · intro h
    exact (hc v).2.2.1 (hP (Finset.mem_coe.2 (h_le_hyp_2026 v)) (Finset.mem_coe.2 h_step_hyp_32366) h)
  · intro h
    exact (hc v).2.2.2 (hP (Finset.mem_coe.2 (h_le_hyp_2026 v)) (Finset.mem_coe.2 h_eq_hyp_8940) h)

end AnalyticZeroFree
