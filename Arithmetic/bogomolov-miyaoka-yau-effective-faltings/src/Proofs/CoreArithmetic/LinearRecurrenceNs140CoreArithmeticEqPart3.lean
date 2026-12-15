import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open Arithmetic2.MilnorWood.Order

private lemma core_arithmetic_eq_of_abs_lem_20 {d : ℕ} (col : Fin d → ℕ) (t : ℕ) :
    ∀ l : List (Fin d), l.Pairwise (fun i j => col i ≤ col j) →
      l.filter (fun i => decide (col i ≤ t)) =
        l.filter (fun i => decide (col i < t)) ++ l.filter (fun i => decide (col i = t))
  | [], _ => rfl
  | i :: l, hl => by
    rw [List.pairwise_cons] at hl
    have ih := core_arithmetic_eq_of_abs_lem_20 col t l hl.2
    rcases lt_trichotomy (col i) t with h | h | h
    · have h1 : col i ≤ t := h.le
      have h2 : col i ≠ t := h.ne
      simp [h, h1, h2, ih]
    · have hnil : l.filter (fun i => decide (col i < t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro j hj
        have := hl.1 j hj
        simp only [decide_eq_true_eq, not_lt]
        omega
      rw [hnil] at ih
      simp [h, hnil, ih]
    · have h1 : ¬col i ≤ t := by omega
      have h2 : col i ≠ t := by omega
      have h3 : ¬col i < t := by omega
      simp [h1, h2, h3, ih]

private lemma abs_le_of_mono_lem_8 {d : ℕ} (col : Fin d → ℕ) (hcol : Monotone col) (t : ℕ) :
    coreArithmeticDef_36 ({i | col i ≤ t} : Finset (Fin d)) =
      coreArithmeticDef_36 ({i | col i < t} : Finset (Fin d)) * coreArithmeticDef_36 ({i | col i = t} : Finset (Fin d)) := by
  unfold coreArithmeticDef_36
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [core_arithmetic_eq_of_abs_lem_20 col t _ ((List.pairwise_lt_finRange d).imp fun h => hcol h.le)]
  simp [abs_sum_exists_of_deg_lem, List.map_append, List.prod_append]

theorem cont_eq_lem_370 : IsCoreArithmeticEqPred2088 := by
  intro matrixDef_68 k d R x L a col φ ha hx hcols h_le_hyp_146 hφ t
  have hx' : Continuous fun θ => (x θ).poly_deriv_ne_zero_lem :=
    Continuous.subtype_mk (continuous_snd.comp (continuous_subtype_val.comp hx)) _
  have key : ∀ s : ℕ, φ (coreArithmeticDef_36 ({i | col i ≤ s} : Finset (Fin d))) = coreArithmeticDef_36 {i | col i ≤ s} := by
    intro s
    have avoid : ∀ θ i, (R.y (x θ).poly_deriv_ne_zero_lem i).re ≠ a (s + 1) := by
      intro θ i heq
      obtain ⟨col', hc'⟩ := hcols θ
      have hb := (hc'.2 i).2
      rw [heq] at hb
      have h1 := ha.lt_iff_lt.mp hb.1
      have h2 := ha.lt_iff_lt.mp hb.2
      omega
    have h := (matrixDef_68 d R (fun θ => (x θ).poly_deriv_ne_zero_lem) (a (s + 1)) φ hx' avoid hφ).2
    have h_closed_hyp_32 : (Finset.univ.filter fun i => (R.y (x 0).poly_deriv_ne_zero_lem i).re < a (s + 1)) =
        Finset.univ.filter fun i => col i ≤ s := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hb := (h_le_hyp_146.2 i).2
      constructor
      · intro hi
        by_contra hc
        have : a (s + 1) ≤ a (col i) := ha.monotone (by omega)
        linarith [hb.1]
      · intro hi
        have : a (col i + 1) ≤ a (s + 1) := ha.monotone (by omega)
        linarith [hb.2]
    rwa [h_closed_hyp_32] at h
  have hlt : φ (coreArithmeticDef_36 ({i | col i < t} : Finset (Fin d))) = coreArithmeticDef_36 {i | col i < t} := by
    cases t with
    | zero =>
      have : (Finset.univ.filter fun i : Fin d => col i < 0) = ∅ := by ext i; simp
      rw [this]
      have h1 : coreArithmeticDef_36 (∅ : Finset (Fin d)) = 1 := by simp [coreArithmeticDef_36, abs_sum_exists_of_deg_lem]
      rw [h1, map_one]
    | succ s =>
      have : (Finset.univ.filter fun i => col i < s + 1) = Finset.univ.filter fun i => col i ≤ s := by
        ext i; simp
      rw [this]
      exact key s
  refine ⟨key t, ?_⟩
  have h := key t
  rw [abs_le_of_mono_lem_8 col h_le_hyp_146.1 t, map_mul, hlt] at h
  exact mul_left_cancel h

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
