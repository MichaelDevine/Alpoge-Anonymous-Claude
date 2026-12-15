module
public import Proofs.LinearRecurrence.LinearRecurrenceNs154Abs56

@[expose] public section

noncomputable section
namespace Arithmetic2.LinearRecurrenceNs154
open Polynomial

namespace LinearRecurrenceNs132

theorem separable_prop_lem_18 {K : Type*} [Field K] {g : K[X]} (hg : g.Separable) (c : K) :
    (g.comp (X + C c)).Separable := by
  obtain ⟨a, b, h⟩ := (separable_def' g).1 hg
  refine (separable_def' _).2 ⟨a.comp (X + C c), b.comp (X + C c), ?_⟩
  rw [derivative_comp, derivative_add, derivative_X, derivative_C, add_zero, one_mul]
  have h' := congrArg (fun p => p.comp (X + C c)) h
  simpa [add_comp, mul_comp] using h'

theorem prod_mem_lem_100 (f : ℤ[X]) (S : Finset ℤ) :
    (polynomialRingsDef_652 f S).map (Int.castRingHom ℚ) =
      ∏ s ∈ S, (f.map (Int.castRingHom ℚ)).comp (X + C (s : ℚ)) := by
  simp [polynomialRingsDef_652, Polynomial.map_prod, Polynomial.map_comp]

theorem linear_recurrence_mem_lem_128 {g : ℚ[X]} (hg : g ≠ 0) {c : ℚ} {z : ℂ}
    (hz : aeval z (g.comp (X + C c)) = 0) : z + (c : ℂ) ∈ (g.map (algebraMap ℚ ℂ)).roots := by
  rw [mem_roots_map hg, ← aeval_def]
  simpa [aeval_comp] using hz

def IsNormSumLePred20 (g : ℚ[X]) : ℝ :=
  ∑ α ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ∑ β ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β - α‖

theorem norm_le_lem_450 {g : ℚ[X]} {α β : ℂ} (hα : α ∈ (g.map (algebraMap ℚ ℂ)).roots)
    (hβ : β ∈ (g.map (algebraMap ℚ ℂ)).roots) : ‖β - α‖ ≤ IsNormSumLePred20 g := by
  classical
  unfold IsNormSumLePred20
  calc ‖β - α‖ ≤ ∑ β' ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β' - α‖ :=
        Finset.single_le_sum (f := fun β' => ‖β' - α‖) (fun _ _ => norm_nonneg _)
          (Multiset.mem_toFinset.2 hβ)
    _ ≤ _ := Finset.single_le_sum
        (f := fun α' => ∑ β' ∈ (g.map (algebraMap ℚ ℂ)).roots.toFinset, ‖β' - α'‖)
        (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Multiset.mem_toFinset.2 hα)

theorem coprime_prop_of_abs_lem {g : ℚ[X]} (hg : g ≠ 0) {s t : ℤ} (hst : IsNormSumLePred20 g < |(s : ℝ) - t|) :
    IsCoprime (g.comp (X + C (s : ℚ))) (g.comp (X + C (t : ℚ))) := by
  rw [isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℚ ℂ]
  intro z
  by_contra h
  push Not at h
  have hle := norm_le_lem_450 (linear_recurrence_mem_lem_128 hg h.1) (linear_recurrence_mem_lem_128 hg h.2)
  have e : (z + (((t : ℚ)) : ℂ)) - (z + (((s : ℚ)) : ℂ)) = ((t - s : ℤ) : ℂ) := by push_cast; ring
  rw [e, Complex.norm_intCast, Int.cast_sub, abs_sub_comm] at hle
  linarith

end LinearRecurrenceNs132

theorem linear_recurrence_eq_lem_900 : LinearRecurrenceNs132 := by
  unfold LinearRecurrenceNs132
  intro f hf
  refine ⟨⌈LinearRecurrenceNs132.IsNormSumLePred20 (f.map (Int.castRingHom ℚ))⌉₊, fun S hS => ?_⟩
  rw [LinearRecurrenceNs132.prod_mem_lem_100]
  refine separable_prod' (fun s hs t ht coeff_ne_zero_of_val_lem => ?_)
    (fun s _ => LinearRecurrenceNs132.separable_prop_lem_18 hf _)
  refine LinearRecurrenceNs132.coprime_prop_of_abs_lem hf.ne_zero ?_
  have h := hS s hs t ht coeff_ne_zero_of_val_lem
  have h' : ((⌈LinearRecurrenceNs132.IsNormSumLePred20 (f.map (Int.castRingHom ℚ))⌉₊ : ℕ) : ℝ) < |(s : ℝ) - t| := by
    exact_mod_cast h
  exact (Nat.le_ceil _).trans_lt h'

end Arithmetic2.LinearRecurrenceNs154
