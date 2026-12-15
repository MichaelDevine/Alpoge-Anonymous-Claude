import Proofs.LinearRecurrence.LinearRecurrenceNs130LinearRecurrenceNs156
import Proofs.LinearRecurrence.LinearRecurrenceNs130Inj164

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem separable_eq_lem_24 (cl : LinearRecurrenceNs64) (convexMeasureDef_662 : IsSubmoduleCoeffIffPred2) (pf : LinearRecurrenceNs78) (nm : IsSeparableNcardIffPred) (sf : IsNcardExistsPred32)
    {g k d : ℕ} {C : CoreArithmeticNs2430 ℂ g} (hC : C.CoreArithmeticModelNs) (hn : IsIntegrallyClosed C.ring) (hg : 2 * g + 6 ≤ k)
    (hd : d + 1 = 2 * g + k) : ∃ a : Fin k → ℤ, ∀ (a' : Fin (k + 1) → ℂ) (u : Plane k d),
      LinearRecurrenceNs156 C (fun j => (a j : ℂ)) a' u → (coeff_le_lem_2 u.2).Separable := by
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  obtain ⟨φ, hφ, hβ⟩ := sf g k C hC hn hg
  obtain ⟨a, ha⟩ := ((cl g ℂ C hC).2.2.2.1 k hg' φ.1).1 ⟨φ.2, hφ⟩
  obtain ⟨f, hf, -⟩ := cl.log_sum_ne_zero_lem hC (hg'.trans k.le_succ) 0
  obtain ⟨w, -, -, -, hw⟩ := pf g k d Unit ⊤ C.card_le_of_prime_lem_16 (fun _ => C) (fun _ => a) (fun _ => 0) hk hg' hd
    (fun _ => ⟨hC, rfl⟩) (fun _ _ => Algebra.mem_top) (fun _ => Algebra.mem_top) fun _ => Algebra.mem_top
  have h_step_hyp_58940 := (nm C.ring g k d φ f (w ()) (convexMeasureDef_662.1 g C hC) hk ((hw () φ f ha hf _).2 rfl)).2.2 hn hβ
  obtain ⟨Q, hQ⟩ := mvpoly_poly_separable_iff_lem cl pf hC hk hg' hd
  have hQa := (hQ a 0 (w ()) fun φ f hφ hf => (hw () φ f hφ hf _).2 rfl).1 h_step_hyp_58940.2
  obtain ⟨b, hb⟩ := mvpoly_poly_ne_zero_lem_238 (Q := Q) fun h => hQa (by rw [h, map_zero])
  exact ⟨b, fun a' u hu => (hQ _ a' u hu).2 hb⟩

theorem separable_iff_lem_2 (cl : LinearRecurrenceNs64) (IsMvpolyPolyCoeffEventuallyPred : IsPolyExistsPred22) {g k d : ℕ} {R : Type} [CommRing R]
    {C : CoreArithmeticNs2430 R g} (hC : C.CoreArithmeticModelNs) (hk : 0 < k) (hg : 2 * g ≤ k) (hd : d + 1 = 2 * g + k)
    (a : Fin k → ℤ) : ∃ h : R, ∀ (ρ : R →+* ℂ) (φ f : (C.map ρ).ring), φ.1 = shift (C.map ρ) k (fun j => a j) →
      f.1 = shift (C.map ρ) (k + 1) 0 → ∃ u : Plane k d, MatrixLinearNs1476 φ f u ∧ ((coeff_le_lem_2 u.2).Separable ↔ ρ h ≠ 0) := by
  obtain ⟨c, hc, H⟩ := IsMvpolyPolyCoeffEventuallyPred g k d hk hd
  obtain ⟨φ, hφ, hφ'⟩ := cl.log_sum_ne_zero_lem hC hg fun j => (a j : R)
  obtain ⟨f, hf, hf'⟩ := cl.log_sum_ne_zero_lem hC (hg.trans k.le_succ) 0
  obtain ⟨e, D, hD⟩ := H R C φ.1 f.1 hC φ.2 f.2 hφ' hf'
  obtain ⟨h, hh⟩ := separable_nat_deg_iff_lem D d
  refine ⟨h, fun ρ φ' f' h₁ h₂ => ?_⟩
  obtain ⟨u, hu, -, hu'⟩ := hD ρ φ' f' (by simp only [h₁, hφ, ← linear_recurrence_eq_lem_956, map_intCast])
    (by rw [h₂, hf, convex_measure_eq_lem_4136, convex_measure_eq_lem_4136]; rfl)
  exact ⟨u, hu, hh ρ c _ (Int.cast_ne_zero.2 hc) (deg_nat_deg_eq_lem_16 _) (coeff_nat_deg_lt_lem _) hu'⟩

theorem linear_recurrence_lt_lem_16 : IsArtinGaloisEqPred60 := by
  intro cl convexMeasureDef_662 dl IsMvpolyPolyCoeffEventuallyPred pf nm sf g k d R _ _ _ _ C hC hS hg hd
  have hk : 0 < k := by omega
  have hg' : 2 * g ≤ k := by omega
  have hV : ∀ ρ : R →+* ℂ, (C.map ρ).CoreArithmeticModelNs := fun ρ => ((cl g R C hC).2.2.2.2 ℂ ρ).1
  obtain ⟨ι, hι⟩ := inj_prop_lem_164 R
  obtain ⟨a, ha⟩ := separable_eq_lem_24 cl convexMeasureDef_662 pf nm sf (hV ι) (hS ℂ ι hι) hg hd
  obtain ⟨h, hh⟩ := separable_iff_lem_2 cl IsMvpolyPolyCoeffEventuallyPred hC hk hg' hd a
  refine ⟨a, h, ?_, fun ρ φ f u hρ hφ hu => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := cl.log_sum_ne_zero_lem (hV ι) hg' fun j => (a j : ℂ)
    obtain ⟨f, hf, -⟩ := cl.log_sum_ne_zero_lem (hV ι) (hg'.trans k.le_succ) 0
    obtain ⟨u, hu, hs⟩ := hh ι φ f hφ hf
    have coeff_ne_zero_of_val_lem := hs.1 (ha 0 u fun φ' f' h₁ h₂ => by
      rwa [Subtype.ext (h₁.trans hφ.symm), Subtype.ext (h₂.trans hf.symm)])
    exact fun h0 => coeff_ne_zero_of_val_lem (by rw [h0, map_zero])
  · obtain ⟨f', hf', -⟩ := cl.log_sum_ne_zero_lem (hV ρ) (hg'.trans k.le_succ) 0
    obtain ⟨v, core_arithmetic_eq_lem_15176, hs⟩ := hh ρ φ f' hφ hf'
    have hA := convexMeasureDef_662.1 g _ (hV ρ)
    have huv : coeff_le_lem_2 u.2 = coeff_le_lem_2 v.2 := (dl _ g k φ f hA hk hu.1 hu.2.1).1.unique
      ⟨deg_nat_deg_eq_lem_16 _, hu.2.2.2⟩ ⟨deg_nat_deg_eq_lem_16 _, core_arithmetic_eq_lem_15176.2.2.2⟩
    exact (nm _ g k d φ f u hA hk hu).2.1 (huv ▸ hs.2 hρ)

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
