import Proofs.CoreArithmetic.LinearRecurrenceNs130CoreArithmeticNs2444

noncomputable section

open Set Filter Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem core_arithmetic_eq_zero_lem_68 {R : Type} [CommRing R] {k : ℕ} {φ f : R⸨X⸩} (hφ : CoreArithmeticEchelonNs2 k φ) (hf : CoreArithmeticEchelonNs2 (k + 1) f) :
    ∃ e : CoreArithmeticNs30 k → R, ∀ (ρ : R →+* ℂ) (A : Subalgebra ℂ ℂ⸨X⸩) (φ' f' : A) (c : CoreArithmeticNs30 k → ℂ), φ'.1 = φ.map ρ →
      f'.1 = f.map ρ → coeff_tot_deg_le_of_abs_lem c φ' f' = 0 → c = ρ ∘ e := by
  obtain ⟨e, he⟩ := coeff_sum_eq_zero_lem_10 (s := Finset.univ) inj_eq_lem_350.injOn
    (fun p _ => polynomial_rings_prop_lem_1846 hφ hf p) (f ^ k - φ ^ (k + 1))
  refine ⟨e, fun ρ A φ' f' c h₁ h₂ h₃ => funext fun p => (sub_eq_zero.1 ?_).symm⟩
  have h₄ := (core_arithmetic_prop_of_sum_lem_122 c φ' f').symm.trans (congrArg Subtype.val h₃)
  rw [h₁, h₂] at h₄
  refine core_arithmetic_eq_zero_of_coeff_sum_lem (s := Finset.univ) (m := -1) (c := fun p => (ρ ∘ e) p - c p) inj_eq_lem_350.injOn
    (fun p _ => polynomial_rings_prop_lem_1846 (hφ.map ρ) (hf.map ρ) p) (fun q hq _ => ?_) p (Finset.mem_univ p) (by omega)
  have h₅ : ∑ j : CoreArithmeticNs30 k, ((ρ ∘ e) j - c j) • (φ.map ρ ^ (j.1.1 : ℕ) * f.map ρ ^ (j.1.2 : ℕ)) =
      IsTensorLiouvilleEqPred8 ρ (f ^ k - φ ^ (k + 1) + ∑ j : CoreArithmeticNs30 k, e j • (φ ^ (j.1.1 : ℕ) * f ^ (j.1.2 : ℕ))) := by
    simp only [map_add, map_sub, map_sum, core_arithmetic_eq_lem_6704, map_mul, map_pow, sub_smul, Finset.sum_sub_distrib,
      Function.comp_apply]
    simp only [convex_measure_eq_lem_66]
    rw [eq_neg_of_add_eq_zero_left h₄]
    abel
  rw [h₅, convex_measure_eq_lem_66, HahnSeries.map_coeff, he q hq, map_zero]

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
