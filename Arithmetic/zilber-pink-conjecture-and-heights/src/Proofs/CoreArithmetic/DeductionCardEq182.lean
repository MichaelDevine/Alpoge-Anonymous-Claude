import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ArtinGalois.DeductionPrimesPrimeSpectrumGalois

namespace Deduction
namespace ArtinGaloisNs2122



noncomputable section

variable {G : Type} [Group G] [Finite G]

theorem card_eq_lem_182 (hab : ∀ a b : G, a * b = b * a) :
    ((Set.finite_univ : (Set.univ : Set (G →* ℂˣ)).Finite).toFinset).card = Nat.card G := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
  rw [← Set.ncard_eq_toFinset_card _ Set.finite_univ, Set.ncard_univ]
  exact CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G ℂ

open scoped Classical in
theorem card_sum_mem_lem_62 (hab : ∀ a b : G, a * b = b * a) (I : Subgroup G) (g : G) :
    ∑ ψ ∈ (Set.finite_univ : (Set.univ : Set (G →* ℂˣ)).Finite).toFinset,
      (if ∀ x ∈ I, ψ x = 1 then ((ψ g : ℂˣ) : ℂ) else 0) =
    if g ∈ I then ((Nat.card G / Nat.card I : ℕ) : ℂ) else 0 := by
  let _ : CommGroup G := { ‹Group G› with mul_comm := hab }
  set s := (Set.finite_univ : (Set.univ : Set (G →* ℂˣ)).Finite).toFinset with h_step_hyp_21154
  have hs : ∀ ψ, ψ ∈ s := fun ψ => by simp [s]
  split_ifs with hg
  · have h_abs_hyp_36 : ∀ ψ ∈ s, (if ∀ x ∈ I, ψ x = 1 then ((ψ g : ℂˣ) : ℂ) else 0) =
        if ∀ x ∈ I, ψ x = 1 then (1 : ℂ) else 0 := by
      intro ψ _
      by_cases h : ∀ x ∈ I, ψ x = 1
      · rw [ite_eq_left h, ite_eq_left h, h g hg, Units.val_one]
      · rw [ite_eq_right h, ite_eq_right h]
    rw [Finset.sum_congr rfl h_abs_hyp_36, Finset.sum_boole]
    congr 1
    have det_exists_lem_30 : Nat.card (MonoidHom.domRestrictHom I ℂˣ).ker = Nat.card (G ⧸ I) :=
      CommGroup.card_domRestrictHom_ker (M := ℂ) I
    have hcard : (s.filter fun ψ => ∀ x ∈ I, ψ x = 1).card =
        Nat.card (MonoidHom.domRestrictHom I ℂˣ).ker := by
      rw [← Nat.card_eq_finsetCard]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun ψ => ?_)
      simp only [Finset.mem_coe, Finset.mem_filter, hs, true_and, MonoidHom.mem_ker]
      constructor
      · intro h
        ext x
        simp [h x x.2]
      · intro h x hx
        have := DFunLike.congr_fun h ⟨x, hx⟩
        simpa using this
    rw [hcard, det_exists_lem_30, I.card_eq_card_quotient_mul_card_subgroup]
    exact (Nat.mul_div_cancel _ Nat.card_pos).symm
  · have hex : ¬ ∀ φ : G →* ℂˣ, (∀ y ∈ I, φ y = 1) → φ g = 1 := by
      rw [CommGroup.forall_monoidHom_apply_eq_one_iff]
      exact hg
    push Not at hex
    obtain ⟨schemesCurvesDef_408, h_ne_zero_hyp_34, h_step_hyp_21026⟩ := hex
    set f : (G →* ℂˣ) → ℂ := fun ψ => if ∀ x ∈ I, ψ x = 1 then ((ψ g : ℂˣ) : ℂ) else 0 with h_step_hyp_3754
    have hf : ∀ ψ, f (schemesCurvesDef_408 * ψ) = (schemesCurvesDef_408 g : ℂ) * f ψ := by
      intro ψ
      have hP : (∀ x ∈ I, (schemesCurvesDef_408 * ψ) x = 1) ↔ (∀ x ∈ I, ψ x = 1) := by
        refine forall₂_congr fun x hx => ?_
        simp [h_ne_zero_hyp_34 x hx]
      by_cases h : ∀ x ∈ I, ψ x = 1
      · simp only [f, ite_eq_left (hP.2 h), ite_eq_left h, MonoidHom.mul_apply, Units.val_mul]
      · simp only [f, ite_eq_right (mt hP.1 h), ite_eq_right h, mul_zero]
    have key : (schemesCurvesDef_408 g : ℂ) * ∑ ψ ∈ s, f ψ = ∑ ψ ∈ s, f ψ := by
      rw [Finset.mul_sum]
      refine Finset.sum_nbij' (fun ψ => schemesCurvesDef_408 * ψ) (fun ψ => schemesCurvesDef_408⁻¹ * ψ) (fun ψ _ => hs _)
        (fun ψ _ => hs _) (fun ψ _ => by simp) (fun ψ _ => by simp) (fun ψ _ => (hf ψ).symm)
    have coeff_ne_zero_of_val_lem : (schemesCurvesDef_408 g : ℂ) ≠ 1 := by
      intro h
      exact h_step_hyp_21026 (Units.val_eq_one.mp h)
    have h2 : ((schemesCurvesDef_408 g : ℂ) - 1) * ∑ ψ ∈ s, f ψ = 0 := by
      rw [sub_mul, key, one_mul, sub_self]
    exact (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr coeff_ne_zero_of_val_lem)

end

end ArtinGaloisNs2122
end Deduction
