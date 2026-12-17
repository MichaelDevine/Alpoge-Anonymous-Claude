module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal
theorem of_complex_lem_388 {M : ℕ} {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair} {k : ℕ} {w : ℂ}
    (hk : (k : ℕ∞) ≤ {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
      ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * aux_sym_10246 a τ - w ∈ L.lattice}.encard) :
    complexDef_462 M a c L k w := by
  obtain ⟨t, aux_sym_1270, aux_sym_3163⟩ := Set.exists_subset_encard_eq hk
  have htf : t.Finite := Set.finite_of_encard_eq_coe aux_sym_3163
  have hcard : Nat.card t = k := by
    rw [Nat.card_coe_set_eq]
    exact_mod_cast htf.cast_ncard_eq.trans aux_sym_3163
  have : Finite t := htf.to_subtype
  let e : Fin k ≃ t := (finCongr hcard.symm).trans (Finite.equivFin t).symm
  have hmem : ∀ i, ∃ τ : ℍ, Quotient.mk'' τ = (e i : MulAction.orbitRel.Quotient (Gamma0 M) ℍ) ∧
      c * aux_sym_10246 a τ - w ∈ L.lattice := fun i => aux_sym_1270 (e i).2
  choose τ hτ using hmem
  refine ⟨τ, fun i => (hτ i).2, fun i j γ hγ h => ?_⟩
  have hq : (Quotient.mk'' (τ j) : MulAction.orbitRel.Quotient (Gamma0 M) ℍ) =
      Quotient.mk'' (τ i) := by
    apply Quotient.sound'
    rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
    exact ⟨⟨γ, hγ⟩, h⟩
  rw [(hτ i).1, (hτ j).1] at hq
  exact e.injective (Subtype.ext hq).symm

end AuxNs3019
