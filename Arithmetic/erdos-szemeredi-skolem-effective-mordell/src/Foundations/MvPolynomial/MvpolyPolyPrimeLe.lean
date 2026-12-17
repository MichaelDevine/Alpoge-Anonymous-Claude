module
public import Foundations.WittVector.WittMvpolyPoly5
public import Foundations.WittVector.WittMvpolyPoly
public import Foundations.WittVector.WittMvpolyPoly6
public import Foundations.MvPolynomial.MvpolyPolyAlgHomNeZero
public import Foundations.WittVector.WittDerivationMvpolyEq

@[expose] public section

noncomputable section
namespace aux_sym_6310
open MvPolynomial
open scoped Polynomial ENNReal

namespace MvpolyPolyNs66

theorem aux_lem_29844 {p n D : ℕ} (hp : D < p) {k : Type*} [Field k] {H : MvPolynomial (V n) k}
    (hH : AuxNs5760 (auxDef_11020 p) D H) : ∃ H₀ : MvPolynomial (Fin n) k,
      rename (fun i => ((i, 0) : V n)) H₀ = H ∧ H₀.totalDegree ≤ D := by
  have hinj : Function.Injective (fun i : Fin n => ((i, 0) : V n)) := fun a b h => by simpa using h
  obtain ⟨H₀, rfl⟩ := exists_rename_eq_of_vars_subset_range H _ hinj (by
    intro v aux_sym_6589
    obtain ⟨a, ha, hva⟩ := (mem_vars v).1 aux_sym_6589
    have h1 := (Finsupp.le_weight_of_ne_zero' (auxDef_11020 p) (Finsupp.mem_support_iff.1 hva)).trans (hH a ha)
    refine ⟨v.1, Prod.ext rfl ?_⟩
    by_contra h
    have : p ≤ p ^ v.2 := Nat.le_self_pow (fun h' => h h'.symm) p
    simp only [auxDef_11020] at h1
    omega)
  refine ⟨H₀, rfl, Finset.sup_le fun a ha => ?_⟩
  have := hH (a.mapDomain fun i => ((i, 0) : V n))
    (by rw [mem_support_iff, coeff_rename_mapDomain _ hinj]; exact mem_support_iff.1 ha)
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj hinj] at this
  simpa [auxDef_11020] using this

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

end MvpolyPolyNs66
open MvpolyPolyNs66

end aux_sym_6310
