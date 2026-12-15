module
public import Foundations.WittJets.WittJetPolynomialsZmodZmod172
public import Foundations.WittJets.WittJetPolynomialsMvpolyPoly1248
public import Foundations.WittJets.WittJetPolynomialsPolyPolynomialRings952
public import Foundations.TensorSpectrum.WittJetPolynomialsMvpolyPolyNe
public import Foundations.WittJets.WittJetPolynomialsWittEq104

@[expose] public section

noncomputable section
namespace WittJetPolynomials
open MvPolynomial
open scoped Polynomial ENNReal

namespace PolynomialRingsNs1666

theorem witt_subspace_eq_lem_3194 {p n D : ℕ} (hp : D < p) {k : Type*} [Field k] {H : MvPolynomial (V n) k}
    (hH : PolynomialRingsNs1934 (sumDef_514 p) D H) : ∃ H₀ : MvPolynomial (Fin n) k,
      rename (fun i => ((i, 0) : V n)) H₀ = H ∧ H₀.totalDegree ≤ D := by
  have hinj : Function.Injective (fun i : Fin n => ((i, 0) : V n)) := fun a b h => by simpa using h
  obtain ⟨H₀, rfl⟩ := exists_rename_eq_of_vars_subset_range H _ hinj (by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨a, ha, hva⟩ := (mem_vars v).1 core_arithmetic_eq_lem_15176
    have h1 := (Finsupp.le_weight_of_ne_zero' (sumDef_514 p) (Finsupp.mem_support_iff.1 hva)).trans (hH a ha)
    refine ⟨v.1, Prod.ext rfl ?_⟩
    by_contra h
    have : p ≤ p ^ v.2 := Nat.le_self_pow (fun h' => h h'.symm) p
    simp only [sumDef_514] at h1
    omega)
  refine ⟨H₀, rfl, Finset.sup_le fun a ha => ?_⟩
  have := hH (a.mapDomain fun i => ((i, 0) : V n))
    (by rw [mem_support_iff, coeff_rename_mapDomain _ hinj]; exact mem_support_iff.1 ha)
  rw [Finsupp.weight_apply, Finsupp.sum_mapDomain_index_inj hinj] at this
  simpa [sumDef_514] using this

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {k : Type*} [Field k]

end PolynomialRingsNs1666
open PolynomialRingsNs1666

end WittJetPolynomials
