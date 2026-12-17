module
public import Proofs.Weierstrass.WeierstrassNumberFieldPoly9
import Proofs.Weierstrass.WeierstrassComplex2

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private lemma eq_of_complex_lem_281 {c a b a' b' : ℂ} (hc : c ≠ 0) (ha : a' = c ^ 12 * a)
    (hb : b' = c ^ 12 * b) : a' / b' = a / b := by
  rw [ha, hb, mul_div_mul_left _ _ (pow_ne_zero _ hc)]

theorem eq_of_complex_lem_766 (k : Fin 3) {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c * z ∈ L.lattice) (z : ℂ) :
    weierstrassComplexDef_19 k L' z = weierstrassComplexDef_19 k L (c * z) := by
  obtain ⟨hP, hg₂, hg₃⟩ := weierstrass_complex_eq_lem_5 L L' c hc h
  fin_cases k <;> simp only [weierstrassComplexDef_19] <;> rw [hg₂, hg₃, hP] <;>
    exact eq_of_complex_lem_281 hc (by ring) (by ring)

end AuxNs3019.AuxNs273
