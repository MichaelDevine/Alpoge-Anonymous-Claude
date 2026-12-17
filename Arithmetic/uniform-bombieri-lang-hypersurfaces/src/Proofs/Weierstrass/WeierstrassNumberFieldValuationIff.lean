module
public import Proofs.Weierstrass.WeierstrassNumberFieldPolyEq
public import Proofs.NumberField.NumberFieldValuationPolyEq3

@[expose] public section

namespace AuxNs3019.AuxNs273

open aux_sym_4157 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private theorem complex_iff_lem_60 {M : PeriodPair} {m : ℕ} {a : complexComapDef M m} :
    a ∈ comapDef_13 M m ↔ (a : ℂ) ∈ M.lattice :=
  Iff.rfl

private theorem aux_mem_lem_2111 (M : PeriodPair) (m : ℕ) (a : complexComapDef M m) :
    m • a ∈ comapDef_13 M m := by
  rw [complex_iff_lem_60]
  have h := a.2
  simp only [complexComapDef, AddSubgroup.mem_comap, AddMonoidHom.coe_mulLeft] at h
  simpa [nsmul_eq_mul] using h

private theorem eq_of_valuation_subfield_lem (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hΔ : complexDef_31 M = 1) :
    v ((⟨M.g₂, hg₂⟩ : K) ^ 3 - 27 * ⟨M.g₃, hg₃⟩ ^ 2) = 1 := by
  have : ((⟨M.g₂, hg₂⟩ : K) ^ 3 - 27 * ⟨M.g₃, hg₃⟩ ^ 2) = 1 := by
    apply Subtype.ext
    have h_step_19903 : ((27 : K) : ℂ) = 27 := by norm_cast
    simpa [complexDef_31, h_step_19903] using hΔ
  rw [this, map_one]

theorem le_of_weierstrass_valuation_lem (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (aux_sym_8314 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : complexComapDef M m} (ha : (a : ℂ) ∉ M.lattice) :
    v (weierstrassSubfieldComplexDef M K m a) ≤ 1 := by
  exact (of_weierstrass_subfield_lem M K hK hg₂ hg₃).aux_le_lem_126 v h2 hv₂ aux_sym_8314 hm
    (complex_iff_lem_60.not.2 ha) (aux_mem_lem_2111 M m a)

theorem eq_of_weierstrass_valuation_lem_2 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (aux_sym_8314 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : complexDef_31 M = 1) {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a b : complexComapDef M m}
    (ha : (a : ℂ) ∉ M.lattice) (hb : (b : ℂ) ∉ M.lattice) (hab : (a : ℂ) - b ∉ M.lattice)
    (hab' : (a : ℂ) + b ∉ M.lattice) : v (weierstrassSubfieldComplexDef M K m a - weierstrassSubfieldComplexDef M K m b) = 1 := by
  refine (of_weierstrass_subfield_lem M K hK hg₂ hg₃).aux_eq_lem_11017 v h2 hv₂ aux_sym_8314
    (eq_of_valuation_subfield_lem M K v hg₂ hg₃ hΔ) hm (complex_iff_lem_60.not.2 ha)
    (complex_iff_lem_60.not.2 hb) (aux_mem_lem_2111 M m a) (aux_mem_lem_2111 M m b) ?_ ?_
  · rw [complex_iff_lem_60]; simpa using hab
  · rw [complex_iff_lem_60]; simpa using hab'

theorem eq_of_weierstrass_valuation_lem (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (aux_sym_8314 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : complexDef_31 M = 1) {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : complexComapDef M m} (ha : (a : ℂ) ∉ M.lattice)
    (h_step_30231 : 2 * (a : ℂ) ∉ M.lattice) : v (subfieldComplexDef_14 M K m a) = 1 := by
  refine (of_weierstrass_subfield_lem M K hK hg₂ hg₃).eq_of_valuation_nnreal_lem_18 v h2 hv₂ aux_sym_8314
    (eq_of_valuation_subfield_lem M K v hg₂ hg₃ hΔ) hm (complex_iff_lem_60.not.2 ha)
    (aux_mem_lem_2111 M m a) ?_
  rw [complex_iff_lem_60]; simpa [two_mul] using h_step_30231

theorem eq_of_weierstrass_valuation_lem_3 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (aux_sym_8314 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : complexDef_31 M = 1) {m : ℕ}
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : complexComapDef M m}
    (ha : (a : ℂ) ∉ M.lattice) (h_step_30231 : 2 * (a : ℂ) ∈ M.lattice) :
    v (12 * weierstrassSubfieldComplexDef M K m a ^ 2 - ⟨M.g₂, hg₂⟩) = 1 := by
  refine (of_weierstrass_subfield_lem M K hK hg₂ hg₃).eq_of_valuation_nnreal_lem_32 v h2 hv₂ aux_sym_8314
    (eq_of_valuation_subfield_lem M K v hg₂ hg₃ hΔ) (complex_iff_lem_60.not.2 ha) ?_
  rw [complex_iff_lem_60]; simpa [two_mul] using h_step_30231

end AuxNs3019.AuxNs273
