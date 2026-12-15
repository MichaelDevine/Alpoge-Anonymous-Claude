module
public import Proofs.AbelianHeights.ConvexMeasureNs62DerivEq448
public import Proofs.CoreArithmetic.ConvexMeasureNs62MvpolyPolyDiscr

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

private theorem abelian_heights_iff_lem_124 {M : PeriodPair} {m : ℕ} {a : abelianHeightsDef_68 M m} :
    a ∈ abelianHeightsDef_444 M m ↔ (a : ℂ) ∈ M.lattice :=
  Iff.rfl

private theorem abelian_heights_mem_lem_110 (M : PeriodPair) (m : ℕ) (a : abelianHeightsDef_68 M m) :
    m • a ∈ abelianHeightsDef_444 M m := by
  rw [abelian_heights_iff_lem_124]
  have h := a.2
  simp only [abelianHeightsDef_68, AddSubgroup.mem_comap, AddMonoidHom.coe_mulLeft] at h
  simpa [nsmul_eq_mul] using h

private theorem abelian_heights_eq_lem_600 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hΔ : abelianHeightsDef_48 M = 1) :
    v ((⟨M.g₂, hg₂⟩ : K) ^ 3 - 27 * ⟨M.g₃, hg₃⟩ ^ 2) = 1 := by
  have : ((⟨M.g₂, hg₂⟩ : K) ^ 3 - 27 * ⟨M.g₃, hg₃⟩ ^ 2) = 1 := by
    apply Subtype.ext
    have h_eq_hyp_3496 : ((27 : K) : ℂ) = 27 := by norm_cast
    simpa [abelianHeightsDef_48, h_eq_hyp_3496] using hΔ
  rw [this, map_one]

theorem abelian_heights_le_of_deriv_lem (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (val_fld_5076 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : abelianHeightsDef_68 M m} (ha : (a : ℂ) ∉ M.lattice) :
    v (abelianHeightsDef_320 M K m a) ≤ 1 := by
  exact (abelian_heights_prop_of_deriv_lem M K hK hg₂ hg₃).val_le_of_prime_spectrum_fin_place_lem v h2 hv₂ val_fld_5076 hm
    (abelian_heights_iff_lem_124.not.2 ha) (abelian_heights_mem_lem_110 M m a)

theorem abelian_heights_prop_of_deriv_lem_8 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (val_fld_5076 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : abelianHeightsDef_48 M = 1) {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a b : abelianHeightsDef_68 M m}
    (ha : (a : ℂ) ∉ M.lattice) (hb : (b : ℂ) ∉ M.lattice) (hab : (a : ℂ) - b ∉ M.lattice)
    (hab' : (a : ℂ) + b ∉ M.lattice) : v (abelianHeightsDef_320 M K m a - abelianHeightsDef_320 M K m b) = 1 := by
  refine (abelian_heights_prop_of_deriv_lem M K hK hg₂ hg₃).core_arithmetic_eq_lem_17072 v h2 hv₂ val_fld_5076
    (abelian_heights_eq_lem_600 M K v hg₂ hg₃ hΔ) hm (abelian_heights_iff_lem_124.not.2 ha)
    (abelian_heights_iff_lem_124.not.2 hb) (abelian_heights_mem_lem_110 M m a) (abelian_heights_mem_lem_110 M m b) ?_ ?_
  · rw [abelian_heights_iff_lem_124]; simpa using hab
  · rw [abelian_heights_iff_lem_124]; simpa using hab'

theorem abelian_heights_eq_of_deriv_lem_8 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (val_fld_5076 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : abelianHeightsDef_48 M = 1) {m : ℕ} (hm : v (m : K) = 1)
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : abelianHeightsDef_68 M m} (ha : (a : ℂ) ∉ M.lattice)
    (h_step_hyp_34306 : 2 * (a : ℂ) ∉ M.lattice) : v (derivDef_124 M K m a) = 1 := by
  refine (abelian_heights_prop_of_deriv_lem M K hK hg₂ hg₃).core_arithmetic_eq_lem_13794 v h2 hv₂ val_fld_5076
    (abelian_heights_eq_lem_600 M K v hg₂ hg₃ hΔ) hm (abelian_heights_iff_lem_124.not.2 ha)
    (abelian_heights_mem_lem_110 M m a) ?_
  rw [abelian_heights_iff_lem_124]; simpa [two_mul] using h_step_hyp_34306

theorem abelian_heights_eq_of_deriv_lem_16 (M : PeriodPair) (K : Subfield ℂ) (v : Valuation K ℝ≥0) (h2 : v 2 = 1)
    (hg₂ : M.g₂ ∈ K) (hg₃ : M.g₃ ∈ K) (hv₂ : v ⟨M.g₂, hg₂⟩ ≤ 1) (val_fld_5076 : v ⟨M.g₃, hg₃⟩ ≤ 1)
    (hΔ : abelianHeightsDef_48 M = 1) {m : ℕ}
    (hK : ∀ z, (m : ℂ) * z ∈ M.lattice → z ∉ M.lattice →
      M.weierstrassP z ∈ K ∧ M.derivWeierstrassP z ∈ K) {a : abelianHeightsDef_68 M m}
    (ha : (a : ℂ) ∉ M.lattice) (h_step_hyp_34306 : 2 * (a : ℂ) ∈ M.lattice) :
    v (12 * abelianHeightsDef_320 M K m a ^ 2 - ⟨M.g₂, hg₂⟩) = 1 := by
  refine (abelian_heights_prop_of_deriv_lem M K hK hg₂ hg₃).core_arithmetic_eq_lem_24086 v h2 hv₂ val_fld_5076
    (abelian_heights_eq_lem_600 M K v hg₂ hg₃ hΔ) (abelian_heights_iff_lem_124.not.2 ha) ?_
  rw [abelian_heights_iff_lem_124]; simpa [two_mul] using h_step_hyp_34306

end Corollaries.ConvexMeasureNs62
