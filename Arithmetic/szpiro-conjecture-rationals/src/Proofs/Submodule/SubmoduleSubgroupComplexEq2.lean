module
public import Proofs.Measure.MeasurableMeasureIntegral66

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real UpperHalfPlane CongruenceSubgroup Filter Topology
open scoped MatrixGroups ModularForm

theorem eq_of_complex_lem_261 {M : ℕ} {a : ℕ → ℤ} {c : ℕ} {L : PeriodPair} {k : ℕ} {w : ℂ}
    (hP : subgroupDef_36 (Gamma0 M) a c L) (hw : complexDef_462 M a c L k w) :
    ∃ (q : Fin k → SL(2, ℤ) ⧸ Gamma0 M) (ρ : Fin k → ℍ), (∀ i, ρ i ∈ ModularGroup.fd) ∧
      (∀ i, c * aux_sym_10246 a ((q i).out⁻¹ • ρ i) - w ∈ L.lattice) ∧
      ∀ i j, ∀ γ ∈ Gamma0 M, γ • ((q i).out⁻¹ • ρ i) = (q j).out⁻¹ • ρ j → i = j := by
  obtain ⟨τ, h_step_44041, h_step_35740⟩ := hw
  choose g hg using fun i => ModularGroup.exists_smul_mem_fd (τ i)
  set q : Fin k → SL(2, ℤ) ⧸ Gamma0 M := fun i => (g i : SL(2, ℤ) ⧸ Gamma0 M)
  have hmem : ∀ i, (q i).out⁻¹ * g i ∈ Gamma0 M := fun i =>
    QuotientGroup.eq.mp (QuotientGroup.out_eq' (q i))
  have aux_sym_2202 : ∀ i, (q i).out⁻¹ • (g i • τ i) = ((q i).out⁻¹ * g i) • τ i := fun i =>
    (mul_smul _ _ _).symm
  refine ⟨q, fun i => g i • τ i, hg, fun i => ?_, fun i j γ hγ hij => ?_⟩
  · rw [aux_sym_2202 i]
    have h1 := hP _ (hmem i) (τ i)
    have h2 := h_step_44041 i
    have : (c : ℂ) * aux_sym_10246 a (((q i).out⁻¹ * g i) • τ i) - w =
        c * (aux_sym_10246 a (((q i).out⁻¹ * g i) • τ i) - aux_sym_10246 a (τ i)) + (c * aux_sym_10246 a (τ i) - w) := by
      ring
    rw [this]
    exact Submodule.add_mem _ h1 h2
  · simp only [aux_sym_2202] at hij
    rw [← mul_smul] at hij
    apply h_step_35740 i j (((q j).out⁻¹ * g j)⁻¹ * (γ * ((q i).out⁻¹ * g i)))
    · exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (hmem j)) (Subgroup.mul_mem _ hγ (hmem i))
    · rw [mul_smul, hij, ← mul_smul, inv_mul_cancel, one_smul]

end AuxNs3019
