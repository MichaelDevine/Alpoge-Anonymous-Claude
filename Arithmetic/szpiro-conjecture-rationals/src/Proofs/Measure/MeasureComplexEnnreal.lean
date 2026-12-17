module
public import Proofs.Measure.MeasureComplexEnnrealSubset
public import Proofs.Measure.MeasureComplexEnnreal2
public import Proofs.Measure.MeasurableMeasureIntegralLe26

@[expose] public section

namespace AuxNs3019

open aux_sym_4157 Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem aux_lem_5526 : auxDef_2236 := by
  intro hE hO hC hA hL hT M f a c L hM hc ha hf hP
  obtain ⟨B, hBc, hB⟩ := hC M f a c L hM hc ha hf hP
  set K : ℝ := 4 * π ^ 2 * (c : ℝ) ^ 2 * integralComplexNormDef_2 f with hK
  have h_step_1965 : 0 < complexDef_387 L := (hL L (fun _ => 0) 0 aemeasurable_const).2.2
  have key : ∀ (k : ℕ) (w₀ : ℂ), complexDef_462 M a c L k w₀ → (k : ℝ) * complexDef_387 L ≤ K := by
    intro k w₀ h₀
    have hsub : Bᶜ ⊆ {w | complexDef_462 M a c L k w} :=
      subset_of_complex_lem_8 (hO M f a c L k hM hc ha hf) ⟨w₀, h₀⟩ hBc
        (hB k)
    exact le_of_complex_lem_37 hE hA hL hT f hM hc ha hf hP hBc fun w hw => hsub hw
  have hK0 : 0 ≤ K / complexDef_387 L := by
    have h0 : complexDef_462 M a c L 0 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have := key 0 0 h0
    simp only [Nat.cast_zero, zero_mul] at this
    positivity
  set N : ℕ := ⌊K / complexDef_387 L⌋₊ with hN
  have hle : ∀ w : ℂ, {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
      ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * aux_sym_10246 a τ - w ∈ L.lattice}.encard ≤ N := by
    intro w
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ((N + 1 : ℕ) : ℕ∞) ≤ {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
        ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * aux_sym_10246 a τ - w ∈ L.lattice}.encard := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt hlt
    have h2 := key (N + 1) w (of_complex_lem_388 h1)
    have h3 : ((N + 1 : ℕ) : ℝ) ≤ K / complexDef_387 L := by
      rw [le_div_iff₀ h_step_1965]
      exact h2
    have h4 := Nat.lt_floor_add_one (K / complexDef_387 L)
    push_cast at h3 h4
    linarith
  have hD : subgroupComplexISupDef (Gamma0 M) a c L ≤ N := iSup_le hle
  have htop : subgroupComplexISupDef (Gamma0 M) a c L ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hD
  refine ⟨(subgroupComplexISupDef (Gamma0 M) a c L).toNat, (ENat.natCast_toNat htop).symm, ?_⟩
  have hDN : (subgroupComplexISupDef (Gamma0 M) a c L).toNat ≤ N := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat htop]
    exact hD
  calc ((subgroupComplexISupDef (Gamma0 M) a c L).toNat : ℝ) * complexDef_387 L
      ≤ (N : ℝ) * complexDef_387 L := by gcongr
    _ ≤ K / complexDef_387 L * complexDef_387 L := by
      gcongr
      exact Nat.floor_le hK0
    _ = K := div_mul_cancel₀ K h_step_1965.ne'

end AuxNs3019
