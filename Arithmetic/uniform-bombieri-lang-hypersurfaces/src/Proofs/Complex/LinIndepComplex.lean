module

public import Proofs.Weierstrass.WeierstrassPrimeComplex

@[expose] public section

namespace AuxNs3019

private noncomputable def linIndepComplexDef_12 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) : PeriodPair where
  ω₁ := L.ω₁ / c
  ω₂ := L.ω₂ / c
  indep := LinearIndependent.pair_iff.mpr fun s t h ↦
    LinearIndependent.pair_iff.mp L.indep s t <| by
      rwa [← smul_div_assoc, ← smul_div_assoc, ← add_div, div_eq_zero_iff, or_iff_left hc]
        at h

private lemma aux_sym_8024 {L : PeriodPair} {c : ℂ} (hc : c ≠ 0) {z : ℂ} :
    z ∈ (linIndepComplexDef_12 L hc).lattice ↔ c * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, linIndepComplexDef_12]
  refine exists₂_congr fun m n ↦ ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hc, mul_comm z]

private lemma eq_of_complex_lem_930 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    (linIndepComplexDef_12 L hc).G n = c ^ n * L.G n := by
  let e : L.lattice ≃ (linIndepComplexDef_12 L hc).lattice :=
    { toFun l := ⟨l / c, (aux_sym_8024 hc).mpr <| by
        rw [mul_div_cancel₀ _ hc]; exact l.2⟩
      invFun l := ⟨c * l, (aux_sym_8024 hc).mp l.2⟩
      left_inv l := Subtype.ext <| mul_div_cancel₀ _ hc
      right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ hc }
  rw [PeriodPair.G, PeriodPair.G, ← e.tsum_eq, ← tsum_mul_left]
  congr with l
  change ((l / c : ℂ) ^ n)⁻¹ = c ^ n * ((l : ℂ) ^ n)⁻¹
  rw [div_pow, inv_div, div_eq_mul_inv]

theorem aux_lem_23870 : complexDef_577 := by
  intro L c hc
  refine ⟨linIndepComplexDef_12 L hc, fun z ↦ aux_sym_8024 hc, ?_⟩
  simp only [complexDef_31, PeriodPair.g₂, PeriodPair.g₃, eq_of_complex_lem_930]
  ring

end AuxNs3019
