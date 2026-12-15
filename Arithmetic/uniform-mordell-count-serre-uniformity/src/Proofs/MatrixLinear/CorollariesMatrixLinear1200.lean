module

public import Proofs.AbelianHeights.CorollariesAbelianHeights48

@[expose] public section

namespace Corollaries

private noncomputable def matrixLinearDef_1200 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) : PeriodPair where
  ω₁ := L.ω₁ / c
  ω₂ := L.ω₂ / c
  indep := LinearIndependent.pair_iff.mpr fun s t h ↦
    LinearIndependent.pair_iff.mp L.indep s t <| by
      rwa [← smul_div_assoc, ← smul_div_assoc, ← add_div, div_eq_zero_iff, or_iff_left hc]
        at h

private lemma matrix_linear_iff_lem_952 {L : PeriodPair} {c : ℂ} (hc : c ≠ 0) {z : ℂ} :
    z ∈ (matrixLinearDef_1200 L hc).lattice ↔ c * z ∈ L.lattice := by
  simp only [PeriodPair.mem_lattice, matrixLinearDef_1200]
  refine exists₂_congr fun m n ↦ ?_
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff hc, mul_comm z]

private lemma matrix_linear_eq_lem_11586 (L : PeriodPair) {c : ℂ} (hc : c ≠ 0) (n : ℕ) :
    (matrixLinearDef_1200 L hc).G n = c ^ n * L.G n := by
  let e : L.lattice ≃ (matrixLinearDef_1200 L hc).lattice :=
    { toFun l := ⟨l / c, (matrix_linear_iff_lem_952 hc).mpr <| by
        rw [mul_div_cancel₀ _ hc]; exact l.2⟩
      invFun l := ⟨c * l, (matrix_linear_iff_lem_952 hc).mp l.2⟩
      left_inv l := Subtype.ext <| mul_div_cancel₀ _ hc
      right_inv l := Subtype.ext <| mul_div_cancel_left₀ _ hc }
  rw [PeriodPair.G, PeriodPair.G, ← e.tsum_eq, ← tsum_mul_left]
  congr with l
  change ((l / c : ℂ) ^ n)⁻¹ = c ^ n * ((l : ℂ) ^ n)⁻¹
  rw [div_pow, inv_div, div_eq_mul_inv]

theorem matrix_linear_eq_lem_10074 : IsAbelianHeightsIffPred12 := by
  intro L c hc
  refine ⟨matrixLinearDef_1200 L hc, fun z ↦ matrix_linear_iff_lem_952 hc, ?_⟩
  simp only [abelianHeightsDef_48, PeriodPair.g₂, PeriodPair.g₃, matrix_linear_eq_lem_11586]
  ring

end Corollaries
