module
public import Proofs.ConvexMeasure.CorollariesConvexMeasureSubset
public import Proofs.ConvexMeasure.CorollariesConvexMeasureNcard
public import Proofs.ConvexMeasure.CorollariesConvexMeasureLePart4

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

theorem convex_measure_eq_lem_1318 : IsConvexMeasureEqPred36 := by
  intro hE hO hC hA hL hT M f a c L hM hc ha hf hP
  obtain ⟨B, hBc, hB⟩ := hC M f a c L hM hc ha hf hP
  set K : ℝ := 4 * π ^ 2 * (c : ℝ) ^ 2 * normSumIntegralDef f with hK
  have h_step_hyp_2292 : 0 < absDef_354 L := (hL L (fun _ => 0) 0 aemeasurable_const).2.2
  have key : ∀ (k : ℕ) (w₀ : ℂ), IsConvexMeasureExistsPred116 M a c L k w₀ → (k : ℝ) * absDef_354 L ≤ K := by
    intro k w₀ h₀
    have hsub : Bᶜ ⊆ {w | IsConvexMeasureExistsPred116 M a c L k w} :=
      convex_measure_subset_lem_32 (hO M f a c L k hM hc ha hf) ⟨w₀, h₀⟩ hBc
        (hB k)
    exact convex_measure_le_lem_1148 hE hA hL hT f hM hc ha hf hP hBc fun w hw => hsub hw
  have hK0 : 0 ≤ K / absDef_354 L := by
    have h0 : IsConvexMeasureExistsPred116 M a c L 0 0 := ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    have := key 0 0 h0
    simp only [Nat.cast_zero, zero_mul] at this
    positivity
  set N : ℕ := ⌊K / absDef_354 L⌋₊ with hN
  have hle : ∀ w : ℂ, {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
      ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * abelianHeightsDef_800 a τ - w ∈ L.lattice}.encard ≤ N := by
    intro w
    by_contra hlt
    rw [not_le] at hlt
    have h1 : ((N + 1 : ℕ) : ℕ∞) ≤ {x : MulAction.orbitRel.Quotient (Gamma0 M) ℍ |
        ∃ τ : ℍ, Quotient.mk'' τ = x ∧ c * abelianHeightsDef_800 a τ - w ∈ L.lattice}.encard := by
      rw [Nat.cast_add, Nat.cast_one]
      exact Order.add_one_le_of_lt hlt
    have h2 := key (N + 1) w (convex_measure_prop_of_ncard_abs_lem h1)
    have h3 : ((N + 1 : ℕ) : ℝ) ≤ K / absDef_354 L := by
      rw [le_div_iff₀ h_step_hyp_2292]
      exact h2
    have h4 := Nat.lt_floor_add_one (K / absDef_354 L)
    push_cast at h3 h4
    linarith
  have hD : IsNcardAbsExistsPred38 (Gamma0 M) a c L ≤ N := iSup_le hle
  have htop : IsNcardAbsExistsPred38 (Gamma0 M) a c L ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top N) hD
  refine ⟨(IsNcardAbsExistsPred38 (Gamma0 M) a c L).toNat, (ENat.natCast_toNat htop).symm, ?_⟩
  have hDN : (IsNcardAbsExistsPred38 (Gamma0 M) a c L).toNat ≤ N := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat htop]
    exact hD
  calc ((IsNcardAbsExistsPred38 (Gamma0 M) a c L).toNat : ℝ) * absDef_354 L
      ≤ (N : ℝ) * absDef_354 L := by gcongr
    _ ≤ K / absDef_354 L * absDef_354 L := by
      gcongr
      exact Nat.floor_le hK0
    _ = K := div_mul_cancel₀ K h_step_hyp_2292.ne'

end Corollaries
