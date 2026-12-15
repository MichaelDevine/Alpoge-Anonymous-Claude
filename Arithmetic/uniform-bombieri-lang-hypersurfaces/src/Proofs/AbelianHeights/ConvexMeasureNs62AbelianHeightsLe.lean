module
public import Proofs.ArtinGalois.ConvexMeasureNs62FinrankLe12
public import Proofs.ArtinGalois.ConvexMeasureNs62MatrixLinear1008
public import Proofs.ArtinGalois.ConvexMeasureNs62ArtinGaloisEqPart5

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open Corollaries AbcStatement NumberField Module Matrix
open scoped MatrixGroups Classical

theorem abelian_heights_le_of_finrank_matrix_lem {B : ℕ → ℕ} (hB : FinrankStruct136 B) {F : Type} [Field F]
    [NumberField F] {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) (hW : IsAbelianHeightsExistsPred52 W) {p : ℕ} [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W} (he : IsInjZmodEqZeroPred W p e)
    (H : Subgroup (GL (Fin 2) (ZMod p))) {v : Fin 2 → ZMod p} (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (hH : ∀ g ∈ H, ∃ c : ZMod p, (g : Matrix (Fin 2) (Fin 2) (ZMod p)) *ᵥ v = c • v) {m : ℕ}
    (hm : finrank ℚ F * (H.comap (matrixZmodDef_40 he)).index ≤ m) : p ≤ B m := by
  classical
  obtain ⟨E, hEfin, hE⟩ := artin_galois_le_of_prime_zmod_lem_4 he
  have h_log_sum_mem_hyp_16 : E.fixingSubgroup ≤ H.comap (matrixZmodDef_40 he) := fun σ hσ => by
    have h1 : matrixZmodDef_40 he σ = 1 := MonoidHom.mem_ker.mp (hE hσ)
    rw [Subgroup.mem_comap, h1]
    exact H.one_mem
  obtain ⟨F', h_step_hyp_15830, h_step_hyp_29088, h_step_hyp_23928⟩ := finrank_le_lem_12 E _ h_log_sum_mem_hyp_16
  have h_step_hyp_45388 : p • v = 0 := by
    ext i
    simp
  have hT : addOrderOf (e v) = p := by
    rw [addOrderOf_injective e he.1 v]
    exact addOrderOf_eq_prime h_step_hyp_45388 core_arithmetic_eq_lem_15176
  have hstab : ∀ σ ∈ F'.fixingSubgroup, schemesCurvesDef_452 W σ (e v) ∈ AddSubgroup.zmultiples (e v) := by
    intro σ hσ
    obtain ⟨c, hc⟩ := hH _ (h_step_hyp_23928 hσ)
    refine AddSubgroup.mem_zmultiples_iff.mpr ⟨(c.val : ℤ), ?_⟩
    rw [matrix_zmod_eq_lem_22 he σ v, hc, natCast_zsmul, ← map_nsmul,
      ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  have key := artin_galois_le_of_finrank_lem_8 hB hΔ hW F' (e v) hstab
    (le_trans (Nat.mul_le_mul_left _ h_step_hyp_29088) hm)
  rwa [hT] at key

end Corollaries.ConvexMeasureNs62
