import Proofs.PolynomialRings.WArtinGaloisNs2734
import Proofs.CombinatoricsGraph.CombinatoricsGraphNs196Mem
set_option autoImplicit false

namespace UniformPoints2.PolynomialRingsNs2306.W
open UniformPoints2.W ChevalleyThm.MvPolynomialC

theorem artinGaloisDef (K d : ℕ) (h : d + 1 ≤ K) (i : ℕ) : AbelianHeightsNs314 6 (4 * i) K (numBound K (fun _ => d + 1) i) ∧ AbelianHeightsNs314 6 (4 * i) K (degBound K (fun _ => d + 1) i) := by
  induction i with
  | zero =>
    rw [numBound_zero, degBound_zero]
    exact ⟨.coreArithmeticDef_56, .coreArithmeticDef_56⟩
  | succ i ih =>
    have a : AbelianHeightsNs314 6 (4 * i + 1 + 1) K (numBound K (fun _ => d + 1) (i + 1)) := by
      rw [numBound_succ]
      exact (ih.1.mul ih.2).mul (.coreArithmeticDef_56 h)
    refine ⟨a.mono (by omega), ?_⟩
    rw [degBound_succ]
    exact ((a.pow a).mul (ih.2.mono (by omega))).mono (by omega)

theorem rel : UniformPoints2.W.MvpolyPolyStruct108 := by
  refine ⟨fun σ => (σ + 1) * degBound ((σ + 1) ^ σ + 1 + (σ + 1)) (fun _ => σ + 2) (σ + 1), fun σ => ?_,
    fun _ _ _ _ _ _ hN X L _ _ ξ a b c h ha hb => UniformPoints2.CombinatoricsGraphNs196.ideal_exists_of_prime_lem hN X L ξ a b c h ha hb⟩
  have a : AbelianHeightsNs314 (6 + 1) 4 σ ((σ + 1) ^ σ + 1 + (σ + 1)) := AbelianHeightsNs314.add (j := 3) (.computable_eq_lem_30 (j := 2) (.pow (j := 1) (.computable_eq_lem_30 (j := 0) .coreArithmeticDef_56) .coreArithmeticDef_56)) (.computable_eq_lem_30 (j := 2) .coreArithmeticDef_56)
  have b : AbelianHeightsNs314 (6 + 1) 4 σ (4 * (σ + 1)) := AbelianHeightsNs314.mul (j := 3) (.abelian_heights_le_lem_14 (j := 2)) (.computable_eq_lem_30 (j := 2) .coreArithmeticDef_56)
  have c := AbelianHeightsNs314.abs_le_lem_10 (artinGaloisDef ((σ + 1) ^ σ + 1 + (σ + 1)) (σ + 1) (Nat.add_comm 1 (σ + 1) ▸ Nat.add_le_add_right (Nat.le_add_left 1 _) (σ + 1)) (σ + 1)).2 a b
  exact (AbelianHeightsNs314.mul (j := 6) (.computable_eq_lem_30 (j := 5) .coreArithmeticDef_56) c).mono
end UniformPoints2.PolynomialRingsNs2306.W
