module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticEq
public import Proofs.ArtinGalois.CoreArithmeticNs3310WittSubspaceMvpoly
public import Proofs.AbelianHeights.FieldWittSubspaceMvpoly
public import Proofs.AbelianHeights.EffectiveFormLogHeightFinrank

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm

namespace CoreArithmeticNs2490

theorem core_arithmetic_le_lem_4946 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (i : ℕ) : Lift (jump^[i] G) (jump^[i + 1] G) := by
  refine ⟨hG.abs_le_lem_2052 i, fun b => ?_⟩
  have h : (jump^[i] G)^[99] b ≤ jump (jump^[i] G) b := by
    simpa using (hG.abs_le_lem_2052 i).core_arithmetic_le_lem_926 (i := 1) (by norm_num) b
  rw [Function.iterate_succ_apply' jump i G]
  exact h

theorem core_arithmetic_prop_lem_2460 {G G' : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (i : ℕ) (h : ∀ b, jump^[i + 1] G b ≤ G' b) :
    Lift (jump^[i] G) G' :=
  ⟨hG.abs_le_lem_2052 i, fun b => ((core_arithmetic_le_lem_4946 hG i).2 b).trans (h b)⟩

end CoreArithmeticNs2490

open CoreArithmeticNs2490 in
theorem core_arithmetic_eq_lem_9018 (size : IsCoreArithmeticEqPred2182) (all : IsCoreArithmeticEqPred2134) : CoreArithmeticNs2490 := by
  intro G hG hC G' hG'
  have hS : ∀ i, PolynomialRingsNs10.CoreArithmeticNs134 (jump^[i + 3] G) := fun i =>
    size G hG hC _ fun b => by simpa [Nat.add_comm] using hG.core_arithmetic_le_lem_2706 3 i b
  have hQ : IsSumLePred28 (jump^[6] G) := finrank_lt_lem_22 _ _ (core_arithmetic_le_lem_4946 hG 5)
  have hR : Field.IsSumExistsPred92 (jump^[7] G) :=
    Field.abelian_heights_mem_lem_28 _ _ (core_arithmetic_le_lem_4946 hG 6) (hS 3) hQ
  exact CoreArithmeticNs3310.artin_galois_eq_lem_2486 _ _ (core_arithmetic_prop_lem_2460 hG 7 hG') (hS 4) hR (all G hG hC _ fun _ => le_rfl).1

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
