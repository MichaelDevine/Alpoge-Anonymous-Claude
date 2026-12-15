module
public import Proofs.CoreArithmetic.CoreArithmeticNs1848CoreArithmeticNs1656
public import Proofs.ArtinGalois.TensorLiouvilleTellNsArtinGaloisEq

@[expose] public section

namespace Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
open Arithmetic2.V.EffectiveForm Arithmetic2.V.MatrixLinearNs768

namespace CoreArithmeticNs394

theorem core_arithmetic_prop_lem_2460 {G G' : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (i : ℕ) (h : ∀ b, jump^[i + 1] G b ≤ G' b) :
    Lift (jump^[i] G) G' := by
  refine ⟨hG.abs_le_lem_2052 i, fun b => ?_⟩
  have hl : (jump^[i] G)^[99] b ≤ jump (jump^[i] G) b := by
    simpa using (hG.abs_le_lem_2052 i).core_arithmetic_le_lem_926 (i := 1) (by norm_num) b
  rw [← Function.iterate_succ_apply' jump i G] at hl
  exact hl.trans (h b)

end CoreArithmeticNs394

open CoreArithmeticNs394 in
theorem core_arithmetic_eq_lem_5994 (all : IsCoreArithmeticEqPred1920) : CoreArithmeticNs394 := by
  intro A hA G' hG'
  have h_step_hyp_52250 : Local2 (jump^[9] A) := hA.2.2.1 _ fun b => by simpa using hA.1.core_arithmetic_le_lem_2706 0 9 b
  exact TensorLiouvilleTellNs.artin_galois_eq_lem_9948 _ _ (core_arithmetic_prop_lem_2460 hA.1 9 hG') h_step_hyp_52250.1.1 h_step_hyp_52250.1.2.2.2.2.2.2.2.2.1
    (all A hA _ fun _ => le_rfl).1

end Arithmetic2.Variants.PolynomialRingsNs966.CoreArithmeticNs1848
