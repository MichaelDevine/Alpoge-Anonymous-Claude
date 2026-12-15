import Proofs.CoreArithmetic.CoreArithmeticUnitPart43
import Proofs.PolynomialRings.PolynomialRingsNs410MatrixLinearGen
import Proofs.CoreArithmetic.KCombinatoricsGraphNs470
import Proofs.SchemesCurves.TMatrixLinear666
import Proofs.CoreArithmetic.ArtinGaloisNs790NormEqPred2
import Proofs.CoreArithmetic.CoreArithmeticNs2384PrimeNormExists
import Proofs.PolynomialRings.KPolynomialRingsMem
import Proofs.CombinatoricsGraph.CoreArithmeticNs2794ZmodPrime10
import Proofs.SchemesCurves.TSchemesCurves650
import Proofs.SchemesCurves.SchemesCurvesNs36SuppCoeff
import Mathlib

namespace PolynomialRingsNs410

open Matrix MvPolynomial
variable {k : Type} [Field k] {r : ℕ} {e : ℚ → k}
namespace WittSubspaceNs1148

theorem tensorLiouvilleDef_6 {I : Type} {P : MvPolynomial (I ⊕ I) k} {s t : ℕ}
    (h : IsWeightedHomogeneous (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) P (s, t))
    (c : k) (u v : I → k) : eval (Sum.elim (c • u) v) P = c ^ s * eval (Sum.elim u v) P := by
  have key : ∀ m : I ⊕ I →₀ ℕ, (m.prod fun i n => Sum.elim (c • u) v i ^ n) =
      c ^ (Finsupp.weight (Sum.elim (fun _ => (1, 0)) fun _ => (0, 1) : _ → ℕ × ℕ) m).1 *
        m.prod fun i n => Sum.elim u v i ^ n := fun m => by
    induction m using Finsupp.induction_linear with
    | zero => simp
    | add m m' a b =>
      rw [map_add, Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _,
        Finsupp.prod_add_index' (by simp) fun _ _ _ => pow_add _ _ _, a, b, Prod.fst_add, pow_add]
      ring
    | single s n => rcases s with s | s <;> simp [Finsupp.weight_single, mul_pow]
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have := key m
  rw [h (mem_support_iff.1 hm)] at this
  exact (congrArg _ this).trans (mul_left_comm _ _ _)

end WittSubspaceNs1148

open WittSubspaceNs1148
end PolynomialRingsNs410
