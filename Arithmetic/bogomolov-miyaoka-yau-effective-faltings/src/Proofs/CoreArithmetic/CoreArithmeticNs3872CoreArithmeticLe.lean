import Proofs.WittSubspace.CoreArithmeticNs3872PrimeEqPred134

open scoped ENNReal
noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
open PlacedTensorLiouville NumberField Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854 Arithmetic2.AllDegreesForm.CoreArithmeticNs134

namespace CoreArithmeticNs1270

theorem core_arithmetic_le_lem_1334 {a b c e : ℝ≥0∞} (h : a ≤ b + c + e) (hb : b ≠ ∞) (hc : c ≠ ∞) (he : e ≠ ∞) :
    a.toReal ≤ b.toReal + c.toReal + e.toReal := by
  rw [← ENNReal.toReal_add hb hc]
  exact ENNReal.toReal_le_add h (ENNReal.add_ne_top.2 ⟨hb, hc⟩) he

theorem matrix_ne_of_prime_lem {A₀ : MatrixLinearNs110} {F : Type} [Field F] [NumberField F] (B : CoreArithmeticNs2482 A₀ F)
    (ℓ : Nat.Primes) {a : 𝓞 F} (ha : a ≠ 0) (U V : B.M.Sub Unit) :
    (B.pl ℓ).T.rel (B.IsPolynomialRingsExistsPred102 ℓ U) (B.IsPolynomialRingsExistsPred102 ℓ V ⊔ B.op ℓ (Matrix.of fun _ _ : Unit => a) (B.pl ℓ).T.o) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (MatrixLinearNs938.convex_measure_le_lem_3936 _ _ le_sup_right)
  rw [B.prime_ne_zero_fld ℓ a U ha]
  exact ENNReal.ofReal_ne_top

end CoreArithmeticNs1270

open CoreArithmeticNs1270 in
theorem core_arithmetic_eq_lem_25364 : CoreArithmeticNs2180 → CoreArithmeticNs1270 := by
  intro h A ℓ a U U' V ha hU hU'
  unfold CoreArithmeticNs2482.IsCoreArithmeticNePred24 CoreArithmeticNs2482.matrixPrimeDef_8
  exact core_arithmetic_le_lem_1334 (CoreArithmeticNs3746.core_arithmetic_le_lem_5900 _ _ _ _)
    (matrix_ne_of_prime_lem A.B ℓ ha U V) (matrix_ne_of_prime_lem A.B ℓ ha U' V) ((h A U U' hU hU').1 ℓ)

end Arithmetic2.AllDegreesForm.CoreArithmeticNs134.CoreArithmeticNs3872
