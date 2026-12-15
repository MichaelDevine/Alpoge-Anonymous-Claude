import Proofs.CoreArithmetic.PolynomialRingsNs232CoreArithmeticNs2616
import Proofs.CoreArithmetic.WittSubspaceNs82CoreArithmeticExists
import Proofs.CoreArithmetic.CoreArithmeticNs156ComputableEq776
import Proofs.CoreArithmetic.Arithmetic2CoreArithmetic326

namespace Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
open Arithmetic2.WittSubspaceNs82

namespace CoreArithmeticNs2616

private lemma core_arithmetic_le_lem_6178 (k : ℕ) : 32 * (k + 1) ^ 2 ≤ blockSize k := by
  unfold blockSize
  have h : 0 < primitiveElementConstant k := by unfold primitiveElementConstant; positivity
  calc 32 * (k + 1) ^ 2 = 32 * (k + 1) ^ 2 * 1 := (mul_one _).symm
    _ ≤ 32 * (k + 1) ^ 2 * (cRel k k + normFormConstant k + primitiveElementConstant k) := Nat.mul_le_mul_left _ (by omega)

private lemma core_arithmetic_le_lem_930 {c d m k : ℕ} (hc : c ≤ k) (hd : d + 1 ≤ k) (hm : m + 1 ≤ k) :
    c * (d + 1) + m + 1 ≤ blockSize k := by
  have h1 : c * (d + 1) ≤ k * k := Nat.mul_le_mul hc hd
  have h2 := core_arithmetic_le_lem_6178 k
  nlinarith

end CoreArithmeticNs2616

open CoreArithmeticNs2616 in
theorem abs_eq_lem_856 : CoreArithmeticNs2616 := by
  intro B hB d q t hq
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact finrank_le_lem_70 _ _ _
  obtain ⟨-, h2, -, h4, h5, -, -, -, -⟩ :=
    core_arithmetic_le_lem_840 (CoreArithmeticNs156.wittSubspaceDef_768 q) (coreArithmeticDef_2128 q t) (coreArithmeticDef_1082 q t) d q t hd hq
  have hcard : Fintype.card (WittSubspaceNs82.CoreArithmeticNs2806 (wittSubspaceDef_336 q t)) = wittSubspaceDef_336 q t ^ 2 + 10 := by simp; ring
  change Fintype.card (WittSubspaceNs82.CoreArithmeticNs2806 (wittSubspaceDef_336 q t)) ≤ polynomialRingsDef_208 d q t at h2
  change d + 1 ≤ polynomialRingsDef_208 d q t at h4
  change coreArithmeticDef_2128 q t + 1 ≤ polynomialRingsDef_208 d q t at h5
  have ha : polynomialRingsDef_356 d q t ≤ blockSize (polynomialRingsDef_208 d q t) := core_arithmetic_le_lem_930 (hcard ▸ h2) h4 h5
  have hda : ∀ c : ℕ, c ≤ wittSubspaceDef_336 q t ^ 2 + 10 → c * d ≤ polynomialRingsDef_356 d q t := fun c hc => by
    unfold polynomialRingsDef_356; nlinarith
  refine core_arithmetic_exists_of_log_surj_lem wittSubspaceDef_410 core_arithmetic_eq_lem_20340 WittSubspaceNs1056.core_arithmetic_eq_lem_21770 witt_subspace_eq_lem_310 (CoreArithmeticNs156.wittSubspaceDef_768 q) (coreArithmeticDef_2128 q t) (coreArithmeticDef_1082 q t) d q t
    _ _ hd hq (CoreArithmeticNs156.computable_eq_lem_776 q _) ?_
  change MvpolyPolyDiscrStruct4 d (WittSubspaceNs82.CoreArithmeticNs2806 (wittSubspaceDef_336 q t)) (Fin 5) (coreArithmeticDef_2128 q t + 1) (d + 1) (polynomialRingsDef_208 d q t)
    (B (polynomialRingsDef_356 d q t) (blockSize (polynomialRingsDef_208 d q t)))
    ((B (polynomialRingsDef_356 d q t) (blockSize (polynomialRingsDef_208 d q t)) + 1) * blockSize (polynomialRingsDef_208 d q t))
  exact core_arithmetic_prop_lem_326.2 d _ _ _ _ _ _ _ h2 (by rw [Fintype.card_fin]; omega) (by omega) (Nat.succ_pos _) h5 h4
    (hB _ _ _ _ _ _ _
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact hda _ le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hda 5 (by omega))
      (by rw [Fintype.card_unit]; unfold polynomialRingsDef_356; omega) (Nat.succ_pos _)
      (by unfold polynomialRingsDef_356; omega) (by unfold polynomialRingsDef_356; nlinarith) ha)

end Arithmetic2.Variants.ExplicitInequalities.CoreArithmeticNs748.PolynomialRingsNs232
