import Proofs.AbelianHeights.CoreArithmeticNs750AbelianHeightsStruct220

noncomputable section
namespace Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
open MvPolynomial NumberField Module Matrix Height Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm Arithmetic2.V.SharpForm
open Fintype (card)

private theorem polynomial_rings_eq_lem_1460 (a β : ℕ) :
    absDef_278 a β = 2 ^ (4096 * ((a + 11) ^ 163 * (β + 1) + 6)) := by
  rw [absDef_278, polynomialRingsDef_442, wittSubspaceDef_326, Nat.log_pow (by norm_num), ← pow_mul]
  generalize (a + 11) ^ 163 * (β + 1) = E
  exact congrArg (2 ^ ·) (by ring)

private theorem polynomial_rings_le_lem_526 (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ 2 ^ (β + 6 * a + 6) := by
  have ht : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
  have h1 : a ^ 2 ≤ (2 ^ a) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have h2 : a ^ 2 + 4 ≤ 4 * (2 ^ a) ^ 2 := by nlinarith
  have h3 : (a ^ 2 + 4) ^ 2 ≤ (4 * (2 ^ a) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
  have he : 2 ^ (β + 6 * a + 6) = 2 ^ (β + 2) * (2 ^ a) ^ 2 * (4 * (2 ^ a) ^ 2) ^ 2 := by
    rw [show β + 6 * a + 6 = (β + 2) + 2 * a + (4 + 4 * a) by ring, pow_add, pow_add]
    ring
  rw [he]
  exact Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h3

private theorem polynomial_rings_le_lem_1036 (a β : ℕ) :
    2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 ≤ absDef_278 a β := by
  refine (polynomial_rings_le_lem_526 a β).trans ?_
  rw [polynomial_rings_eq_lem_1460]
  refine Nat.pow_le_pow_right (by norm_num) ?_
  set E := (a + 11) ^ 163 * (β + 1)
  have h1 : a + 11 ≤ (a + 11) ^ 163 := Nat.le_self_pow (by norm_num) _
  have h2 : a + β + 11 ≤ E := by
    have : (a + 11) * (β + 1) ≤ E := Nat.mul_le_mul h1 le_rfl
    nlinarith
  omega

private theorem polynomial_rings_le_lem_282 (A L : ℕ) (hL : 0 < L) : L + sumDef_256 A 1 + sumDef_256 A 1 ≤ sumDef_256 A 9 * L := by
  unfold sumDef_256
  set c := 1000 * (A + 1)
  have hc : 1000 ≤ c := by omega
  have h_dvd_hyp_98 : 3 ≤ c ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) c |>.trans' hc)
  have h_eq_hyp_32 : c ^ 9 = c * c ^ 8 := by ring
  rw [pow_one, h_eq_hyp_32]
  have : c * 3 ≤ c * c ^ 8 := Nat.mul_le_mul le_rfl h_dvd_hyp_98
  nlinarith

private theorem polynomial_rings_prop_lem_1114 (hR : MvpolyPolySumStruct8) (𝒢 : Germ ℚ) (a β X L : ℕ) (J : ℝ)
    (hD : 𝒢.IsMatrixLinearPropPred40 (absDef_278 a β) X L (depth a β * L) J) :
    𝒢.IsMatrixLinearPropPred40 (absDef_278 a β) X (L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 1)
      (sumDef_10 (a ^ 2 + 1) (absDef_278 a β) * (L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 1)) J := by
  have ⟨hs, h_le_hyp_11758, hL, _⟩ := hD
  refine ((hR ℚ 𝒢 (absDef_278 a β) X L).2.2.2.2.2.2 _ J hD).2 _ _ _ hs (by omega) (by omega) |>.1 ?_
  unfold depth
  calc sumDef_10 (a ^ 2 + 1) (absDef_278 a β) * (L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 1)
      ≤ sumDef_10 (a ^ 2 + 1) (absDef_278 a β) * (sumDef_256 (absDef_278 a β) 9 * L) :=
        Nat.mul_le_mul le_rfl (polynomial_rings_le_lem_282 _ L hL)
    _ = sumDef_256 (absDef_278 a β) 9 * sumDef_10 (a ^ 2 + 1) (absDef_278 a β) * L := by ring

theorem polynomial_rings_eq_lem_1110 : IsLinIndepExpLePred := by
  intro hR hF 𝒢 a β X L N J f₀ ha hs hD primeDef_116 h_step_hyp_9506
  have hk := polynomial_rings_le_lem_1036 a β
  have core_arithmetic_exists_lem_758 : 0 < 2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2 := by positivity
  have h := hF 𝒢 (a ^ 2) (absDef_278 a β) (2 ^ (β + 2) * a ^ 2 * (a ^ 2 + 4) ^ 2) X
    (L + sumDef_256 (absDef_278 a β) 1 + sumDef_256 (absDef_278 a β) 1) J (Fin N) f₀ hs core_arithmetic_exists_lem_758 hk (polynomial_rings_prop_lem_1114 hR 𝒢 a β X L J hD)
    primeDef_116 h_step_hyp_9506
  convert h using 2
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  push_cast
  field_simp

end Arithmetic2.V.SharpForm.CoreArithmeticNs1890.CoreArithmeticNs750
