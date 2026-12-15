import Proofs.PolynomialRings.OneLead

section

noncomputable section
namespace Arithmetic2.One
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm
open Arithmetic2.V.MatrixLinearNs768.PolynomialRingsNs14 (subst)

namespace AbelianHeightsAlgebraNs

section Algebra
variable {γ ι S : Type} [CommRing S]

end Algebra

section Locus
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)

abbrev mvpolyPolyDef_50 := Σ i : Fin r, (ρ i).support

def coeffDef_2 (k : mvpolyPolyDef_50 ρ) : ℚ := (ρ k.1).coeff k.2

end Locus

section Growth

lemma core_arithmetic_le_lem_5170 (n : ℕ) : n ≤ 2 ^ 2 ^ n :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le)

lemma core_arithmetic_le_lem_5722 {p q : ℕ} (h : p ≤ q) : 2 ^ 2 ^ p ≤ 2 ^ 2 ^ q :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

lemma mono_abs_le_lem_16 (p : ℕ) : 2 ^ 2 ^ (p + 1) = 2 ^ 2 ^ p * 2 ^ 2 ^ p := by
  rw [pow_succ, pow_mul, sq]

lemma mono_abs_eq_lem_14 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x + y ≤
    2 ^ 2 ^ (p + 1) := by
  rw [mono_abs_le_lem_16]
  have : 2 ≤ 2 ^ 2 ^ p := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ 2 ^ p := Nat.pow_le_pow_right two_pos Nat.one_le_two_pow
  nlinarith

lemma abelian_heights_le_lem_24 {x y p : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (hy : y ≤ 2 ^ 2 ^ p) : x * y ≤
    2 ^ 2 ^ (p + 1) := by
  rw [mono_abs_le_lem_16]
  exact Nat.mul_le_mul hx hy

lemma abelian_heights_le_lem_76 {x e p q : ℕ} (hx : x ≤ 2 ^ 2 ^ p) (he : e ≤ 2 ^ q) : x ^ e ≤ 2 ^ 2 ^ (p + q) := by
  calc x ^ e ≤ (2 ^ 2 ^ p) ^ e := Nat.pow_le_pow_left hx e
    _ ≤ (2 ^ 2 ^ p) ^ 2 ^ q := Nat.pow_le_pow_right (by positivity) he
    _ = 2 ^ 2 ^ (p + q) := by rw [← pow_mul, ← pow_add]

lemma abelian_heights_le_lem_1134 (L K l : ℕ) :
    2 ^ (l + 1) + (K * (2 ^ 2 ^ L + 1) ^ K + (2 ^ 2 ^ L + 1)) + 2 ≤ 2 ^ 2 ^ (L + K + l + 5) := by
  have one : ∀ p, 1 ≤ 2 ^ 2 ^ p := fun p => Nat.one_le_two_pow
  have hD : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1) := mono_abs_eq_lem_14 le_rfl (one L)
  have h_ne_zero_hyp_1494 : (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K) := abelian_heights_le_lem_76 hD (Nat.lt_two_pow_self).le
  have hK : K ≤ 2 ^ 2 ^ (L + 1 + K) := (core_arithmetic_le_lem_5170 K).trans (core_arithmetic_le_lem_5722 (by omega))
  have h1 : K * (2 ^ 2 ^ L + 1) ^ K ≤ 2 ^ 2 ^ (L + 1 + K + 1) := abelian_heights_le_lem_24 hK h_ne_zero_hyp_1494
  have h2 : 2 ^ 2 ^ L + 1 ≤ 2 ^ 2 ^ (L + 1 + K + 1) := hD.trans (core_arithmetic_le_lem_5722 (by omega))
  have hg := (mono_abs_eq_lem_14 h1 h2).trans (core_arithmetic_le_lem_5722 (p := L + 1 + K + 1 + 1) (q := L + K + l + 3)
      (by omega))
  have ha : 2 ^ (l + 1) ≤ 2 ^ 2 ^ (L + K + l + 3) :=
    (Nat.pow_le_pow_right two_pos (Nat.lt_two_pow_self).le).trans (core_arithmetic_le_lem_5722 (by omega))
  have h_le_hyp_8424 := mono_abs_eq_lem_14 ha hg
  have htwo : 2 ≤ 2 ^ 2 ^ (L + K + l + 3 + 1) := (core_arithmetic_le_lem_5170 2).trans (core_arithmetic_le_lem_5722 (by omega))
  exact mono_abs_eq_lem_14 h_le_hyp_8424 htwo

lemma core_arithmetic_le_lem_2330 (h_le_hyp_5482 : IsCoreArithmeticLePred296) (l g Z : ℕ) (IsConvexMeasureExistsPred82 : 2 ^ (l + 1) + g + 2 ≤ 2 ^ 2 ^ Z) :
    (coreArithmeticDef_1626 (2 ^ (l + 1)))^[9 ^ 8] g ≤ 2 ^ 2 ^ (Z + (l + 5) * (2 * 9 ^ 8)) := by
  refine ((h_le_hyp_5482 _).2.1 _ g).trans (abelian_heights_le_lem_76 IsConvexMeasureExistsPred82 ?_)
  rw [pow_mul (2 : ℕ) (l + 5)]
  refine Nat.pow_le_pow_left ?_ _
  have : 1 ≤ 2 ^ (l + 1) := Nat.one_le_two_pow
  have h : 2 ^ (l + 5) = 16 * 2 ^ (l + 1) := by
    rw [show l + 5 = (l + 1) + 4 by omega, pow_add]; ring
  omega

lemma core_arithmetic_le_lem_6780 (K k L : ℕ) (hk : 0 < k) :
    let l := 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)
    L + K + l + 5 + (l + 5) * (2 * 9 ^ 8) + 2 ≤ wittSubspaceDef_372 K k L := by
  intro l
  set P := k * (K + 1) ^ 3 * (L + 1) with hP
  have hP1 : 1 ≤ P := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hLP : L ≤ P := by
    have : 1 ≤ k * (K + 1) ^ 3 := Nat.one_le_iff_ne_zero.mpr (by positivity)
    nlinarith
  have hKP : K ≤ P := by
    have h1 : K + 1 ≤ (K + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
    have h2 : (K + 1) ^ 3 ≤ P := by
      rw [hP]
      exact (Nat.le_mul_of_pos_left _ hk).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos L))
    omega
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * ((K + 1) * (L + 1)) := by nlinarith
  have hl : l ≤ 4100 * P := by
    calc l ≤ 100 * k * (K + 1) ^ 2 * (41 * ((K + 1) * (L + 1))) := Nat.mul_le_mul_left _ hy
      _ = 4100 * P := by rw [hP]; ring
  have hN : wittSubspaceDef_372 K k L = 10 ^ 12 * P := by rw [wittSubspaceDef_372, hP]; ring
  rw [hN]
  norm_num
  omega

lemma abelian_heights_le_lem_518 (K k L : ℕ) (h_lt_hyp_880 : k ≤ 2 ^ L) :
    (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + 2 ^ L + 10 * K + 20) ≤
      2 ^ (2 * L + 4 * K + 40) := by
  have h2 : 2 ^ (2 * L + 4 * K + 40) = 2 ^ 40 *
      (2 ^ L * 2 ^ L * (2 ^ K * 2 ^ K * (2 ^ K * 2 ^ K))) := by ring
  set A := 2 ^ L with hA
  set B := 2 ^ K with hB
  have hA1 : L + 1 ≤ A := Nat.lt_two_pow_self
  have hB1 : K + 1 ≤ B := Nat.lt_two_pow_self
  rw [h2]
  have hy : 2 * L + 4 * K + 40 + K + 1 ≤ 41 * (A * B) := by nlinarith
  have core_arithmetic_eq_lem_1694 : (K + 1) ^ 2 ≤ B * B := by nlinarith
  have step : 100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1) ≤
      100 * A * (B * B) * (41 * (A * B)) :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ h_lt_hyp_880) core_arithmetic_eq_lem_1694) hy
  have h_step_hyp_47216 : A + 10 * K + 20 ≤ 31 * (A * B) := by nlinarith
  calc (K + 1) * (2 * (100 * k * (K + 1) ^ 2 * (2 * L + 4 * K + 40 + K + 1)) + A + 10 * K + 20)
      ≤ B * (2 * (100 * A * (B * B) * (41 * (A * B))) + 31 * (A * B)) := by
        apply Nat.mul_le_mul hB1; omega
    _ ≤ 2 ^ 40 * (A * A * (B * B * (B * B))) := by
        have : 1 ≤ A := by omega
        have : 1 ≤ B := by omega
        have : A * B ≤ A * A * (B * B * B) := by
          have : 1 ≤ A * (B * B) := Nat.one_le_iff_ne_zero.mpr (by positivity)
          nlinarith
        nlinarith

end Growth

section WittSubspaceWeightNs6
variable {s r : ℕ} (ρ : Fin r → MvPolynomial (Fin s ⊕ Fin r) ℤ)

end WittSubspaceWeightNs6

end AbelianHeightsAlgebraNs

end Arithmetic2.One
