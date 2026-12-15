module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart3
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisSum

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

variable {x : F} (hx : IsDerivCoeffExistsPred2 k x)
include hx

private theorem artin_galois_eq_lem_464 {y : F} (hy : y ≠ 0) (hd : matrixLinearDef_196 k x y = 1) (b : CoreArithmeticNs226 k F)
    (n : ℤ) : combinatoricsGraphDef_30 k x b (y ^ n) = if n = -1 then ((b.nat_deg_exists_lem y : ℤ) : k) else 0 := by
  have core_arithmetic_eq_lem_9086 : IsDerivCoeffExistsPred2 k y := (artin_galois_iff_lem_552 hx).2 (by rw [hd]; exact one_ne_zero)
  suffices key : ∀ N : ℕ, ∀ n : ℤ, (n + 1).natAbs = N →
      combinatoricsGraphDef_30 k x b (y ^ n) = if n = -1 then ((b.nat_deg_exists_lem y : ℤ) : k) else 0 from key _ n rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n hN
  by_cases hn : n = -1
  · subst hn
    simp only [↓reduceIte]
    rw [zpow_neg_one, ← artin_galois_eq_lem_4556 hx b hy, hd, one_div]
  simp only [hn, ↓reduceIte]
  by_cases hk : ((n + 1 : ℤ) : k) = 0
  · have core_arithmetic_le_lem_1142 : n + 1 ≠ 0 := fun h => hn (by omega)
    set p := ringChar k with h_step_hyp_13888
    have hdvd : (p : ℤ) ∣ n + 1 := (CharP.intCast_eq_zero_iff k p _).1 hk
    have hp0 : p ≠ 0 := by
      rintro h0
      rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
      exact core_arithmetic_le_lem_1142 hdvd
    have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    have : Fact p.Prime := ⟨hp⟩
    have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
    obtain ⟨q, hq⟩ := hdvd
    have polynomial_rings_eq_lem_1442 : q ≠ 0 := by rintro rfl; exact core_arithmetic_le_lem_1142 (by simpa using hq)
    have hsplit : y ^ n = (y ^ (q - 1)) ^ p * y ^ (p - 1) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ hy]
      congr 1
      push_cast [Nat.cast_sub hp.one_le]
      linear_combination hq
    have h_step_hyp_7510 : primeDef_122 p x (y ^ n) = primeDef_122 p y (y ^ n) := by
      have := artin_galois_eq_lem_1498 p hx core_arithmetic_eq_lem_9086 (y ^ n)
      rwa [hd, mul_one, mul_one] at this
    have h_step_hyp_53988 : primeDef_122 p x (y ^ n) = y ^ (q - 1) := by
      rw [h_step_hyp_7510, hsplit, artin_galois_eq_lem_5132 p core_arithmetic_eq_lem_9086, artin_galois_eq_lem_5412 p core_arithmetic_eq_lem_9086, mul_one]
    have hlt : (q - 1 + 1).natAbs < N := by
      rw [sub_add_cancel, ← hN, hq, Int.natAbs_mul, Int.natAbs_natCast]
      have : 0 < q.natAbs := Int.natAbs_pos.2 polynomial_rings_eq_lem_1442
      nlinarith [hp.two_le]
    have polynomial_rings_eq_lem_774 : q - 1 ≠ -1 := fun h => polynomial_rings_eq_lem_1442 (by omega)
    rw [← artin_galois_eq_lem_8350 p hx b, h_step_hyp_53988, ih _ hlt (q - 1) rfl]
    simp only [polynomial_rings_eq_lem_774, ↓reduceIte]
    exact zero_pow hp.ne_zero
  · have hD : matrixLinearDef_196 k x (y ^ (n + 1)) = ((n + 1 : ℤ) : F) * y ^ n := by
      rw [Derivation.leibniz_zpow, hd, add_sub_cancel_right, smul_eq_mul, mul_one, zsmul_eq_mul]
    have sumDef_264 : y ^ n = algebraMap k F ((n + 1 : ℤ) : k)⁻¹ * matrixLinearDef_196 k x (y ^ (n + 1)) := by
      rw [hD, ← mul_assoc, ← map_intCast (algebraMap k F), ← map_mul, inv_mul_cancel₀ hk, map_one,
        one_mul]
    rw [sumDef_264, artin_galois_mem_lem_782 hx, artin_galois_eq_zero_lem_186 hx, mul_zero]

theorem artin_galois_eq_lem_10306 (c : k) (n : ℕ) (b : CoreArithmeticNs226 k F) (hb : 0 < b.nat_deg_exists_lem (x - algebraMap k F c)) :
    combinatoricsGraphDef_30 k x b (((x - algebraMap k F c) ^ n)⁻¹) =
      if n = 1 then ((b.nat_deg_exists_lem (x - algebraMap k F c) : ℤ) : k) else 0 := by
  have hy : x - algebraMap k F c ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [CoreArithmeticNs226.nat_deg_exists_lem] at hb
  have hd : matrixLinearDef_196 k x (x - algebraMap k F c) = 1 := by
    rw [map_sub, artin_galois_eq_lem_9070 hx, Derivation.map_algebraMap, sub_zero]
  rw [← zpow_natCast, ← zpow_neg, artin_galois_eq_lem_464 hx hy hd]
  simp only [neg_inj, Nat.cast_eq_one]


theorem artin_galois_eq_lem_580 (n : ℤ) (b : CoreArithmeticNs226 k F) (hb : b.nat_deg_exists_lem x < 0) :
    combinatoricsGraphDef_30 k x b (x ^ n) = if n = -1 then ((b.nat_deg_exists_lem x : ℤ) : k) else 0 := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [CoreArithmeticNs226.nat_deg_exists_lem] at hb
  exact artin_galois_eq_lem_464 hx hx0 (artin_galois_eq_lem_9070 hx) b n


end ArtinGaloisNs2170
