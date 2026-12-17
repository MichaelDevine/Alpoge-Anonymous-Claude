module
public import Proofs.IntermediateField.IntermediateFieldDerivationAlgHomEq2
public import Proofs.IntermediateField.IntermediateFieldAlgHomPrimeEq

@[expose] public section

noncomputable section

open aux_sym_6463.V IntermediateField
open scoped WithZero

namespace AuxNs4718

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

variable {x : F} (hx : auxDef_12956 k x)
include hx

private theorem aux_eq_lem_830 {y : F} (hy : y ≠ 0) (hd : aux_sym_1376 k x y = 1) (b : aux_sym_360 k F)
    (n : ℤ) : aux_sym_269 k x b (y ^ n) = if n = -1 then ((b.aux_sym_61 y : ℤ) : k) else 0 := by
  have aux_sym_3988 : auxDef_12956 k y := (aux_iff_lem_1412 hx).2 (by rw [hd]; exact one_ne_zero)
  suffices key : ∀ N : ℕ, ∀ n : ℤ, (n + 1).natAbs = N →
      aux_sym_269 k x b (y ^ n) = if n = -1 then ((b.aux_sym_61 y : ℤ) : k) else 0 from key _ n rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n hN
  by_cases hn : n = -1
  · subst hn
    simp only [↓reduceIte]
    rw [zpow_neg_one, ← aux_eq_lem_7321 hx b hy, hd, one_div]
  simp only [hn, ↓reduceIte]
  by_cases hk : ((n + 1 : ℤ) : k) = 0
  · have aux_sym_1930 : n + 1 ≠ 0 := fun h => hn (by omega)
    set p := ringChar k with h_step_12248
    have hdvd : (p : ℤ) ∣ n + 1 := (CharP.intCast_eq_zero_iff k p _).1 hk
    have hp0 : p ≠ 0 := by
      rintro h0
      rw [h0, Nat.cast_zero, zero_dvd_iff] at hdvd
      exact aux_sym_1930 hdvd
    have hp : p.Prime := (CharP.char_is_prime_or_zero k p).resolve_right hp0
    have : Fact p.Prime := ⟨hp⟩
    have : CharP F p := charP_of_injective_algebraMap (algebraMap k F).injective p
    obtain ⟨q, hq⟩ := hdvd
    have aux_sym_2439 : q ≠ 0 := by rintro rfl; exact aux_sym_1930 (by simpa using hq)
    have hsplit : y ^ n = (y ^ (q - 1)) ^ p * y ^ (p - 1) := by
      rw [← zpow_natCast, ← zpow_mul, ← zpow_natCast, ← zpow_add₀ hy]
      congr 1
      push_cast [Nat.cast_sub hp.one_le]
      linear_combination hq
    have h_step_6588 : primeDef_79 p x (y ^ n) = primeDef_79 p y (y ^ n) := by
      have := aux_eq_lem_2572 p hx aux_sym_3988 (y ^ n)
      rwa [hd, mul_one, mul_one] at this
    have h_step_47782 : primeDef_79 p x (y ^ n) = y ^ (q - 1) := by
      rw [h_step_6588, hsplit, aux_eq_lem_8224 p aux_sym_3988, aux_eq_lem_8594 p aux_sym_3988, mul_one]
    have hlt : (q - 1 + 1).natAbs < N := by
      rw [sub_add_cancel, ← hN, hq, Int.natAbs_mul, Int.natAbs_natCast]
      have : 0 < q.natAbs := Int.natAbs_pos.2 aux_sym_2439
      nlinarith [hp.two_le]
    have aux_sym_1386 : q - 1 ≠ -1 := fun h => aux_sym_2439 (by omega)
    rw [← aux_eq_lem_13127 p hx b, h_step_47782, ih _ hlt (q - 1) rfl]
    simp only [aux_sym_1386, ↓reduceIte]
    exact zero_pow hp.ne_zero
  · have hD : aux_sym_1376 k x (y ^ (n + 1)) = ((n + 1 : ℤ) : F) * y ^ n := by
      rw [Derivation.leibniz_zpow, hd, add_sub_cancel_right, smul_eq_mul, mul_one, zsmul_eq_mul]
    have aux_sym_4336 : y ^ n = algebraMap k F ((n + 1 : ℤ) : k)⁻¹ * aux_sym_1376 k x (y ^ (n + 1)) := by
      rw [hD, ← mul_assoc, ← map_intCast (algebraMap k F), ← map_mul, inv_mul_cancel₀ hk, map_one,
        one_mul]
    rw [aux_sym_4336, aux_eq_lem_9274 hx, aux_eq_zero_lem_463 hx, mul_zero]

theorem alg_hom_eq_lem_407 (c : k) (n : ℕ) (b : aux_sym_360 k F) (hb : 0 < b.aux_sym_61 (x - algebraMap k F c)) :
    aux_sym_269 k x b (((x - algebraMap k F c) ^ n)⁻¹) =
      if n = 1 then ((b.aux_sym_61 (x - algebraMap k F c) : ℤ) : k) else 0 := by
  have hy : x - algebraMap k F c ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [aux_sym_360.aux_sym_61] at hb
  have hd : aux_sym_1376 k x (x - algebraMap k F c) = 1 := by
    rw [map_sub, aux_eq_lem_14274 hx, Derivation.map_algebraMap, sub_zero]
  rw [← zpow_natCast, ← zpow_neg, aux_eq_lem_830 hx hy hd]
  simp only [neg_inj, Nat.cast_eq_one]


theorem aux_eq_lem_992 (n : ℤ) (b : aux_sym_360 k F) (hb : b.aux_sym_61 x < 0) :
    aux_sym_269 k x b (x ^ n) = if n = -1 then ((b.aux_sym_61 x : ℤ) : k) else 0 := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hb
    simp [aux_sym_360.aux_sym_61] at hb
  exact aux_eq_lem_830 hx hx0 (aux_eq_lem_14274 hx) b n


end AuxNs4718
