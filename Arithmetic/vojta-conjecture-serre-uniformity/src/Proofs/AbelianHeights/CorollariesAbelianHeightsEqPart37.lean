module
public import Proofs.AbelianHeights.CorollariesWittSubspaceLe
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart8

@[expose] public section

namespace Corollaries

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma abelian_heights_eq_lem_2834 : AbelianHeightsNs280 val (0 : W.toAffine.Point) := Or.inl rfl

private lemma AbelianHeightsNs280.neg' (hW : AbelianHeightsStruct50 val W) {T : W.toAffine.Point}
    (hT : AbelianHeightsNs280 val T) : AbelianHeightsNs280 val (-T) := by
  classical
  simpa using AbelianHeightsNs280.core_arithmetic_prop_lem_12 hW abelian_heights_eq_lem_2834 hT

open Classical in
private lemma AbelianHeightsNs280.add' (hW : AbelianHeightsStruct50 val W) {S T : W.toAffine.Point}
    (hS : AbelianHeightsNs280 val S) (hT : AbelianHeightsNs280 val T) :
    AbelianHeightsNs280 val (S + T) := by
  simpa using AbelianHeightsNs280.core_arithmetic_prop_lem_12 hW hS (AbelianHeightsNs280.neg' hW hT)

open Classical in
private lemma AbelianHeightsNs280.abelian_heights_prop_lem_158 (hW : AbelianHeightsStruct50 val W) {T : W.toAffine.Point}
    (hT : AbelianHeightsNs280 val T) (n : ℕ) : AbelianHeightsNs280 val (n • T) := by
  induction n with
  | zero => simpa using (abelian_heights_eq_lem_2834 : AbelianHeightsNs280 val (0 : W.toAffine.Point))
  | succ n ih => simpa [succ_nsmul] using AbelianHeightsNs280.add' hW ih hT

open Classical in
private lemma abelian_heights_prop_of_prime_zmod_lem_8 (hW : AbelianHeightsStruct50 val W) {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) {d : ZMod p} (hd : d ≠ 0) {a : Fin 2 → ZMod p}
    (h : AbelianHeightsNs280 val (e (d • a))) : AbelianHeightsNs280 val (e a) := by
  have hk := AbelianHeightsNs280.abelian_heights_prop_lem_158 hW h (d⁻¹).val
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, smul_smul,
    inv_mul_cancel₀ hd, one_smul] at hk
  exact hk
open Classical in
theorem abelian_heights_ne_zero_of_prime_inj_lem (hW : AbelianHeightsStruct50 val W) {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (he : Function.Injective e) (c : ZMod p)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (norm_le_lem_26 : c ≠ -1)
    (h_integral_hyp_50 : ∀ a, val ((e a).xRep 0) ≤ 1 → val ((e (c • a)).xRep 0 - (e a).xRep 0) < 1) :
    ∀ a, a ≠ 0 → AbelianHeightsNs280 val (e a) := by
  intro a ha
  by_contra hk
  have hk' := hk
  simp only [AbelianHeightsNs280, not_or, not_lt] at hk'
  obtain ⟨h_dvd_hyp_70, hx1⟩ := hk'
  have coeff_ne_zero_of_val_lem : ∀ b, b ≠ 0 → e b ≠ 0 := fun b hb h => hb (he (h.trans e.map_zero.symm))
  have hca : c • a ≠ 0 := smul_ne_zero hc0 ha
  have hx2 : val ((e (c • a)).xRep 0) ≤ 1 := by
    have h : (e (c • a)).xRep 0 = ((e (c • a)).xRep 0 - (e a).xRep 0) + (e a).xRep 0 := by ring
    rw [h]
    exact (Valuation.map_add _ _ _).trans (max_le (h_integral_hyp_50 a hx1).le hx1)
  have h_ne_zero_hyp_1604 : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have h_le_hyp_11460 : c + 1 ≠ 0 := fun h => norm_le_lem_26 (eq_neg_of_add_eq_zero_left h)
  rcases abelian_heights_prop_lem_568 hW (coeff_ne_zero_of_val_lem _ hca) h_dvd_hyp_70 hx2 hx1 (h_integral_hyp_50 a hx1) with h | h
  · rw [← map_add, ← one_smul (ZMod p) a, smul_smul, mul_one, ← add_smul] at h
    exact hk (abelian_heights_prop_of_prime_zmod_lem_8 hW e h_le_hyp_11460 h)
  · rw [← map_sub, ← one_smul (ZMod p) a, smul_smul, mul_one, ← sub_smul] at h
    exact hk (abelian_heights_prop_of_prime_zmod_lem_8 hW e h_ne_zero_hyp_1604 h)

end Corollaries
