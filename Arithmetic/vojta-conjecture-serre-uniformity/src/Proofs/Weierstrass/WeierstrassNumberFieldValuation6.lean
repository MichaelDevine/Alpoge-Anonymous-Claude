module
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationLe4
public import Proofs.Weierstrass.WeierstrassNumberFieldValuationEq3

@[expose] public section

namespace AuxNs3019

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {K : Type} [Field K] {val : Valuation K (WithZero (Multiplicative ℤ))}
  {W : WeierstrassCurve K}

private lemma aux_lem_29251 : AuxNs3232 val (0 : W.toAffine.Point) := Or.inl rfl

private lemma AuxNs3232.neg' (hW : WeierstrassValuationStruct val W) {T : W.toAffine.Point}
    (hT : AuxNs3232 val T) : AuxNs3232 val (-T) := by
  classical
  simpa using AuxNs3232.aux_sym_60 hW aux_lem_29251 hT

open Classical in
private lemma AuxNs3232.add' (hW : WeierstrassValuationStruct val W) {S T : W.toAffine.Point}
    (hS : AuxNs3232 val S) (hT : AuxNs3232 val T) :
    AuxNs3232 val (S + T) := by
  simpa using AuxNs3232.aux_sym_60 hW hS (AuxNs3232.neg' hW hT)

open Classical in
private lemma AuxNs3232.aux_lem_6563 (hW : WeierstrassValuationStruct val W) {T : W.toAffine.Point}
    (hT : AuxNs3232 val T) (n : ℕ) : AuxNs3232 val (n • T) := by
  induction n with
  | zero => simpa using (aux_lem_29251 : AuxNs3232 val (0 : W.toAffine.Point))
  | succ n ih => simpa [succ_nsmul] using AuxNs3232.add' hW ih hT

open Classical in
private lemma of_zmod_prime_lem_5 (hW : WeierstrassValuationStruct val W) {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) {d : ZMod p} (hd : d ≠ 0) {a : Fin 2 → ZMod p}
    (h : AuxNs3232 val (e (d • a))) : AuxNs3232 val (e a) := by
  have hk := AuxNs3232.aux_lem_6563 hW h (d⁻¹).val
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val, smul_smul,
    inv_mul_cancel₀ hd, one_smul] at hk
  exact hk
open Classical in
theorem ne_zero_of_zmod_prime_lem_6 (hW : WeierstrassValuationStruct val W) {p : ℕ} [Fact p.Prime]
    (e : (Fin 2 → ZMod p) →+ W.toAffine.Point) (he : Function.Injective e) (c : ZMod p)
    (hc0 : c ≠ 0) (hc1 : c ≠ 1) (aux_sym_514 : c ≠ -1)
    (h_step_54194 : ∀ a, val ((e a).xRep 0) ≤ 1 → val ((e (c • a)).xRep 0 - (e a).xRep 0) < 1) :
    ∀ a, a ≠ 0 → AuxNs3232 val (e a) := by
  intro a ha
  by_contra hk
  have hk' := hk
  simp only [AuxNs3232, not_or, not_lt] at hk'
  obtain ⟨h_step_15935, hx1⟩ := hk'
  have aux_sym_8036 : ∀ b, b ≠ 0 → e b ≠ 0 := fun b hb h => hb (he (h.trans e.map_zero.symm))
  have hca : c • a ≠ 0 := smul_ne_zero hc0 ha
  have hx2 : val ((e (c • a)).xRep 0) ≤ 1 := by
    have h : (e (c • a)).xRep 0 = ((e (c • a)).xRep 0 - (e a).xRep 0) + (e a).xRep 0 := by ring
    rw [h]
    exact (Valuation.map_add _ _ _).trans (max_le (h_step_54194 a hx1).le hx1)
  have h_step_43986 : c - 1 ≠ 0 := sub_ne_zero.mpr hc1
  have h_step_41168 : c + 1 ≠ 0 := fun h => aux_sym_514 (eq_neg_of_add_eq_zero_left h)
  rcases aux_sym_8399 hW (aux_sym_8036 _ hca) h_step_15935 hx2 hx1 (h_step_54194 a hx1) with h | h
  · rw [← map_add, ← one_smul (ZMod p) a, smul_smul, mul_one, ← add_smul] at h
    exact hk (of_zmod_prime_lem_5 hW e h_step_41168 h)
  · rw [← map_sub, ← one_smul (ZMod p) a, smul_smul, mul_one, ← sub_smul] at h
    exact hk (of_zmod_prime_lem_5 hW e h_step_43986 h)

end AuxNs3019
