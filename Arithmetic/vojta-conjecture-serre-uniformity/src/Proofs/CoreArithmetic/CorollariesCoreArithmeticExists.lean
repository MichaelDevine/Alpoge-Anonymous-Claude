module
public import Proofs.PolynomialRings.CorollariesCoreArithmeticNs1940Part2

@[expose] public section
namespace Corollaries



variable {p l : ℕ} [Fact p.Prime] {σ : ℂ ≃+* ℂ}

private lemma core_arithmetic_exists_of_prime_lem {S : Subring ℂ} (hl : l.Prime) {a b : ℂ}
    (ha : a ∈ S) (hb : b ∈ S) : ∃ r ∈ S, (a + b) ^ l = a ^ l + b ^ l + l * r := by
  obtain ⟨r, hr⟩ := exists_add_pow_prime_eq hl (⟨a, ha⟩ : S) ⟨b, hb⟩
  refine ⟨a * b * r, S.mul_mem (S.mul_mem ha hb) r.2, ?_⟩
  have h := congrArg Subtype.val hr
  push_cast at h
  rw [h]
  ring

private lemma prime_zmod_mem_lem_4 : zmodDef_408 p = (ZMod.stdAddChar (1 : ZMod p) : ℂ) := rfl


theorem core_arithmetic_mem_of_prime_lem_4 (hl : l.Prime) (hσ : σ (zmodDef_408 p) = zmodDef_408 p ^ l) {c : ℂ}
    (hc : c ∈ matrixZmodPrimeDef p) : σ c - c ^ l ∈ polynomialRingsDef_608 (matrixZmodPrimeDef p) l := by
  set R := matrixZmodPrimeDef p
  have h_ne_zero_hyp_608 : l ≠ 0 := hl.ne_zero
  suffices h : ∃ r ∈ R, σ c = c ^ l + l * r by
    obtain ⟨r, hr, h⟩ := h
    exact ⟨r, hr, by rw [h]; ring⟩
  induction hc using Subring.closure_induction with
  | mem x hx =>
    rw [Set.mem_singleton_iff] at hx
    subst hx
    exact ⟨0, R.zero_mem, by rw [← prime_zmod_mem_lem_4, hσ]; ring⟩
  | zero => exact ⟨0, R.zero_mem, by simp [h_ne_zero_hyp_608]⟩
  | one => exact ⟨0, R.zero_mem, by simp⟩
  | add x y hx hy ihx ihy =>
    obtain ⟨r, hr, hr'⟩ := ihx
    obtain ⟨s, hs, hs'⟩ := ihy
    obtain ⟨t, ht, ht'⟩ := core_arithmetic_exists_of_prime_lem hl hx hy
    refine ⟨r + s - t, R.sub_mem (R.add_mem hr hs) ht, ?_⟩
    rw [map_add, hr', hs', ht']
    ring
  | neg x hx ihx =>
    obtain ⟨r, hr, hr'⟩ := ihx
    obtain ⟨t, ht, ht'⟩ := core_arithmetic_exists_of_prime_lem hl hx (R.neg_mem hx)
    refine ⟨t - r, R.sub_mem ht hr, ?_⟩
    rw [add_neg_cancel, zero_pow h_ne_zero_hyp_608] at ht'
    rw [map_neg, hr']
    linear_combination ht'
  | mul x y hx hy ihx ihy =>
    obtain ⟨r, hr, hr'⟩ := ihx
    obtain ⟨s, hs, hs'⟩ := ihy
    refine ⟨r * y ^ l + s * x ^ l + l * r * s, ?_, ?_⟩
    · refine R.add_mem (R.add_mem (R.mul_mem hr (R.pow_mem hy _))
        (R.mul_mem hs (R.pow_mem hx _))) (R.mul_mem (R.mul_mem ?_ hr) hs)
      exact natCast_mem R l
    · rw [map_mul, hr', hs']
      ring

end Corollaries
