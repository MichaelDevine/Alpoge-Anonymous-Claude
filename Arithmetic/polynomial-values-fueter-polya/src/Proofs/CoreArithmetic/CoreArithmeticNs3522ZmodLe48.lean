module
public import Proofs.CoreArithmetic.CoreArithmeticNs3522Count2

@[expose] public section

namespace CoreArithmeticNs3522

theorem zmod_le_lem_48 (p : ℕ) (c₀ : ZMod p) (l : ℕ) : p ≤ mvpolyPolyMvpolyDef_354 p c₀ l :=
  Nat.le_add_right _ _

theorem core_arithmetic_lt_of_zmod_lem {p : ℕ} [NeZero p] (c₀ : ZMod p) (l : ℕ) : mvpolyPolyMvpolyDef_354 p c₀ l < 2 * p := by
  have := ZMod.val_lt (c₀ * (l : ZMod p)⁻¹)
  unfold mvpolyPolyMvpolyDef_354
  omega

theorem zmod_eq_of_prime_lem_68 {p : ℕ} [Fact p.Prime] (c₀ : ZMod p) {l : ℕ} (hl : (l : ZMod p) ≠ 0) :
    ((mvpolyPolyMvpolyDef_354 p c₀ l * l : ℕ) : ZMod p) = c₀ := by
  have hcop : l.Coprime p := by
    refine (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 ?_))
    rwa [← ZMod.natCast_eq_zero_iff]
  unfold mvpolyPolyMvpolyDef_354
  push_cast
  rw [ZMod.natCast_self, zero_add, ZMod.natCast_zmod_val, mul_assoc, mul_comm _ (l : ZMod p),
    ZMod.coe_mul_inv_eq_one l hcop, mul_one]

theorem coprime_prop_of_prime_zmod_lem {p : ℕ} (hp : p.Prime) {c₀ : ZMod p} (hc₀ : c₀ ≠ 0) {l : ℕ}
    (hl : l.Prime) (matrix_linear_eq_lem_8968 : p < l) : p.Coprime (mvpolyPolyMvpolyDef_354 p c₀ l * l) := by
  have := Fact.mk hp
  have h_ne_zero_hyp_608 : (l : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact matrix_linear_eq_lem_8968.ne ((Nat.prime_dvd_prime_iff_eq hp hl).1 h)
  rw [hp.coprime_iff_not_dvd, ← ZMod.natCast_eq_zero_iff, zmod_eq_of_prime_lem_68 c₀ h_ne_zero_hyp_608]
  exact hc₀

theorem prime_abs_le_of_zmod_lem {p : ℕ} [NeZero p] (c₀ : ZMod p) :
    Set.InjOn (fun l => mvpolyPolyMvpolyDef_354 p c₀ l * l) {l | l.Prime ∧ 2 * p ≤ l} := by
  intro l hl l' hl' h
  simp only at h
  have hdvd : l ∣ mvpolyPolyMvpolyDef_354 p c₀ l' * l' := h ▸ dvd_mul_left l _
  rcases hl.1.dvd_mul.1 hdvd with hc | hc
  · have hpos : 0 < mvpolyPolyMvpolyDef_354 p c₀ l' :=
      lt_of_lt_of_le (NeZero.pos p) (zmod_le_lem_48 p c₀ l')
    have := Nat.le_of_dvd hpos hc
    have := core_arithmetic_lt_of_zmod_lem c₀ l'
    have := hl.2
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hl.1 hl'.1).1 hc

end CoreArithmeticNs3522
