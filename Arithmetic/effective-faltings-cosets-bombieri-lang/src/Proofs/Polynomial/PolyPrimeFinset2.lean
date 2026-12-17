module
public import Proofs.Polynomial.PolyPrimeCoprime3

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6011
open Polynomial

namespace AuxNs6480

theorem eval_of_poly_lem_10 {f : ℤ[X]} {p x : ℕ} (h : (p : ℤ) ∣ f.eval (x : ℤ)) :
    (p : ℤ) ∣ f.eval ((x % p : ℕ) : ℤ) := by
  have hx : (p : ℤ) ∣ (x : ℤ) - ((x % p : ℕ) : ℤ) := by
    refine ⟨((x / p : ℕ) : ℤ), ?_⟩
    have h := congrArg (fun n : ℕ => (n : ℤ)) (Nat.div_add_mod x p)
    simp only [Nat.cast_add, Nat.cast_mul] at h
    linarith
  have h2 := (hx.trans (Polynomial.sub_dvd_eval_sub (x : ℤ) ((x % p : ℕ) : ℤ) f))
  have h3 := (dvd_sub h h2)
  simpa using h3

theorem of_poly_prime_lem_4 {f u w : ℤ[X]} {D : ℤ} (hD : u * f + w * derivative f = C D) {p : ℕ} (hp : p.Prime)
    (h_step_5827 : ¬ (p : ℤ) ∣ D) {j : ℕ} (hj : 1 ≤ j) {x y : ℤ} (hx : (p : ℤ) ^ j ∣ f.eval x)
    (hy : (p : ℤ) ^ j ∣ f.eval y) (hxy : (p : ℤ) ∣ y - x) : (p : ℤ) ^ j ∣ y - x := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  obtain ⟨k, hk⟩ := Polynomial.binomExpansion f x (y - x)
  have hfy : f.eval y - f.eval x = (y - x) * ((derivative f).eval x + k * (y - x)) := by
    have : x + (y - x) = y := by ring
    rw [this] at hk
    rw [hk]; ring
  have h_step_50663 : (p : ℤ) ∣ f.eval x := (dvd_pow_self (p : ℤ) (by omega)).trans hx
  have hnd : ¬ (p : ℤ) ∣ (derivative f).eval x + k * (y - x) := by
    intro h
    have h1 : (p : ℤ) ∣ (derivative f).eval x := by
      have := dvd_sub h (Dvd.dvd.mul_left hxy k)
      simpa using this
    apply h_step_5827
    have aux_sym_398 := congrArg (Polynomial.eval x) hD
    simp only [eval_add, eval_mul, eval_C] at aux_sym_398
    rw [← aux_sym_398]
    exact dvd_add (Dvd.dvd.mul_left h_step_50663 _) (Dvd.dvd.mul_left h1 _)
  have hcop : IsCoprime ((p : ℤ) ^ j) ((derivative f).eval x + k * (y - x)) :=
    IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hpz).mpr hnd)
  have aux_sym_2075 : (p : ℤ) ^ j ∣ (y - x) * ((derivative f).eval x + k * (y - x)) := by
    rw [← hfy]; exact dvd_sub hy hx
  exact hcop.dvd_of_dvd_mul_right aux_sym_2075

end AuxNs6480

open AuxNs6480 in
theorem aux_lem_30525 : AuxNs6480 := by
  intro f u w D hD p hp h_step_5827 j hj
  have hp0 : 0 < p := hp.pos
  unfold aux_sym_6625
  apply Finset.card_le_card_of_injOn (fun x => x % p)
  · intro x hx
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx ⊢
    refine ⟨Nat.mod_lt _ hp0, ?_⟩
    apply eval_of_poly_lem_10
    have h1 : (p : ℤ) ∣ ((p ^ j : ℕ) : ℤ) := by
      push_cast; exact dvd_pow_self (p : ℤ) (by omega)
    exact h1.trans hx.2
  · intro x hx y hy hxy
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hy
    have hxy' : (p : ℤ) ∣ (y : ℤ) - x := (Nat.modEq_iff_dvd).mp hxy
    push_cast at hx hy
    have h := of_poly_prime_lem_4 hD hp h_step_5827 hj hx.2 hy.2 hxy'
    have hx1 : ((x : ℕ) : ℤ) < (p : ℤ) ^ j := by exact_mod_cast hx.1
    have hy1 : ((y : ℕ) : ℤ) < (p : ℤ) ^ j := by exact_mod_cast hy.1
    have h0 : (y : ℤ) - x = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd h
      rw [abs_lt]; constructor <;> omega
    omega

end aux_sym_5167.AuxNs6011
