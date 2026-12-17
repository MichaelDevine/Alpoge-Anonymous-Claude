module
public import Proofs.MvPolynomial.MvpolyPolyAlgHom41

public section

namespace AuxNs3019.AuxNs5030

open Polynomial Finset

private theorem eval_of_poly_lem_7 {f u v : ℤ[X]} {D p : ℤ}
    (h : u * f + v * derivative f = C D) (hD : ¬ p ∣ D) {m : ℤ} (hm : p ∣ f.eval m) :
    ¬ p ∣ (derivative f).eval m := by
  intro aux_sym_2511
  apply hD
  have aux_sym_398 := congrArg (eval m) h
  rw [eval_add, eval_mul, eval_mul, eval_C] at aux_sym_398
  rw [← aux_sym_398]
  exact dvd_add (dvd_mul_of_dvd_right hm _) (dvd_mul_of_dvd_right aux_sym_2511 _)

private theorem of_poly_prime_lem_5 {f : ℤ[X]} {p : ℤ} (hp : Prime p) {m h : ℤ}
    (aux_sym_2511 : ¬ p ∣ (derivative f).eval m) (hh : p ∣ h) (k : ℕ)
    (hk : p ^ k ∣ f.eval (m + h) - f.eval m) : p ^ k ∣ h := by
  obtain ⟨c, hc⟩ := binomExpansion f m h
  have hsub : f.eval (m + h) - f.eval m = h * ((derivative f).eval m + c * h) := by
    rw [hc]; ring
  rw [hsub] at hk
  refine hp.pow_dvd_of_dvd_mul_right k ?_ hk
  intro aux_sym_2075
  exact aux_sym_2511 ((dvd_add_left (dvd_mul_of_dvd_right hh c)).mp aux_sym_2075)

theorem aux_lem_6858 : polyPrimeDef_3 := by
  intro f u v D p k hp hk h hD
  have h_step_50881 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : Fact p.Prime := ⟨hp⟩
  have hg : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro hg0
    have aux_sym_5060 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) h
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, hg0,
      derivative_zero, mul_zero, mul_zero, add_zero, Polynomial.map_C] at aux_sym_5060
    have hD0 := Polynomial.C_eq_zero.mp aux_sym_5060.symm
    rw [eq_intCast] at hD0
    exact hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hD0)
  have hpk : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self _ (by omega)
  calc polyEvalDef_5 f (p ^ k)
      ≤ #(f.map (Int.castRingHom (ZMod p))).roots.toFinset := by
        unfold polyEvalDef_5
        apply Finset.card_le_card_of_injOn (fun m : ℕ => (m : ZMod p))
        · intro m hm
          rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hm
          rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hg, IsRoot.def]
          dsimp only
          rw [show ((m : ℕ) : ZMod p) = (((m : ℕ) : ℤ) : ZMod p) from (Int.cast_natCast m).symm,
            eval_intCast_map, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast at hm
          exact hpk.trans hm.2
        · intro m hm m' hm' hmm
          rw [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_range] at hm hm'
          have hmm' : (((m : ℕ) : ℤ) : ZMod p) = (((m' : ℕ) : ℤ) : ZMod p) := by
            simpa only [Int.cast_natCast] using hmm
          have hp1 : (p : ℤ) ∣ (m' : ℤ) - m :=
            (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hmm'
          have aux_sym_5102 : (p : ℤ) ∣ f.eval (m : ℤ) := by
            push_cast at hm
            exact hpk.trans hm.2
          have aux_sym_2511 := eval_of_poly_lem_7 h hD aux_sym_5102
          have aux_sym_2075 : ((p ^ k : ℕ) : ℤ) ∣ (m' : ℤ) - m := by
            push_cast
            refine of_poly_prime_lem_5 h_step_50881 aux_sym_2511 hp1 k ?_
            rw [add_sub_cancel]
            push_cast at hm hm'
            exact dvd_sub hm'.2 hm.2
          obtain ⟨hm1, -⟩ := hm
          obtain ⟨h_step_16459, -⟩ := hm'
          generalize p ^ k = q at hm1 h_step_16459 aux_sym_2075
          have aux_sym_6647 : (m' : ℤ) - m = 0 :=
            Int.eq_zero_of_abs_lt_dvd aux_sym_2075 (by rw [abs_lt]; constructor <;> omega)
          omega
    _ ≤ Multiset.card (f.map (Int.castRingHom (ZMod p))).roots := Multiset.toFinset_card_le _
    _ ≤ (f.map (Int.castRingHom (ZMod p))).natDegree := card_roots' _
    _ ≤ f.natDegree := natDegree_map_le

end AuxNs3019.AuxNs5030

end
