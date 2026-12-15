module
public import Proofs.LinearRecurrence.ArtinGaloisNs2296SeparableLePred6

public section

namespace Corollaries.ArtinGaloisNs2296

open Polynomial Finset

private theorem deriv_dvd_lem_10 {f u v : ℤ[X]} {D p : ℤ}
    (h : u * f + v * derivative f = C D) (hD : ¬ p ∣ D) {m : ℤ} (hm : p ∣ f.eval m) :
    ¬ p ∣ (derivative f).eval m := by
  intro diff_deriv_eq_lem_12
  apply hD
  have matrix_linear_eq_of_mvpoly_poly_lem_12 := congrArg (eval m) h
  rw [eval_add, eval_mul, eval_mul, eval_C] at matrix_linear_eq_of_mvpoly_poly_lem_12
  rw [← matrix_linear_eq_of_mvpoly_poly_lem_12]
  exact dvd_add (dvd_mul_of_dvd_right hm _) (dvd_mul_of_dvd_right diff_deriv_eq_lem_12 _)

private theorem combinatorics_graph_dvd_of_deriv_prime_lem_2 {f : ℤ[X]} {p : ℤ} (hp : Prime p) {m h : ℤ}
    (diff_deriv_eq_lem_12 : ¬ p ∣ (derivative f).eval m) (hh : p ∣ h) (k : ℕ)
    (hk : p ^ k ∣ f.eval (m + h) - f.eval m) : p ^ k ∣ h := by
  obtain ⟨c, hc⟩ := binomExpansion f m h
  have hsub : f.eval (m + h) - f.eval m = h * ((derivative f).eval m + c * h) := by
    rw [hc]; ring
  rw [hsub] at hk
  refine hp.pow_dvd_of_dvd_mul_right k ?_ hk
  intro log_height_le_lem_26
  exact diff_deriv_eq_lem_12 ((dvd_add_left (dvd_mul_of_dvd_right hh c)).mp log_height_le_lem_26)

theorem prime_eq_lem_54 : IsPolyDerivPrimeLePred := by
  intro f u v D p k hp hk h hD
  have h_step_hyp_57490 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have : Fact p.Prime := ⟨hp⟩
  have hg : f.map (Int.castRingHom (ZMod p)) ≠ 0 := by
    intro hg0
    have mvpoly_poly_coeff_eq_lem_106 := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) h
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, ← derivative_map, hg0,
      derivative_zero, mul_zero, mul_zero, add_zero, Polynomial.map_C] at mvpoly_poly_coeff_eq_lem_106
    have hD0 := Polynomial.C_eq_zero.mp mvpoly_poly_coeff_eq_lem_106.symm
    rw [eq_intCast] at hD0
    exact hD ((ZMod.intCast_zmod_eq_zero_iff_dvd D p).mp hD0)
  have hpk : (p : ℤ) ∣ (p : ℤ) ^ k := dvd_pow_self _ (by omega)
  calc absDef_74 f (p ^ k)
      ≤ #(f.map (Int.castRingHom (ZMod p))).roots.toFinset := by
        unfold absDef_74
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
          have witt_subspace_prop_of_mvpoly_poly_lem_138 : (p : ℤ) ∣ f.eval (m : ℤ) := by
            push_cast at hm
            exact hpk.trans hm.2
          have diff_deriv_eq_lem_12 := deriv_dvd_lem_10 h hD witt_subspace_prop_of_mvpoly_poly_lem_138
          have log_height_le_lem_26 : ((p ^ k : ℕ) : ℤ) ∣ (m' : ℤ) - m := by
            push_cast
            refine combinatorics_graph_dvd_of_deriv_prime_lem_2 h_step_hyp_57490 diff_deriv_eq_lem_12 hp1 k ?_
            rw [add_sub_cancel]
            push_cast at hm hm'
            exact dvd_sub hm'.2 hm.2
          obtain ⟨hm1, -⟩ := hm
          obtain ⟨h_le_hyp_4530, -⟩ := hm'
          generalize p ^ k = q at hm1 h_le_hyp_4530 log_height_le_lem_26
          have witt_subspace_eq_zero_lem_174 : (m' : ℤ) - m = 0 :=
            Int.eq_zero_of_abs_lt_dvd log_height_le_lem_26 (by rw [abs_lt]; constructor <;> omega)
          omega
    _ ≤ Multiset.card (f.map (Int.castRingHom (ZMod p))).roots := Multiset.toFinset_card_le _
    _ ≤ (f.map (Int.castRingHom (ZMod p))).natDegree := card_roots' _
    _ ≤ f.natDegree := natDegree_map_le

end Corollaries.ArtinGaloisNs2296

end
