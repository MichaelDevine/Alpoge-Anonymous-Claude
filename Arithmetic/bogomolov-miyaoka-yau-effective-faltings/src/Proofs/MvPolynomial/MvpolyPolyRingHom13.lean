module

public import Proofs.WittVector.WittMvpolyPoly35

@[expose] public section

namespace aux_sym_5167.aux_sym_3096.aux_sym_7037
open Polynomial aux_sym_5167.V.aux_sym_7037

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem of_mvpoly_lem_268 {σ : Type} {g a n : ℕ} {P : MvPolynomial σ ℤ} (hn : n ≤ 2 ^ a)
    (hP : aux_sym_388 g P) : aux_sym_388 (g + a) (n • P) := by
  refine ⟨(MvPolynomial.totalDegree_smul_le n P).trans (hP.1.trans (Nat.le_add_right g a)), ?_⟩
  calc ∑ e ∈ (n • P).support, ((n • P).coeff e).natAbs
      = ∑ e ∈ P.support, ((n • P).coeff e).natAbs := by
        refine Finset.sum_subset MvPolynomial.support_smul fun e _ he => ?_
        rw [MvPolynomial.notMem_support_iff.mp he, Int.natAbs_zero]
    _ = n * ∑ e ∈ P.support, (P.coeff e).natAbs := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        rw [MvPolynomial.coeff_smul, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast]
    _ ≤ 2 ^ a * 2 ^ g := Nat.mul_le_mul hn hP.2
    _ = 2 ^ (g + a) := by rw [pow_add, mul_comm]

private theorem aux_le_lem_2908 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : g + g * g ≤ G' g := by
  obtain ⟨⟨-, aux_sym_5406⟩, aux_sym_6565⟩ := hG
  have aux_sym_8526 : id ≤ G := fun b =>
    (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (aux_sym_5406 b))
  calc g + g * g ≤ (g + 2) ^ 2 := by nlinarith
    _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ G g := aux_sym_5406 g
    _ ≤ G^[98] (G g) := Function.id_le_iterate_of_id_le aux_sym_8526 98 (G g)
    _ = G^[99] g := (Function.iterate_succ_apply G 98 g).symm
    _ ≤ G' g := aux_sym_6565 g

theorem aux_lem_18652 : auxDef_7399 := by
  classical
  intro G G' hG τ F _ _ g w x ⟨ν, hν, ⟨j, hj⟩, hx⟩
  set f : MvPolynomial τ ℤ →+* F :=
    (MvPolynomial.aeval w : MvPolynomial τ ℤ →ₐ[ℤ] F).toRingHom with hf
  have heval : ∀ μ, mvpolyPolyAlgHomDef_9 w x μ = (μ.map f).eval x := fun μ => (eval_map f x).symm
  obtain ⟨P, hP⟩ : ∃ P, ν.map f = P := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, P.natDegree = d := ⟨_, rfl⟩
  have hP0 : P ≠ 0 := by
    rintro rfl
    exact hj (by simpa [hf] using congrArg (coeff · j) hP)
  have hlc : f (ν.coeff d) ≠ 0 := by
    rw [← coeff_map, hP, ← hd]
    exact leadingCoeff_ne_zero.mpr hP0
  have hPx : P.eval x = 0 := by rw [← hP, ← heval, hx]
  have aux_sym_4448 : d ≤ g := hd ▸ hP ▸ (natDegree_map_le).trans hν.1
  have aux_sym_1538 : 1 ≤ d := by
    refine Nat.one_le_iff_ne_zero.mpr fun h0 => hlc ?_
    rw [← coeff_map, hP, h0, ← hPx, eq_C_of_natDegree_eq_zero (hd.trans h0), eval_C, coeff_C_zero]
  have h_step_51743 : ∀ k ≤ d,
      (derivative^[k] P).coeff (d - k) = (d.descFactorial k) • f (ν.coeff d) := by
    intro k hk
    rw [coeff_iterate_derivative, Nat.sub_add_cancel hk, ← hP, coeff_map]
  have aux_sym_8036 : ∀ k ≤ d, (d.descFactorial k) • f (ν.coeff d) ≠ 0 := fun k hk =>
    smul_ne_zero (Nat.descFactorial_eq_zero_iff_lt.not.mpr (by omega)) hlc
  have h_step_34829 : (derivative^[d] P).eval x ≠ 0 := by
    have aux_sym_8921 : (derivative^[d] P).natDegree = 0 :=
      Nat.eq_zero_of_le_zero ((natDegree_iterate_derivative P d).trans (by omega))
    rw [eq_C_of_natDegree_eq_zero aux_sym_8921, eval_C]
    simpa [Nat.sub_self] using (h_step_51743 d le_rfl).trans_ne (aux_sym_8036 d le_rfl)
  have hex : ∃ k, (derivative^[k + 1] P).eval x ≠ 0 := ⟨d - 1, by rwa [Nat.sub_add_cancel aux_sym_1538]⟩
  obtain ⟨k, aux_sym_5302, aux_sym_6142, aux_sym_6640⟩ : ∃ k < d, (derivative^[k] P).eval x = 0 ∧
      (derivative^[k + 1] P).eval x ≠ 0 := by
    refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
    · have := Nat.find_min' hex (show (derivative^[d - 1 + 1] P).eval x ≠ 0 by
        rwa [Nat.sub_add_cancel aux_sym_1538])
      omega
    · rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h | h
      · rw [h]; exact hPx
      · rw [h]; exact not_not.mp (Nat.find_min hex (h ▸ Nat.lt_succ_self _))
  obtain ⟨ν₁, h_step_39475⟩ : ∃ ν₁ : Polynomial (MvPolynomial τ ℤ),
      ∀ i, ν₁.coeff i = if i ≤ d then ν.coeff i else 0 :=
    ⟨∑ i ∈ Finset.range (d + 1), C (ν.coeff i) * X ^ i, fun i => by
      simp⟩
  have h_step_52884 : ν₁.map f = P := by
    ext i
    rw [coeff_map, h_step_39475, ← hP, coeff_map]
    split_ifs with hi
    · rfl
    · rw [map_zero, ← coeff_map, coeff_eq_zero_of_natDegree_lt (by rw [hP, hd]; omega)]
  have h_step_55241 : ∀ m, (derivative^[m] ν₁).map f = derivative^[m] P := fun m => by
    rw [← iterate_derivative_map, h_step_52884]
  have h_step_34227 : ν₁.natDegree ≤ d := natDegree_le_iff_coeff_eq_zero.mpr fun i hi => by
    rw [h_step_39475, ite_eq_right_iff]
    exact fun h => absurd h (by omega)
  have hlead : f ((derivative^[k] ν₁).coeff (d - k)) ≠ 0 := by
    rw [← coeff_map, h_step_55241, h_step_51743 k aux_sym_5302.le]
    exact aux_sym_8036 k aux_sym_5302.le
  have aux_sym_1276 : (derivative^[k] ν₁).natDegree = d - k :=
    le_antisymm ((natDegree_iterate_derivative ν₁ k).trans (Nat.sub_le_sub_right h_step_34227 k))
      (le_natDegree_of_ne_zero fun h => hlead (by rw [h, map_zero]))
  have h_step_2695 := aux_le_lem_2908 hG g
  refine ⟨derivative^[k] ν₁, ⟨by omega, fun i => ?_⟩, by omega, ?_, ?_, ?_⟩
  · rw [coeff_iterate_derivative, h_step_39475]
    split_ifs with hi
    · refine aux_sym_6714 h_step_2695 (of_mvpoly_lem_268 ?_ (hν.2 _))
      calc (i + k).descFactorial k ≤ (i + k) ^ k := Nat.descFactorial_le_pow _ _
        _ ≤ (2 ^ g) ^ k := Nat.pow_le_pow_left ((by omega : i + k ≤ g).trans
            Nat.lt_two_pow_self.le) k
        _ ≤ (2 ^ g) ^ g := Nat.pow_le_pow_right (by positivity) (by omega)
        _ = 2 ^ (g * g) := (pow_mul 2 g g).symm
    · rw [smul_zero]
      exact ⟨by simp, by simp⟩
  · rw [leadingCoeff, aux_sym_1276]
    exact hlead
  · rw [heval, h_step_55241, aux_sym_6142]
  · rw [← Function.iterate_succ_apply' derivative, heval, h_step_55241]
    exact aux_sym_6640

end aux_sym_5167.aux_sym_3096.aux_sym_7037
