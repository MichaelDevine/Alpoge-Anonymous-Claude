module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly121

@[expose] public section

namespace AuxNs3019.AuxNs5030

private lemma mvpoly_eval_of_prime_lem (F : MvPolynomial (Fin 0) ℤ) (hF : F ≠ 0) (H : ℕ)
    (hH : ∀ s, |F.coeff s| ≤ (H : ℤ)) (x : Fin 0 → ℤ) (p : ℕ) (hp : p.Prime) (h_step_27425 : H < p) :
    ¬ (p : ℤ) ^ 2 ∣ MvPolynomial.eval x F := by
  intro hdvd
  have h_step_45528 : F = MvPolynomial.C (F.coeff 0) := MvPolynomial.eq_C_of_isEmpty F
  have hc : F.coeff 0 ≠ 0 := by
    intro h0
    exact hF (by rw [h_step_45528, h0, map_zero])
  rw [h_step_45528, MvPolynomial.eval_C] at hdvd
  have hle : ((p : ℤ) ^ 2).natAbs ≤ (F.coeff 0).natAbs := Int.natAbs_le_of_dvd_ne_zero hdvd hc
  have h_step_39626 : (F.coeff 0).natAbs ≤ H := by
    have := hH 0
    rw [Int.abs_eq_natAbs] at this
    omega
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hpp : p ≤ p ^ 2 := by nlinarith
  rw [Int.natAbs_pow, Int.natAbs_natCast] at hle
  omega

theorem aux_lem_7988 : auxDef_3236 := by
  classical
  intro C F hF e H hsize a b X _ lo hi _
  have hF0 : F ≠ 0 := by
    rintro rfl
    simp at hF
  have h_step_40890 : aux_sym_4560 F (auxDef_1188 0 e H a b) lo hi = 0 := by
    unfold aux_sym_4560
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro x - ⟨p, hp, hpz, hdvd⟩
    exact mvpoly_eval_of_prime_lem F hF0 H hsize.2 x p hp (by simpa [auxDef_1188] using hpz) hdvd
  rw [h_step_40890, Nat.cast_zero]
  positivity

end AuxNs3019.AuxNs5030

end
