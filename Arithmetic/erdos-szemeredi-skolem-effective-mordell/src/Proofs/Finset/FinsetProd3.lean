import Proofs.Prime.PrimeExpFinsetEq
import Proofs.NumberField.NumberFieldExpLog2
import Proofs.NumberField.NumberFieldFinset4
import Proofs.NumberField.NumberFieldPlaceIdealIff2
import Proofs.Finset.ExpFinsetCoeff

namespace aux_sym_5167.AuxNs288.AuxNs2543
open aux_sym_5167.AuxNs191.AuxNs380 aux_sym_5167.E.AuxNs6786

def InjectiveFromInternal (z : ℕ) : Prop := ∀ n : ℕ, Odd n → (fun x : ℕ => 2 ^ x)^[6] z ≤ n →
  Function.Injective fun p : ℚ × ℚ => p.1 ^ n + 3 * p.2 ^ n

theorem aux_lem_21624 {A : ℕ → ℕ → ℕ → ℕ} (hA : auxDef_7604 A) {B : ℕ} (hB : ∀ n ≤ 3, A n 1 0 ≤ B) : AuxNs3655 B := by
  intro r x hr hsum h_step_48919 hg i
  obtain ⟨n, rfl, two, three⟩ : ∃ n, r = n + 1 ∧ 2 ≤ n ∧ n ≤ 3 := ⟨r - 1, by omega, by omega, by omega⟩
  have h := exp_lem_52 hA aux_lem_13708 aux_lem_12412
    n 0 two x hsum hg h_step_48919 i
  have hR : ((aux_sym_4157.aux_sym_9553 (∏ j, x j).natAbs : ℕ) : ℝ) = ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    rfl
  rw [hR] at h
  simp only [Nat.cast_zero, zero_add, div_one] at h
  rw [show ((n.choose 2 : ℕ) : ℝ) + 1 = ((n.choose 2 + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast] at h
  have one : (1 : ℝ) ≤ ∏ p ∈ (∏ j, x j).natAbs.primeFactors, (p : ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.one_le_cast.2 (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have four : n.choose 2 + 1 ≤ 4 := Nat.succ_le_succ (Nat.choose_le_choose 2 three)
  exact h.trans (mul_le_mul (Real.exp_le_exp.2 (Nat.cast_le.2 (hB n three))) (pow_le_pow_right₀ one four)
    (by positivity) (Real.exp_pos _).le)

theorem aux_lt_lem_554 {u v : ℕ} (two : 2 ≤ u) (lt : u + 1 ≤ v) : 24 + 2 * 2 ^ 2 ^ u < 2 ^ 2 ^ v := by
  have h₁ : 2 ^ 2 ≤ 2 ^ u := Nat.pow_le_pow_right two_pos two
  have h₂ : 2 ^ (u + 1) ≤ 2 ^ v := Nat.pow_le_pow_right two_pos lt
  have h₃ : 2 ^ 4 ≤ 2 ^ 2 ^ u := Nat.pow_le_pow_right two_pos h₁
  have h₄ : 2 ^ (2 ^ u + 2) ≤ 2 ^ 2 ^ v := Nat.pow_le_pow_right two_pos (by omega)
  rw [pow_add] at h₄
  omega

theorem aux_lem_6055 (h z : ℕ) : (fun x : ℕ => 2 ^ x)^[h] z = aux_sym_4157.aux_sym_8097 h z := by
  induction h with
  | zero => rfl
  | succ h ih => rw [Function.iterate_succ_apply', ih, aux_sym_4157.aux_sym_8097]

theorem aux_lem_24142 (z : ℕ) (hz : 421 ≤ z) : InjectiveFromInternal z := fun n odd le => by
  obtain ⟨y, rfl⟩ : ∃ y, z = y + 400 + 1 := ⟨z - 401, by omega⟩
  refine aux_lem_15889 (2 ^ 2 ^ aux_sym_4157.aux_sym_8097 4 (y + 400)) (aux_lem_21624 (aux_lem_32580 aux_lem_19873
    aux_lem_26932 aux_lem_1290 aux_lem_22149 aux_lem_21997)
      fun m hm => AuxNs2861.aux_lem_22000 (by omega) (by omega) (by omega)) n odd ?_
  rw [aux_lem_6055, aux_sym_4157.aux_sym_8097, aux_sym_4157.aux_sym_8097] at le
  exact (aux_lt_lem_554 (le_trans (by omega) (aux_le_lem_8039 4 (y + 400))) (aux_le_lem_8774 4 (y + 400) 1)).trans_le le

theorem injectiveFrom_421 : InjectiveFromInternal 421 := aux_lem_24142 421 le_rfl

end aux_sym_5167.AuxNs288.AuxNs2543
