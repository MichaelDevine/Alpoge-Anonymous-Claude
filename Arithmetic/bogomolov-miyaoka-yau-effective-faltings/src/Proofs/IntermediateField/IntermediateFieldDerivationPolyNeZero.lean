module
public import Proofs.IntermediateField.IntermediateFieldDerivationLinearMapEqZero
public import Proofs.IntermediateField.IntermediateFieldDerivationPolyEqZero2

@[expose] public section

noncomputable section

open aux_sym_6463.V AuxNs4718 Polynomial IntermediateField
open scoped WithZero Polynomial.Bivariate

namespace aux_sym_5167.aux_sym_3096

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [aux_sym_6047 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

theorem aux_ne_zero_lem_1182 (hx : auxDef_12956 k x) (h : F) :
    x ^ (p - 1) + aux_sym_1376 k x h ≠ 0 := by
  intro hsum
  have hneg : x ^ (p - 1) = aux_sym_1376 k x (-h) := by
    rw [map_neg]
    exact eq_neg_of_add_eq_zero_left hsum
  have h1 := aux_eq_lem_8594 p hx
  rw [hneg, aux_eq_zero_lem_2027 p hx] at h1
  exact zero_ne_one h1

theorem aux_eq_lem_3336 (hx : auxDef_12956 k x) {f : F} (hf : aux_sym_1376 k x f = 0) :
    ∃ c : F, f = c ^ p := by
  have hp : p.Prime := Fact.out
  obtain ⟨c, hc, -⟩ := sum_eq_lem_833 p hx f
  have hD : ∀ i : ℕ, x * aux_sym_1376 k x (x ^ i) = (i : F) * x ^ i := by
    intro i
    cases i with
    | zero => simp
    | succ n =>
      rw [Derivation.leibniz_pow, aux_eq_lem_14274 hx, nsmul_eq_mul, smul_eq_mul, mul_one,
        Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
  have h_step_34589 : ∀ n : ℕ, (n : F) ^ p = n := fun n => by rw [← frobenius_def, map_natCast]
  have hsum : x * aux_sym_1376 k x f = ∑ i : Fin p, (((i : ℕ) : F) * c i) ^ p * x ^ (i : ℕ) := by
    conv_lhs => rw [hc]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Derivation.leibniz, aux_eq_zero_lem_1584 p, smul_zero, add_zero, smul_eq_mul,
      mul_left_comm, hD, mul_pow, h_step_34589]
    ring
  rw [hf, mul_zero] at hsum
  have aux_sym_6647 : (0 : F) = ∑ i : Fin p, (fun _ : Fin p => (0 : F)) i ^ p * x ^ (i : ℕ) := by
    simp [zero_pow hp.ne_zero]
  have h_step_36023 := (sum_eq_lem_833 p hx 0).unique hsum aux_sym_6647
  have hci : ∀ i : Fin p, (i : ℕ) ≠ 0 → c i = 0 := by
    intro i hi
    have h := congrFun h_step_36023 i
    have aux_sym_8036 : ((i : ℕ) : F) ≠ 0 := by
      rw [Ne, CharP.cast_eq_zero_iff F p]
      exact fun hdvd => hi (Nat.eq_zero_of_dvd_of_lt hdvd i.isLt)
    exact (mul_eq_zero.mp h).resolve_left aux_sym_8036
  refine ⟨c ⟨0, hp.pos⟩, ?_⟩
  rw [hc, Finset.sum_eq_single ⟨0, hp.pos⟩]
  · simp
  · intro i _ hi
    have hi' : (i : ℕ) ≠ 0 := fun h0 => hi (Fin.ext h0)
    rw [hci i hi', zero_pow hp.ne_zero, zero_mul]
  · intro h0
    exact absurd (Finset.mem_univ _) h0

end aux_sym_5167.aux_sym_3096
