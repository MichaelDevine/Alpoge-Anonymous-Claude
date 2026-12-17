import Proofs.NumberField.NumberFieldEnnrealNnreal3

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887 aux_sym_4249.aux_sym_10033

namespace AuxNs2890

theorem aux_lem_12051 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) (e : ℕ) : A.B.toAuxStruct53.AuxNs457 (E.aux_decl_973 e) :=
  (E.aux_lem_23312 (fun v => (E.fin v).2) e e).2

theorem aux_le_lem_10627 {p : ℤ × ℤ} (h : IsCoprime p.1 p.2) : 1 ≤ max p.1.natAbs p.2.natAbs := by
  by_contra hlt
  have h₁ : p.1 = 0 := by omega
  have h₂ : p.2 = 0 := by omega
  rw [h₁, h₂] at h
  exact not_isCoprime_zero_zero h

theorem aux_le_lem_9271 (p : ℤ × ℤ) (j : ℕ) (u : Unit) (i : Fin (j + 1)) :
    (aux_sym_8762 p (j + 1) u i).natAbs ≤ max p.1.natAbs p.2.natAbs ^ j := by
  have hi : (i : ℕ) ≤ j := Nat.lt_succ_iff.1 i.2
  have split : j = i + (j + 1 - 1 - i) := by omega
  conv_rhs => rw [split, pow_add]
  simp only [aux_sym_8762, Int.natAbs_mul, Int.natAbs_pow]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_left _ _) _) (Nat.pow_le_pow_left (le_max_right _ _) _)

theorem aux_lem_26508 (A : AuxStruct6) {k : ℕ} (E : A.B.AuxNs3693 k) {p : ℤ × ℤ} (hp : E.aux_sym_10349 ((p.1 : A.F), (p.2 : A.F)))
    (j : ℕ) : (E.aux_decl_973 (j + 1)).map (aux_sym_9362 A.F (aux_sym_8762 p (j + 1))) =
      (E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))).step ((E.aux_sym_5734 : ℝ) - j) := by
  have hidx : E.aux_sym_204 ((E.aux_sym_5734 : ℝ) - j) = j + 1 := by
    show ((E.aux_sym_5734 : ℤ) - ⌈(E.aux_sym_5734 : ℝ) - j⌉ + 1).toNat = j + 1
    have : ⌈(E.aux_sym_5734 : ℝ) - j⌉ = (E.aux_sym_5734 : ℤ) - j := by
      rw [show (E.aux_sym_5734 : ℝ) - j = (((E.aux_sym_5734 : ℤ) - j : ℤ) : ℝ) by push_cast; ring, Int.ceil_intCast]
    omega
  rw [E.aux_eq_lem_9223 hp, hidx]
  exact congrArg (fun t => (E.aux_decl_973 (j + 1)).map t) (eq_of_ring_hom_lem_368 (Int.castRingHom A.F) p (j + 1))

end AuxNs2890

open AuxNs2890 in
theorem aux_lem_17909 : ∀ (_ : aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs3802.AuxNs3938), auxDef_3456 := by
  intro h_step_48409 A k E p j hcop hp hj
  have pos := aux_le_lem_10627 hcop
  have K := h_step_48409 A (aux_sym_8762 p (j + 1)) (E.aux_decl_973 (j + 1)) (max p.1.natAbs p.2.natAbs ^ j)
    (aux_lem_12051 A E (j + 1)) (pow_ne_zero j (by omega)) (aux_le_lem_9271 p j)
  rw [aux_lem_26508 A E hp j, Fintype.card_fin, Fintype.card_unit, Nat.cast_pow, Real.log_pow] at K
  have hm : aux_sym_9945 (j + 1 + 1) ≤ aux_sym_9945 (4 * E.aux_sym_5734 + 1) := aux_lem_27594 (by omega)
  have h₀ := aux_le_lem_949 (4 * E.aux_sym_5734 + 1)
  have hK : aux_sym_219 A (E.aux_decl_973 (j + 1)) (aux_sym_8762 p (j + 1)) ≤
      aux_sym_3844.aux_sym_6360 ((E.aux_sym_347 ((p.1 : A.F), (p.2 : A.F))).step ((E.aux_sym_5734 : ℝ) - j)) * (j * ht p) + 2 * aux_sym_9945 (j + 1 + 1) := by
    unfold aux_sym_219
    rw [ht, aux_lem_26508 A E hp j]
    exact K
  linarith

end aux_sym_5167.aux_sym_10058.AuxNs263.AuxNs2064
