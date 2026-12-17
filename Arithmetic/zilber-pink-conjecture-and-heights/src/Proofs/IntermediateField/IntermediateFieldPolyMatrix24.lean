import Proofs.General.Card32
import Proofs.General.AuxLeLemmas198
import Proofs.General.Log27

set_option autoImplicit false
noncomputable section
namespace aux_sym_4729.AuxNs619
open aux_sym_6671 AuxNs4961 Matrix
open aux_sym_6671.Top (auxDef_13952 AuxNs3660)
open aux_sym_9078 (aux_sym_6975)
open scoped IntermediateField
section
variable (S : aux_sym_10109) (D : AuxStruct54) (U₀ : aux_sym_5898 D.n) (g : ℕ)
def auxDef_12101 (κ : Type) [Fintype κ] [DecidableEq κ] (c : ℝ) := aux_sym_2926 fun h : aux_sym_9078.aux_sym_7618 ∧ 0 < c => aux_sym_6671.R.aux_sym_6198 h.1 κ h.2
def auxDef_9286 := aux_sym_2926 fun h : False => aux_sym_4958.aux_decl_297 h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def auxDef_12467 (M : ℕ) := aux_sym_2926 fun h : False => aux_sym_4958.aux_sym_1746 (g := g) (M := M) (c := 1) (𝒯 := ∅) h.elim h.elim h.elim h.elim h.elim
def auxDef_5104 := aux_sym_2926 fun h : False => aux_sym_4958.finrank_ring_hom_le_lem_4 h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def auxDef_474 := aux_sym_2926 fun h : False => aux_sym_4958.den h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim g
def auxDef_6579 := aux_sym_2926 fun h : False => aux_sym_4958.complex_lem_213 h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim h.elim
  h.elim h.elim h.elim g
def auxDef_12930 := aux_sym_2926 fun h : aux_sym_3199.auxDef_5261 => h g
def auxDef_6282 := aux_sym_2926 fun h => aux_sym_4958.AuxNs2526.aux_lem_19665 h g
def auxDef_6422 := aux_sym_2926 fun h : aux_sym_4958.aux_sym_6467 S => h D g
def auxDef_10851 := aux_sym_2926 fun h : aux_sym_4958.cardDef_149 => h D g
def auxDef_6678 := aux_sym_2926 fun h => aux_sym_4958.aux_eq_lem_3283 h D g
def auxDef_10661 := aux_sym_2926 fun h : aux_sym_4958.auxDef_388 => h D g
def auxDef_1804 := aux_sym_2926 fun h : aux_sym_4958.aux_sym_4503 => h D g
def auxDef_9881 := aux_sym_2926 fun h : aux_sym_4958.auxDef_144 => h D g
def auxDef_4318 := aux_sym_2926 fun h : aux_sym_3199.finrankCardDef S => h D g
def auxDef_9470 := aux_sym_2926 fun h => aux_sym_3199.AuxNs176.aux_sym_1289 h D
def auxDef_9656 := aux_sym_2926 fun h : aux_sym_3199.complexDef_162 => h D
def auxDef_11944 := aux_sym_2926 fun h : aux_sym_3199.AuxNs2552 => h D
def primeDef_52 (l : ℕ) [Fact l.Prime] := aux_sym_2926 fun h : False => aux_sym_3199.aux_sym_1065.aux_sym_6716 h.elim h.elim h.elim D l
def auxDef_496 := aux_sym_2926 fun h : False => aux_sym_3199.aux_sym_1065.finrank_subgroup_le_lem h.elim h.elim
def auxDef_2161 := aux_sym_2926 fun h : aux_sym_2639.auxDef_3853 S ∧ auxDef_13952 D => aux_sym_3065.B.aux_sym_5212 h.1 h.2
def auxDef_8302 := aux_sym_2926 fun h : aux_sym_3199.auxDef_11570 S ∧ AuxNs3660 D U₀ => h.1 D U₀ h.2
def auxDef_5195 := aux_sym_2926 fun h : aux_sym_3199.auxDef_9620 S ∧ AuxNs3660 D U₀ => h.1 D U₀ h.2
def auxDef_7565 := aux_sym_2926 fun h : aux_sym_3199.auxDef_3992 S ∧ AuxNs3660 D U₀ => h.1 D U₀ h.2
def auxDef_2971 := aux_sym_2926 fun h : aux_sym_3199.auxDef_12462 S ∧ AuxNs3660 D U₀ => h.1 D U₀ h.2
def auxDef_2843 (c₀ : ℕ) := aux_sym_2926 fun h : aux_sym_3199.AuxNs488 => h D.n D.L (aux_sym_6975 g) c₀ ⟨_, D.mem⟩
end
abbrev aux_sym_9563 (k R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ A k R, P c
abbrev aux_sym_3759 (R : ℕ) (P : ℕ → Prop) : Prop := ∃ c ≤ R, P c

variable {x u v a b j R : ℕ}
theorem aux_sym_7410 (p : u ≤ (x + 2) ^ a) (q : v ≤ (x + 2) ^ b) : u * v ≤ (x + 2) ^ (a + b) := pow_add (x + 2) a b ▸ Nat.mul_le_mul p q
theorem aux_le_lem_1436 (p : u ≤ (x + 2) ^ a) (n : ℕ) : u ^ n ≤ (x + 2) ^ (a * n) := pow_mul (x + 2) a n ▸ Nat.pow_le_pow_left p n
theorem aux_sym_4611 : x ≤ (x + 2) ^ 1 := by rw [pow_one]; omega
theorem aux_sym_5202 (a : ℕ) : a ≤ (x + 2) ^ a := (Nat.lt_pow_self (by omega)).le
theorem aux_sym_3147 (p : u ≤ (x + 2) ^ a) (q : v ≤ (x + 2) ^ b) : u + v ≤ (x + 2) ^ (a + b + 1) := by
  have := p.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have := q.trans (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [pow_succ]; nlinarith
theorem aux_decl_298 (p : a ≤ A j R) : a.primeFactors.card ≤ A j R := ((Finset.card_le_card fun _ h => Finset.mem_Icc.2
  ⟨Nat.pos_of_mem_primeFactors h, Nat.le_of_mem_primeFactors h⟩).trans_eq (by simp)).trans p
theorem aux_sym_53 {z : ℂ} {n : ℕ} (h : IsPrimitiveRoot z n) (p : 0 < n) : Module.finrank ℚ ℚ⟮z⟯ ≤ n := by
  rw [IntermediateField.adjoin.finrank (h.isIntegral p).tower_top]
  exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z (p := Polynomial.X ^ n - Polynomial.C 1) (by simp [h.pow_eq_one]))
    (Polynomial.X_pow_sub_C_ne_zero p 1)).trans_eq Polynomial.natDegree_X_pow_sub_C
theorem aux_sym_5284 {D : AuxStruct54} (B : aux_sym_6058 R) (s : aux_sym_1601 D R) : (aux_sym_9261 D.L ℤ).det.natAbs ≤ A 9 R := by
  have n := s.1
  have e : ∀ i j k, |D.L.c i j k| ≤ R := fun i j k => by rw [Int.abs_eq_natAbs]; exact_mod_cast s.2 i j k
  have := det_le (A := aux_sym_9261 D.L ℤ) (abv := AbsoluteValue.abs) (x := (D.n * (D.n * (R * R)) : ℕ)) fun i j => by
    show |∑ a, ∑ b, D.L.c i a b * D.L.c j b a| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((D.n * (R * R) : ℕ) : ℤ) fun a _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((R * R : ℕ) : ℤ) fun b _ => ?_).trans_eq
        (by simp))).trans_eq (by simp))
    rw [abs_mul, Nat.cast_mul]
    exact mul_le_mul (e _ _ _) (e _ _ _) (abs_nonneg _) (Nat.cast_nonneg _)
  rw [Fintype.card_fin, AbsoluteValue.abs_apply, Int.abs_eq_natAbs, nsmul_eq_mul] at this
  exact (show _ ≤ D.n.factorial * (D.n * (D.n * (R * R))) ^ D.n by exact_mod_cast this).trans
    (aux_sym_255 B (aux_sym_3081 B (aux_sym_151 n)) (aux_sym_9569 B (aux_sym_255 B (aux_sym_151 n) (aux_sym_255 B (aux_sym_151 n) (aux_sym_255 B (aux_sym_151 le_rfl) (aux_sym_151 le_rfl)))) (aux_sym_151 n)))
theorem aux_sym_8819 {D : AuxStruct54} {Γ : Subring ℚ} (h : (((aux_sym_9261 D.L ℤ).det.natAbs : ℕ) : ℚ)⁻¹ ∈ Γ) : (aux_sym_9261 D.L ℚ)⁻¹ ∈ Γ.matrix := fun i j => by
  have e : aux_sym_9261 D.L ℚ = (Int.castRingHom ℚ).mapMatrix (aux_sym_9261 D.L ℤ) := by ext; simp [aux_sym_9261]
  rw [inv_def, Ring.inverse_eq_inv', e, ← RingHom.map_det, ← RingHom.map_adjugate]
  refine Γ.mul_mem ?_ (intCast_mem Γ _)
  rw [Nat.cast_natAbs] at h
  rcases abs_choice (aux_sym_9261 D.L ℤ).det with o | o <;> rw [o] at h
  · exact h
  · rw [Int.cast_neg, inv_neg] at h; exact neg_mem_iff.1 h
end aux_sym_4729.AuxNs619
