import Proofs.Matrix.MatrixSubgroupComplex
import Proofs.Scheme.SchemeRingHomAlgHomLe
import Proofs.Matrix.MatrixFinrankComplex
import Proofs.NumberField.NumberFieldMatrixFinrankNeZero3
import Proofs.Matrix.MatrixSubgroupComplexEq4
import Proofs.Matrix.MatrixLinearMapComplex14

namespace AuxNs4304

open Finset

open private aux_le_lem_3831 ring_hom_le_lem_5 from Proofs.Scheme.SchemeRingHomAlgHomLe

private theorem sum_le_lem_136 (f : ℕ → ℕ → ℕ) {g k t : ℕ} (h : g + k ≤ t) :
    f g k ≤ ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  (single_le_sum (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega))).trans
    (single_le_sum (f := fun g => ∑ k ∈ range (t + 1), f g k) (fun _ _ => Nat.zero_le _) (mem_range.2 (by omega)))

theorem AuxNs3983.AuxNs6579.aux_le_lem_3631 {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ} (aux_sym_3533 : AuxNs2565.AuxNs2475 e C)
    {g k t : ℕ} {X : AuxNs3983 g k ⊤} (ht : g + k ≤ t) (h : X.AuxNs6579 (sumDef_223 e t)) :
    X.aux_decl_66.encard ≤ sumDef_22 e C t := by
  have h_step_21241 : 8 ∣ 2 * aux_sym_5756 g := ((pow_dvd_pow 2 (show 3 ≤ g + 4 by omega)).mul_right _).mul_left 2
  refine (h.aux_le_lem_121 aux_sym_3533 (aux_lem_23860 le_rfl ((by norm_num : 4 ∣ 8).trans h_step_21241))
    (by rw [aux_sym_5756]; positivity) h_step_21241 (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) rfl rfl
    ((Nat.factorial_dvd_factorial ?_).mul_left 2)).trans (Nat.cast_le.2 ?_)
  · refine le_trans ?_ (sum_le_lem_136 _ ht)
    exact le_rfl
  · unfold sumDef_22
    refine le_trans ?_ (sum_le_lem_136 _ ht)
    exact le_rfl

theorem aux_lem_27316 : auxDef_8914 := by
  intro e C aux_sym_3533 g d K _ A hK hA
  obtain ⟨Γ, X, i₀, i₁, hX⟩ := ne_zero_of_number_field_finrank_lem_2 A (add_le_add hA hK)
  obtain ⟨Y, hY⟩ := aux_lem_14550 _ Γ X i₀
  have hG : 8 * SchemeGaloisNs.dim A * Γ.index ≤ 8 * g * auxDef_11901 (g + d) := by gcongr
  have bound := aux_le_lem_3831 aux_lem_23054 (c := fun t => (aux_sym_5676 (t + sumDef_223 e t)).factorial)
    (B := sumDef_22 e C) (fun _ => Nat.factorial_ne_zero _) (fun t g k X ht => (em _).imp
      (AuxNs3983.AuxNs6579.aux_le_lem_3631 aux_sym_3533 ht) (X.eq_of_subgroup_complex_lem_5 (Nat.add_le_add_right ht _)
        (mul_ne_zero two_ne_zero (Nat.factorial_ne_zero _)) (even_two_mul _))) _ _ 1 Y hG (Nat.lt_succ_of_le hG)
  rw [Nat.cast_one, one_mul] at bound
  have k := hX.trans (hY.trans bound)
  exact ⟨(ring_hom_le_lem_5 A).trans k, k⟩

end AuxNs4304
