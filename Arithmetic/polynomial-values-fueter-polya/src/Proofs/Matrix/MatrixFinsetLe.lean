module
public import Proofs.Complex.ComplexMod12

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs6785.aux_sym_5642

namespace AuxNs5724

variable {d : ℕ}

theorem aux_le_lem_1963 (x : Fin d → ℤ) : 0 ≤ aux_sym_552 x :=
  Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd (s := Finset.univ) (f := x))

theorem aux_lem_25562 (x : Fin d → ℤ) (i : Fin d) : aux_sym_552 x ∣ x i :=
  Finset.gcd_dvd (Finset.mem_univ i)

theorem aux_iff_lem_1070 (x : Fin d → ℤ) : aux_sym_552 x = 0 ↔ x = 0 := by
  unfold aux_sym_552
  rw [Finset.gcd_eq_zero_iff, funext_iff]
  simp

theorem aux_eq_lem_9226 (x : Fin d → ℤ) : x = aux_sym_552 x • aux_sym_497 x := by
  funext i
  simp only [aux_sym_497, Pi.smul_apply, smul_eq_mul]
  exact (Int.mul_ediv_cancel' (aux_lem_25562 x i)).symm

theorem aux_eq_lem_15440 {x : Fin d → ℤ} (hx : x ≠ 0) : aux_sym_552 (aux_sym_497 x) = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.1 hx
  exact Finset.gcd_div_eq_one (Finset.mem_univ i) hi

theorem aux_eq_lem_860 (x : Fin d → ℤ) : aux_sym_552 (-x) = aux_sym_552 x := by
  apply Int.dvd_antisymm (aux_le_lem_1963 _) (aux_le_lem_1963 _)
  · exact Finset.dvd_gcd fun i _ => by simpa using aux_lem_25562 (-x) i
  · exact Finset.dvd_gcd fun i _ => by simpa using (aux_lem_25562 x i).neg_right

theorem aux_eq_lem_1411 (x : Fin d → ℤ) : aux_sym_497 (-x) = -aux_sym_497 x := by
  funext i
  simp only [aux_sym_497, aux_eq_lem_860, Pi.neg_apply]
  exact Int.neg_ediv_of_dvd (aux_lem_25562 x i)

theorem aux_eq_lem_212 (x y : Fin d → ℤ) : x ⬝ᵥ y = aux_sym_552 x * (aux_sym_497 x ⬝ᵥ y) := by
  conv_lhs => rw [aux_eq_lem_9226 x]
  rw [smul_dotProduct, smul_eq_mul]

theorem aux_le_lem_8056 (x : Fin d → ℤ) : 0 ≤ aux_sym_3072 x := by
  unfold aux_sym_3072 dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)

theorem aux_eq_lem_9913 (x : Fin d → ℤ) : aux_sym_3072 x = aux_sym_552 x ^ 2 * aux_sym_3072 (aux_sym_497 x) := by
  unfold aux_sym_3072
  conv_lhs => rw [aux_eq_lem_9226 x]
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, sq, mul_assoc]

end AuxNs5724

open AuxNs5724 in
theorem aux_lem_6317 : AuxNs5724 := by
  intro d x y
  refine ⟨aux_le_lem_1963 x, aux_lem_25562 x, fun hx => ⟨?_, aux_eq_lem_15440 hx⟩,
    aux_eq_lem_9226 x, ?_, ?_, ?_⟩
  · exact lt_of_le_of_ne (aux_le_lem_1963 x) fun h => hx ((aux_iff_lem_1070 x).1 h.symm)
  · rw [aux_eq_lem_1411]
    simp [aux_sym_3072]
  · rw [aux_eq_lem_212, mul_eq_zero, aux_iff_lem_1070, or_comm]
  · rcases eq_or_ne x 0 with hx | hx
    · have h0 : aux_sym_497 x = 0 := by
        funext i
        simp [aux_sym_497, hx]
      rw [h0, hx]
    · have hg : 1 ≤ aux_sym_552 x := lt_of_le_of_ne (aux_le_lem_1963 x)
        (fun h => hx ((aux_iff_lem_1070 x).1 h.symm))
      rw [aux_eq_lem_9913 x]
      have hp := aux_le_lem_8056 (aux_sym_497 x)
      have : 1 ≤ aux_sym_552 x ^ 2 := one_le_pow₀ hg
      nlinarith

end aux_sym_5167.AuxNs6785.aux_sym_5642
