module
public import Proofs.Matrix.MatrixDetCard2

@[expose] public section

open scoped BigOperators

namespace aux_sym_5167.aux_sym_10678.AuxNs460

open aux_sym_5167.aux_sym_10678.Core

def auxDef_13094 {ι : Type} (y : ι → ℤ) (U : ℤ) : AddSubgroup (ι → ℤ) where
  carrier := {v | ∃ s : ℤ, ∃ w : ι → ℤ, v = s • y + U • w}
  add_mem' := by
    rintro _ _ ⟨s, w, rfl⟩ ⟨s', w', rfl⟩
    exact ⟨s + s', w + w', by rw [add_smul, smul_add]; abel⟩
  zero_mem' := ⟨0, 0, by simp⟩
  neg_mem' := by
    rintro _ ⟨s, w, rfl⟩
    exact ⟨-s, -w, by rw [neg_smul, smul_neg, neg_add]⟩

theorem aux_iff_lem_1965 {ι : Type} (y : ι → ℤ) (U : ℤ) (v : ι → ℤ) :
    v ∈ auxDef_13094 y U ↔ ∃ s : ℤ, ∃ w : ι → ℤ, v = s • y + U • w :=
  Iff.rfl

theorem of_sum_lem_12 {ι : Type} [Fintype ι] (y : ι → ℤ) (U B : ℕ)
    (hU : (B : ℤ) * ∑ i, |y i| < U)
    (hy : ∀ μ : ι → ℤ, (∀ i, |μ i| ≤ B) → ∑ i, μ i * y i = 0 → μ = 0) :
    sumDef_126 (auxDef_13094 y U) U B := by
  intro μ hμ h_step_35907
  apply hy μ hμ
  have hmem : y ∈ auxDef_13094 y U := (aux_iff_lem_1965 _ _ _).2 ⟨1, 0, by simp⟩
  refine Int.eq_zero_of_abs_lt_dvd (h_step_35907 y hmem) ?_
  calc |∑ i, μ i * y i| ≤ ∑ i, |μ i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, (B : ℤ) * |y i| := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hμ i) (abs_nonneg _)
    _ = (B : ℤ) * ∑ i, |y i| := (Finset.mul_sum _ _ _).symm
    _ < U := hU

theorem aux_le_lem_5328 (M B : ℕ) (hB : 0 < B) : √((M : ℝ) / B) ≤ M + 1 := by
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have aux_sym_9596 : (M : ℝ) / B ≤ ((M : ℝ) + 1) ^ 2 :=
    calc (M : ℝ) / B ≤ M := div_le_self hM hB1
      _ ≤ ((M : ℝ) + 1) ^ 2 := by nlinarith
  calc √((M : ℝ) / B) ≤ √(((M : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt aux_sym_9596
    _ = M + 1 := Real.sqrt_sq (by positivity)

theorem aux_lem_14980 : auxDef_11614 := by
  intro hind ι _ _ y U B hB hU hy
  have h_step_23455 : (0 : ℤ) < U :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _)) hU
  have h_step_20974 : 0 < U := by exact_mod_cast h_step_23455
  obtain ⟨v, h_step_54734, aux_sym_6395, hbound⟩ := hind ι (auxDef_13094 y U) U B h_step_20974 hB
    (fun w => (aux_iff_lem_1965 _ _ _).2 ⟨0, w, by simp⟩)
    (of_sum_lem_12 y U B hU hy)
  choose s w' h_step_12413 using fun b => (aux_iff_lem_1965 _ _ _).1 (h_step_54734 b)
  have h_step_1963 : ∀ b, (((s b % (U : ℤ)).toNat : ℕ) : ℤ) = s b % U := fun b =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ h_step_23455.ne')
  have h_step_2030 : ∀ b i, (((s b % (U : ℤ)).toNat : ℕ) : ℤ) * y i + (U : ℤ) * (s b / U * y i + w' b i) =
      v b i := by
    intro b i
    rw [h_step_1963 b, h_step_12413 b]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination (y i) * Int.mul_ediv_add_emod (s b) U
  refine ⟨fun b => (s b % (U : ℤ)).toNat, fun b i => s b / U * y i + w' b i, ?_, ?_, ?_, ?_⟩
  · intro b
    beta_reduce
    have h1 := h_step_1963 b
    have h2 := Int.emod_lt_of_pos (s b) h_step_23455
    generalize s b % (U : ℤ) = r at h1 h2 ⊢
    omega
  · convert aux_sym_6395 using 2
    funext b i
    exact h_step_2030 b i
  · intro b i
    beta_reduce
    rw [h_step_2030 b i]
    exact hbound b i
  · intro b i
    beta_reduce
    have hk := h_step_2030 b i
    have aux_sym_4786 : (0 : ℤ) ≤ ((s b % (U : ℤ)).toNat : ℤ) := Int.natCast_nonneg _
    have hTU : ((s b % (U : ℤ)).toNat : ℤ) ≤ U := by
      rw [h_step_1963 b]; exact (Int.emod_lt_of_pos (s b) h_step_23455).le
    generalize ((s b % (U : ℤ)).toNat : ℤ) = T at hk aux_sym_4786 hTU
    generalize s b / (U : ℤ) * y i + w' b i = W at hk ⊢
    have h_step_7080 : (0 : ℝ) < U := by exact_mod_cast h_step_20974
    have h_step_36666 : (0 : ℝ) ≤ T := by exact_mod_cast aux_sym_4786
    have h_step_51686 : (T : ℝ) ≤ U := by exact_mod_cast hTU
    have hWr : (U : ℝ) * W = v b i - T * y i := by
      have h : (U : ℤ) * W = v b i - T * y i := by linarith
      exact_mod_cast h
    have hsq := aux_le_lem_5328 (Fintype.card ι) B hB
    have h1 : (U : ℝ) * |(W : ℝ)| ≤ U * (((Fintype.card ι : ℝ) + 1) ^ 2 + |(y i : ℝ)|) :=
      calc (U : ℝ) * |(W : ℝ)| = |(U : ℝ) * W| := by rw [abs_mul, abs_of_pos h_step_7080]
        _ = |(v b i : ℝ) - T * y i| := by rw [hWr]
        _ ≤ |(v b i : ℝ)| + |(T : ℝ) * y i| := abs_sub _ _
        _ = |(v b i : ℝ)| + T * |(y i : ℝ)| := by rw [abs_mul, abs_of_nonneg h_step_36666]
        _ ≤ U * (((Fintype.card ι : ℝ) + 1) * √((Fintype.card ι : ℝ) / B)) + U * |(y i : ℝ)| :=
            add_le_add (hbound b i) (mul_le_mul_of_nonneg_right h_step_51686 (abs_nonneg _))
        _ ≤ U * (((Fintype.card ι : ℝ) + 1) * ((Fintype.card ι : ℝ) + 1)) + U * |(y i : ℝ)| := by
            gcongr
        _ = U * (((Fintype.card ι : ℝ) + 1) ^ 2 + |(y i : ℝ)|) := by ring
    have h2 : |(W : ℝ)| ≤ |(y i : ℝ)| + ((Fintype.card ι : ℝ) + 1) ^ 2 := by
      have := le_of_mul_le_mul_left h1 h_step_7080
      linarith
    exact_mod_cast h2

end aux_sym_5167.aux_sym_10678.AuxNs460
