module
public import Proofs.Topology.TendstoNhdsFilter16

@[expose] public section

namespace aux_sym_5167.AuxNs3164.AuxNs3439

namespace AuxNs6507

private theorem aux_le_lem_5285 {A : ℝ} {a g G : ℕ} (hAa : A ≤ a) (hg : 1 ≤ g) (h_step_47354 : g ≤ G) :
    (g : ℝ) ^ A ≤ (G : ℝ) ^ a := by
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  calc (g : ℝ) ^ A ≤ (g : ℝ) ^ (a : ℝ) := Real.rpow_le_rpow_of_exponent_le hg' hAa
    _ = (g : ℝ) ^ a := Real.rpow_natCast _ _
    _ ≤ (G : ℝ) ^ a := pow_le_pow_left₀ (by positivity) (by exact_mod_cast h_step_47354) _

private theorem finset_sum_le_lem_27 {A : ℝ} {a j G : ℕ} (hAa : A ≤ a) (u v : ℕ → ℝ)
    (huv : ∀ g ∈ Finset.Icc 1 G,
      |u g - v g| ≤ 1 / (((2 * (j + 1) * G ^ (a + 1) : ℕ) : ℝ) + 1)) :
    |(∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A * u g) - ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A * v g| ≤
      1 / (2 * ((j : ℝ) + 1)) := by
  set D : ℝ := ((2 * (j + 1) * G ^ (a + 1) : ℕ) : ℝ) + 1 with hD
  have h_step_19598 : 0 < D := by positivity
  rw [← Finset.sum_sub_distrib]
  calc |∑ g ∈ Finset.Icc 1 G, ((g : ℝ) ^ A * u g - (g : ℝ) ^ A * v g)|
      ≤ ∑ g ∈ Finset.Icc 1 G, |(g : ℝ) ^ A * u g - (g : ℝ) ^ A * v g| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _g ∈ Finset.Icc 1 G, (G : ℝ) ^ a * (1 / D) := by
        refine Finset.sum_le_sum fun g hg => ?_
        obtain ⟨hg1, h_step_47354⟩ := Finset.mem_Icc.1 hg
        rw [← mul_sub, abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
        exact mul_le_mul (aux_le_lem_5285 hAa hg1 h_step_47354) (huv g hg) (abs_nonneg _)
          (by positivity)
    _ = (G : ℝ) ^ (a + 1) / D := by
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, pow_succ]
        push_cast
        ring
    _ ≤ 1 / (2 * ((j : ℝ) + 1)) := by
        rw [div_le_div_iff₀ h_step_19598 (by positivity), hD]
        push_cast
        nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) G) (a + 1)]

private theorem aux_le_lem_1932 {T K : ℝ} {a j x N G : ℕ} (hx : 1 ≤ x)
    (hT : T ≤ (x : ℝ) ^ (a + 1) + K * N / G) (hN : 8 * (j + 1) * x ^ (a + 1) ≤ N)
    (hK : 8 * ((j : ℝ) + 1) * K ≤ G) (hG : 1 ≤ G) :
    T / N ≤ 1 / (4 * ((j : ℝ) + 1)) := by
  have hx' : (1 : ℝ) ≤ (x : ℝ) ^ (a + 1) := one_le_pow₀ (by exact_mod_cast hx)
  have hN' : 8 * ((j : ℝ) + 1) * (x : ℝ) ^ (a + 1) ≤ N := by exact_mod_cast hN
  have h_step_51548 : (0 : ℝ) < G := by exact_mod_cast hG
  have h_step_7190 : (0 : ℝ) < N := by nlinarith
  have hKN : K * N / G * (8 * ((j : ℝ) + 1)) ≤ N := by
    rw [div_mul_eq_mul_div, div_le_iff₀ h_step_51548]
    nlinarith
  rw [div_le_div_iff₀ h_step_7190 (by positivity)]
  nlinarith

private theorem aux_le_lem_8960 {H H' T T' J : ℝ} (aux_sym_5952 : 0 < J) (hH : |H - H'| ≤ 1 / (2 * J))
    (hT : 0 ≤ T) (aux_sym_9572 : T ≤ 1 / (4 * J)) (hT' : 0 ≤ T') (h_step_50869 : T' ≤ 1 / (4 * J)) :
    |(H + T) - (H' + T')| ≤ 1 / J := by
  have hsplit : (H + T) - (H' + T') = (H - H') + (T - T') := by ring
  have h_step_23329 : |T - T'| ≤ 1 / (4 * J) := abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hsum : 1 / (2 * J) + 1 / (4 * J) ≤ 1 / J := by
    rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) aux_sym_5952]
    nlinarith
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

end AuxNs6507

open AuxNs6507 in
theorem aux_lem_14697 : AuxNs6507 := by
  intro c hsplit htail hpat a A hA hAa j N N' hN hN'
  set G := auxDef_7104 a j with h_step_15761
  set x := auxDef_6470 c (a + 2) with h_step_5469
  have hG : 1 ≤ G := by simp [h_step_15761, auxDef_7104]
  have hx : 1 ≤ x := by simp [h_step_5469, auxDef_6470]
  have hstart : ∀ g ≤ G, auxDef_7076 g (2 * (j + 1) * G ^ (a + 1)) ≤ finsetSumDef_64 c a j := by
    intro g hg
    rw [finsetSumDef_64]
    refine le_trans ?_ (Nat.le_add_left _ _)
    exact Finset.single_le_sum (f := fun g => auxDef_7076 g (2 * (j + 1) * G ^ (a + 1)))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_of_le hg))
  have aux_sym_8976 : ∀ M, finsetSumDef_64 c a j ≤ M → 8 * (j + 1) * x ^ (a + 1) ≤ M := fun M hM =>
    le_trans (by rw [finsetSumDef_64]; exact Nat.le_add_right _ _) hM
  have hK : 8 * ((j : ℝ) + 1) * (2 ^ (a + 3) * (2 * (auxDef_2569 (a + 2) : ℝ))) ≤ G := by
    rw [h_step_15761, auxDef_7104]
    push_cast
    nlinarith
  have hhead : ∀ M : ℕ, (∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
      ({m : ℕ | 1 ≤ m ∧ m ≤ M ∧ Squarefree m ∧ auxDef_9466 m = g}.ncard : ℝ)) / M =
      ∑ g ∈ Finset.Icc 1 G, (g : ℝ) ^ A *
        (({m : ℕ | 1 ≤ m ∧ m ≤ M ∧ Squarefree m ∧ auxDef_9466 m = g}.ncard : ℝ) / M) := by
    intro M
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => mul_div_assoc _ _ _
  have h_step_48832 : ∀ M, finsetSumDef_64 c a j ≤ M →
      0 ≤ (∑ m ∈ Finset.Icc 1 M with Squarefree m ∧ G < auxDef_9466 m, (auxDef_9466 m : ℝ) ^ A) / M ∧
      (∑ m ∈ Finset.Icc 1 M with Squarefree m ∧ G < auxDef_9466 m, (auxDef_9466 m : ℝ) ^ A) / M ≤
        1 / (4 * ((j : ℝ) + 1)) := fun M hM =>
    ⟨div_nonneg (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Nat.cast_nonneg _), aux_le_lem_1932 hx (htail a A hA hAa G M hG) (aux_sym_8976 M hM) hK hG⟩
  rw [hsplit A G N, hsplit A G N', hhead N, hhead N']
  refine aux_le_lem_8960 (by positivity) (finset_sum_le_lem_27 hAa _ _ fun g hg => ?_)
    (h_step_48832 N hN).1 (h_step_48832 N hN).2 (h_step_48832 N' hN').1 (h_step_48832 N' hN').2
  obtain ⟨hg1, h_step_47354⟩ := Finset.mem_Icc.1 hg
  exact hpat g hg1 _ N N' ((hstart g h_step_47354).trans hN) ((hstart g h_step_47354).trans hN')

end aux_sym_5167.AuxNs3164.AuxNs3439
