module
public import Proofs.Weierstrass.WeierstrassMatrixLinIndep2

@[expose] public section

namespace AuxNs3019.AuxNs6114.AuxNs3489

open aux_sym_4157 Real Module Matrix Complex
open scoped Classical

namespace AuxNs4652

theorem aux_ne_zero_lem_677 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

theorem norm_sum_le_of_zmod_lem_2 (h_step_54099 : AuxNs6721) {p : ℕ} [Fact p.Prime] {Λ : PeriodPair}
    {ι : Type} [Fintype ι] (T : ι → Finset (Fin 2 → ZMod p)) (h_step_23599 : AuxStruct253 Λ)
    (h0 : ∀ j, 0 ∉ T j) (hdisj : ∀ j k, j ≠ k → Disjoint (T j) (T k)) :
    ∑ j, ‖weierstrassZmodComplexDef_3 Λ (T j)‖ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by
  have hU : (0 : Fin 2 → ZMod p) ∉ Finset.univ.biUnion T := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact h0
  have h_step_16059 : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint T :=
    fun j _ k _ hjk => hdisj j k hjk
  calc ∑ j, ‖weierstrassZmodComplexDef_3 Λ (T j)‖
      ≤ ∑ j, ∑ a ∈ T j, ‖6 * Λ.weierstrassP (aux_sym_728 Λ a) ^ 2 - Λ.g₂ / 2‖ :=
        Finset.sum_le_sum fun j _ => norm_sum_le _ _
    _ = ∑ a ∈ Finset.univ.biUnion T, ‖6 * Λ.weierstrassP (aux_sym_728 Λ a) ^ 2 - Λ.g₂ / 2‖ :=
        (Finset.sum_biUnion h_step_16059).symm
    _ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := h_step_54099 p Λ _ h_step_23599 hU

theorem sum_le_lem_166 {ι : Type} [Fintype ι] (f : ι → ℝ) (B : ℝ) (hf : ∀ j, 0 ≤ f j)
    (hB : ∑ j, f j ≤ B) : ∑ j, f j ^ 2 ≤ B ^ 2 := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun j _ => hf j).trans hB
  calc ∑ j, f j ^ 2 ≤ ∑ j, B * f j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have : f j ≤ B := (Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ j)).trans hB
        nlinarith [hf j]
    _ = B * ∑ j, f j := by rw [Finset.mul_sum]
    _ ≤ B * B := mul_le_mul_of_nonneg_left hB hB0
    _ = B ^ 2 := by ring

theorem aux_le_lem_4345 {c s n d B P : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n)
    (hB : 0 < B) (hP : 0 < P) (hrank : c ^ 2 * d ≤ s * (c * B ^ 2)) (h_step_34892 : P * B ^ 2 ≤ 10 ^ 4 * c * n * d) :
    P ≤ 10 ^ 4 * s * n := by
  have aux_sym_4104 : 0 < B ^ 2 := by positivity
  rcases hc.eq_or_lt with h | h
  · subst h
    have : P * B ^ 2 ≤ 0 := by simpa using h_step_34892
    nlinarith [mul_pos hP aux_sym_4104]
  · have hcd : c * d ≤ s * B ^ 2 := by
      have : c * (c * d) ≤ c * (s * B ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this h
    have : P * B ^ 2 ≤ (10 ^ 4 * s * n) * B ^ 2 := by
      calc P * B ^ 2 ≤ 10 ^ 4 * c * n * d := h_step_34892
        _ = 10 ^ 4 * n * (c * d) := by ring
        _ ≤ 10 ^ 4 * n * (s * B ^ 2) := by gcongr
        _ = (10 ^ 4 * s * n) * B ^ 2 := by ring
    exact le_of_mul_le_mul_right this aux_sym_4104

end AuxNs4652

open AuxNs4652 in
theorem aux_lem_28323 : auxDef_5238 := by
  intro h_step_23585 h_step_54099 p _ Λ A ι _ S x δ h_step_23599 h0 aux_sym_1264 hmul hdisj hdiag h_step_34892
  set B : ℝ := 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4
  obtain ⟨s, hli, aux_sym_6778⟩ :=
    h_step_23585 ι (Matrix (Fin 2) (Fin 2) (ZMod p)) (fun i m => weierstrassZmodComplexDef_3 Λ (S i m)) x
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hB : 0 < B := by
    have : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (aux_ne_zero_lem_677 Λ)
    positivity
  have aux_sym_10077 : ∀ i, ∑ j, ‖weierstrassZmodComplexDef_3 Λ (S i (x j))‖ ^ 2 ≤ B ^ 2 := fun i =>
    sum_le_lem_166 _ _ (fun _ => norm_nonneg _)
      (norm_sum_le_of_zmod_lem_2 h_step_54099 (fun j => S i (x j)) h_step_23599 (fun j => h0 i _) (hdisj i))
  have htrace : ∑ i, weierstrassZmodComplexDef_3 Λ (S i (x i)) = (Fintype.card ι : ℂ) * δ := by
    simp [hdiag]
  have hrank : ((Fintype.card ι : ℝ)) ^ 2 * ‖δ‖ ^ 2 ≤ s.card * (Fintype.card ι * B ^ 2) := by
    have h1 : ‖∑ i, weierstrassZmodComplexDef_3 Λ (S i (x i))‖ ^ 2 = (Fintype.card ι : ℝ) ^ 2 * ‖δ‖ ^ 2 := by
      rw [htrace, norm_mul, Complex.norm_natCast, mul_pow]
    have h2 : ∑ i, ∑ j, ‖weierstrassZmodComplexDef_3 Λ (S i (x j))‖ ^ 2 ≤ Fintype.card ι * B ^ 2 := by
      calc ∑ i, ∑ j, ‖weierstrassZmodComplexDef_3 Λ (S i (x j))‖ ^ 2 ≤ ∑ _i : ι, B ^ 2 :=
            Finset.sum_le_sum fun i _ => aux_sym_10077 i
        _ = Fintype.card ι * B ^ 2 := by simp
    rw [← h1]
    exact aux_sym_6778.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have h_step_40890 : (p : ℝ) ^ 4 ≤ 10 ^ 4 * s.card * A.ncard :=
    aux_le_lem_4345 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hB
      (by positivity) hrank h_step_34892
  refine ⟨s.card, fun k => S (s.equivFin.symm k), by exact_mod_cast h_step_40890, fun k m => h0 _ m,
    fun k m a ha => aux_sym_1264 _ m a ha, fun k m g hg hu => hmul _ m g hg hu, ?_⟩
  exact hli.comp _ s.equivFin.symm.injective

end AuxNs3019.AuxNs6114.AuxNs3489
