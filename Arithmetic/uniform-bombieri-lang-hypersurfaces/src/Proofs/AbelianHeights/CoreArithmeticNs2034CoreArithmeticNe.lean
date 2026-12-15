module
public import Proofs.AbelianHeights.CoreArithmeticNs2034LinIndepMatrix

@[expose] public section

namespace Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2034

open AbcStatement Real Module Matrix Complex
open scoped Classical

namespace AbelianHeightsNs402

theorem core_arithmetic_ne_zero_lem_472 (Λ : PeriodPair) : Λ.ω₁ ≠ 0 := by
  simpa using Λ.indep.ne_zero 0

theorem norm_sum_le_of_prime_disjoint_lem (h_step_hyp_61142 : AbelianHeightsNs564) {p : ℕ} [Fact p.Prime] {Λ : PeriodPair}
    {ι : Type} [Fintype ι] (T : ι → Finset (Fin 2 → ZMod p)) (h_step_hyp_26672 : ArtinGaloisNs2306 Λ)
    (h0 : ∀ j, 0 ∉ T j) (hdisj : ∀ j k, j ≠ k → Disjoint (T j) (T k)) :
    ∑ j, ‖sumZmodDef_8 Λ (T j)‖ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := by
  have hU : (0 : Fin 2 → ZMod p) ∉ Finset.univ.biUnion T := by
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists]
    exact h0
  have h_step_hyp_18170 : (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint T :=
    fun j _ k _ hjk => hdisj j k hjk
  calc ∑ j, ‖sumZmodDef_8 Λ (T j)‖
      ≤ ∑ j, ∑ a ∈ T j, ‖6 * Λ.weierstrassP (polynomialRingsDef_88 Λ a) ^ 2 - Λ.g₂ / 2‖ :=
        Finset.sum_le_sum fun j _ => norm_sum_le _ _
    _ = ∑ a ∈ Finset.univ.biUnion T, ‖6 * Λ.weierstrassP (polynomialRingsDef_88 Λ a) ^ 2 - Λ.g₂ / 2‖ :=
        (Finset.sum_biUnion h_step_hyp_18170).symm
    _ ≤ 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4 := h_step_hyp_61142 p Λ _ h_step_hyp_26672 hU

theorem sum_le_lem_576 {ι : Type} [Fintype ι] (f : ι → ℝ) (B : ℝ) (hf : ∀ j, 0 ≤ f j)
    (hB : ∑ j, f j ≤ B) : ∑ j, f j ^ 2 ≤ B ^ 2 := by
  have hB0 : 0 ≤ B := (Finset.sum_nonneg fun j _ => hf j).trans hB
  calc ∑ j, f j ^ 2 ≤ ∑ j, B * f j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have : f j ≤ B := (Finset.single_le_sum (fun k _ => hf k) (Finset.mem_univ j)).trans hB
        nlinarith [hf j]
    _ = B * ∑ j, f j := by rw [Finset.mul_sum]
    _ ≤ B * B := mul_le_mul_of_nonneg_left hB hB0
    _ = B ^ 2 := by ring

theorem abelian_heights_le_lem_506 {c s n d B P : ℝ} (hc : 0 ≤ c) (hn : 0 ≤ n)
    (hB : 0 < B) (hP : 0 < P) (hrank : c ^ 2 * d ≤ s * (c * B ^ 2)) (h_eq_hyp_6070 : P * B ^ 2 ≤ 10 ^ 4 * c * n * d) :
    P ≤ 10 ^ 4 * s * n := by
  have val_fld_2436 : 0 < B ^ 2 := by positivity
  rcases hc.eq_or_lt with h | h
  · subst h
    have : P * B ^ 2 ≤ 0 := by simpa using h_eq_hyp_6070
    nlinarith [mul_pos hP val_fld_2436]
  · have hcd : c * d ≤ s * B ^ 2 := by
      have : c * (c * d) ≤ c * (s * B ^ 2) := by nlinarith
      exact le_of_mul_le_mul_left this h
    have : P * B ^ 2 ≤ (10 ^ 4 * s * n) * B ^ 2 := by
      calc P * B ^ 2 ≤ 10 ^ 4 * c * n * d := h_eq_hyp_6070
        _ = 10 ^ 4 * n * (c * d) := by ring
        _ ≤ 10 ^ 4 * n * (s * B ^ 2) := by gcongr
        _ = (10 ^ 4 * s * n) * B ^ 2 := by ring
    exact le_of_mul_le_mul_right this val_fld_2436

end AbelianHeightsNs402

open AbelianHeightsNs402 in
theorem abelian_heights_eq_lem_2748 : IsZmodEqPred24 := by
  intro h_step_hyp_26658 h_step_hyp_61142 p _ Λ A ι _ S x δ h_step_hyp_26672 h0 matrix_linear_le_lem_250 hmul hdisj hdiag h_eq_hyp_6070
  set B : ℝ := 180 * p ^ 4 / ‖Λ.ω₁‖ ^ 4
  obtain ⟨s, hli, matrix_linear_mem_lem_1702⟩ :=
    h_step_hyp_26658 ι (Matrix (Fin 2) (Fin 2) (ZMod p)) (fun i m => sumZmodDef_8 Λ (S i m)) x
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hB : 0 < B := by
    have : 0 < ‖Λ.ω₁‖ := norm_pos_iff.mpr (core_arithmetic_ne_zero_lem_472 Λ)
    positivity
  have artin_galois_le_lem_3434 : ∀ i, ∑ j, ‖sumZmodDef_8 Λ (S i (x j))‖ ^ 2 ≤ B ^ 2 := fun i =>
    sum_le_lem_576 _ _ (fun _ => norm_nonneg _)
      (norm_sum_le_of_prime_disjoint_lem h_step_hyp_61142 (fun j => S i (x j)) h_step_hyp_26672 (fun j => h0 i _) (hdisj i))
  have htrace : ∑ i, sumZmodDef_8 Λ (S i (x i)) = (Fintype.card ι : ℂ) * δ := by
    simp [hdiag]
  have hrank : ((Fintype.card ι : ℝ)) ^ 2 * ‖δ‖ ^ 2 ≤ s.card * (Fintype.card ι * B ^ 2) := by
    have h1 : ‖∑ i, sumZmodDef_8 Λ (S i (x i))‖ ^ 2 = (Fintype.card ι : ℝ) ^ 2 * ‖δ‖ ^ 2 := by
      rw [htrace, norm_mul, Complex.norm_natCast, mul_pow]
    have h2 : ∑ i, ∑ j, ‖sumZmodDef_8 Λ (S i (x j))‖ ^ 2 ≤ Fintype.card ι * B ^ 2 := by
      calc ∑ i, ∑ j, ‖sumZmodDef_8 Λ (S i (x j))‖ ^ 2 ≤ ∑ _i : ι, B ^ 2 :=
            Finset.sum_le_sum fun i _ => artin_galois_le_lem_3434 i
        _ = Fintype.card ι * B ^ 2 := by simp
    rw [← h1]
    exact matrix_linear_mem_lem_1702.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  have h_card_hyp_132 : (p : ℝ) ^ 4 ≤ 10 ^ 4 * s.card * A.ncard :=
    abelian_heights_le_lem_506 (Nat.cast_nonneg _) (Nat.cast_nonneg _) hB
      (by positivity) hrank h_eq_hyp_6070
  refine ⟨s.card, fun k => S (s.equivFin.symm k), by exact_mod_cast h_card_hyp_132, fun k m => h0 _ m,
    fun k m a ha => matrix_linear_le_lem_250 _ m a ha, fun k m g hg hu => hmul _ m g hg hu, ?_⟩
  exact hli.comp _ s.equivFin.symm.injective

end Corollaries.CoreArithmeticNs3564.CoreArithmeticNs2034
