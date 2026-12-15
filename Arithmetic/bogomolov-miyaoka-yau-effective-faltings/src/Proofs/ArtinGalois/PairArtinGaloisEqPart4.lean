import Proofs.ArtinGalois.ArtinGaloisNs1992InjExists58

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Pair

open IntermediateField Module ArtinGaloisNs1992
open scoped NNReal

theorem artin_galois_eq_lem_9016 : IsArtinGaloisEqPred1858 := by
  intro _ hA L Ω _ _ _ t hB N
  have hM := hA.mean L Ω t hB
  have hI := hM.val_fld_2324
  refine ⟨fun σ hσ => artin_galois_prop_lem_2912 hB hM N σ hσ, fun h1 => ?_, fun h1 => ?_⟩
  · have hN : N.1 = ⊥ := IntermediateField.finrank_eq_one_iff.1 h1
    have h0 : (fun b : ArtinGaloisDefsNs6 L t => 1 - b.tensor_liouville_prop_lem_2 N) = 0 :=
      funext fun b => by rw [artin_galois_eq_lem_528 hB hM N hN b]; simp
    rw [CoreArithmeticNs172.matrix_linear_eq_of_ideal_lem, h0, hI.mvpoly_poly_eq_lem_20]
    norm_num
  classical
  have := artin_galois_eq_lem_7590 (L := L) (t := t)
  have := mvpoly_poly_abs_eq_lem hB
  have := hB.alg
  have := hB.closed
  have := hB.char
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap L Ω).injective
  have := N.2
  have hnc : Nat.card (N.1 →ₐ[L⟮t⟯] Ω) = finrank L⟮t⟯ N.1 := by
    rw [← Field.finSepDegree_eq_of_isAlgClosed _ _ Ω, Field.finSepDegree_eq_finrank_of_isSeparable]
  have : Finite (N.1 →ₐ[L⟮t⟯] Ω) :=
    Nat.finite_of_card_ne_zero (by rw [hnc]; exact Module.finrank_pos.ne')
  let _ : Fintype (N.1 →ₐ[L⟮t⟯] Ω) := Fintype.ofFinite _
  have hcard : Fintype.card (N.1 →ₐ[L⟮t⟯] Ω) = finrank L⟮t⟯ N.1 := by
    rw [Fintype.card_eq_nat_card, hnc]
  let lift : (N.1 →ₐ[L⟮t⟯] Ω) → (Ω ≃ₐ[L⟮t⟯] Ω) := fun τ =>
    AlgEquiv.ofBijective (τ.liftNormal Ω) (Algebra.IsAlgebraic.algHom_bijective _)
  have hlift : ∀ τ (c : N.1), lift τ c = τ c := fun τ c => by
    have h := τ.liftNormal_commutes Ω c
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at h
    exact h
  let incl : N.1 →ₐ[L⟮t⟯] Ω := N.1.val
  let T := (Finset.univ : Finset (N.1 →ₐ[L⟮t⟯] Ω)).erase incl
  have h_step_hyp_9872 : ∀ τ ∈ T, ∃ c ∈ N.1, lift τ c ≠ c := by
    intro τ hτ
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact (Finset.mem_erase.1 hτ).1 (AlgHom.ext fun c => (hlift τ c).symm.trans (h c c.2))
  have h_step_hyp_37360 : ∀ τ ∈ T, ConvexMeasureNs18 (IsMatrixLinearMemPred78 N (lift τ)) := fun τ hτ => artin_galois_prop_lem_2912 hB hM N _ (h_step_hyp_9872 τ hτ)
  let S : ArtinGaloisDefsNs6 L t → Finset (N.1 →ₐ[L⟮t⟯] Ω) := fun b =>
    Finset.univ.filter fun τ => ∀ c : N.1, b.1 (τ c) = b.1 c
  have prop_fld_2334 : ∀ τ b, IsMatrixLinearMemPred78 N (lift τ) b = if τ ∈ S b then b.tensor_liouville_prop_lem_2 N else 0 := by
    intro τ b
    have key : (∀ c ∈ N.1, b.1 (lift τ c) = b.1 c) ↔ τ ∈ S b := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h c => by rw [← hlift]; exact h c c.2, fun h c hc => by
        have := h ⟨c, hc⟩
        rwa [← hlift] at this⟩
    by_cases h : τ ∈ S b
    · rw [artin_galois_eq_lem_4252 N _ (key.2 h)]
      simp [h]
    · rw [artin_galois_eq_zero_lem_902 N _ (mt key.1 h)]
      simp [h]
  have h_sum_hyp_50 : ∀ b, ∑ τ ∈ T, IsMatrixLinearMemPred78 N (lift τ) b = ((S b).card - 1 : ℝ) * b.tensor_liouville_prop_lem_2 N := by
    intro b
    have core_arithmetic_prop_lem_2620 : incl ∈ S b := by simp [S, incl]
    simp only [prop_fld_2334]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : T.filter (· ∈ S b) = (S b).erase incl := by
      ext τ
      simp [T, and_comm]
    rw [this, Finset.card_erase_of_mem core_arithmetic_prop_lem_2620, Nat.cast_sub (Finset.card_pos.2 ⟨incl, core_arithmetic_prop_lem_2620⟩)]
    simp
  have h_step_hyp_18460 : ∀ b, 1 - b.tensor_liouville_prop_lem_2 N ≤ ∑ τ ∈ T, IsMatrixLinearMemPred78 N (lift τ) b := by
    intro b
    obtain ⟨m, f, hf, hk, h1⟩ := inj_exists_lem_58 hB hM N b
    have h_le_hyp_5492 : m ≤ (S b).card := by
      have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := S b)
        (fun j _ => by simp [S, hk j]) (fun i _ j _ h => hf h)
      simpa using this
    have hu := (hM.deriv_norm_eventually_lem N b).1
    rw [h_sum_hyp_50 b]
    have : (m : ℝ) * b.tensor_liouville_prop_lem_2 N ≤ (S b).card * b.tensor_liouville_prop_lem_2 N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_le_hyp_5492) hu.le
    linarith
  obtain ⟨hψ, h_eq_hyp_8354⟩ := hI.core_arithmetic_prop_lem_8 hM.both T (fun τ => IsMatrixLinearMemPred78 N (lift τ)) h_step_hyp_37360
  have hφ : ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L t => 1 - b.tensor_liouville_prop_lem_2 N := by
    refine ⟨⟨N, fun b b' h => by show 1 - b.tensor_liouville_prop_lem_2 N = 1 - b'.tensor_liouville_prop_lem_2 N; rw [artin_galois_eq_lem_6012 N h]⟩, ?_⟩
    obtain ⟨a, ha, hp⟩ := matrix_linear_eq_lem_8412 hM T (fun τ b => IsMatrixLinearMemPred78 N (lift τ) b = 0)
      fun τ hτ => artin_galois_eq_zero_lem_24 hM N _ (h_step_hyp_9872 τ hτ)
    refine ⟨a, ha, fun b hb => ?_⟩
    have h0 : ∑ τ ∈ T, IsMatrixLinearMemPred78 N (lift τ) b = 0 := Finset.sum_eq_zero (hp b hb)
    have := h_step_hyp_18460 b
    have := artin_galois_le_lem_2832 N b
    linarith
  have hle : N.matrix_linear_eq_of_ideal_lem + 2 ≤ ∑ τ ∈ T, integrable_integral_eq_of_tendsto_lem (IsMatrixLinearMemPred78 N (lift τ)) := by
    rw [← h_eq_hyp_8354, CoreArithmeticNs172.matrix_linear_eq_of_ideal_lem, sub_add_cancel]
    exact hI.mono hM.both hφ hψ fun b => by rw [Finset.sum_apply]; exact h_step_hyp_18460 b
  have hT : T.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    have := Module.finrank_pos (R := L⟮t⟯) (M := N.1)
    omega
  obtain ⟨τ₀, h_step_hyp_15398, hmax⟩ := T.exists_max_image (fun τ => integrable_integral_eq_of_tendsto_lem (IsMatrixLinearMemPred78 N (lift τ))) hT
  have h0 : 0 ≤ integrable_integral_eq_of_tendsto_lem (IsMatrixLinearMemPred78 N (lift τ₀)) :=
    hI.nonneg _ (h_step_hyp_37360 τ₀ h_step_hyp_15398) fun b => artin_galois_le_lem_416 hM N _ b
  have h_mem_hyp_1064 : (T.card : ℝ) ≤ finrank L⟮t⟯ N.1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    exact_mod_cast Nat.sub_le _ _
  refine ⟨lift τ₀, h_step_hyp_9872 τ₀ h_step_hyp_15398, ?_⟩
  calc N.matrix_linear_eq_of_ideal_lem + 2 ≤ ∑ τ ∈ T, integrable_integral_eq_of_tendsto_lem (IsMatrixLinearMemPred78 N (lift τ)) := hle
    _ ≤ T.card • integrable_integral_eq_of_tendsto_lem (IsMatrixLinearMemPred78 N (lift τ₀)) := Finset.sum_le_card_nsmul _ _ _ hmax
    _ = T.card * integrable_integral_eq_of_tendsto_lem (IsMatrixLinearMemPred78 N (lift τ₀)) := nsmul_eq_mul _ _
    _ ≤ finrank L⟮t⟯ N.1 * integrable_integral_eq_of_tendsto_lem (IsMatrixLinearMemPred78 N (lift τ₀)) := mul_le_mul_of_nonneg_right h_mem_hyp_1064 h0

end Arithmetic2.CoreArithmeticNs3662.Pair
