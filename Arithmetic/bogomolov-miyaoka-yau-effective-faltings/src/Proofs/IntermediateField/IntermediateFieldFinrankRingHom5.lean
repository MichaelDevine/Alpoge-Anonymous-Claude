import Proofs.IntermediateField.IntermediateFieldValuationAlgHomLe2

noncomputable section

namespace aux_sym_5167.AuxNs6291.Pair

open IntermediateField Module AuxNs4314
open scoped NNReal

theorem aux_lem_28412 : auxDef_11819 := by
  intro _ hA L Ω _ _ _ t hB N
  have hM := hA.mean L Ω t hB
  have hI := hM.fld_1035
  refine ⟨fun σ hσ => of_alg_hom_lem_210 hB hM N σ hσ, fun h1 => ?_, fun h1 => ?_⟩
  · have hN : N.1 = ⊥ := IntermediateField.finrank_eq_one_iff.1 h1
    have h0 : (fun b : aux_sym_3292 L t => 1 - b.aux_sym_303 N) = 0 :=
      funext fun b => by rw [aux_eq_lem_911 hB hM N hN b]; simp
    rw [AuxNs345.aux_decl_336, h0, hI.aux_sym_256]
    norm_num
  classical
  have := aux_sym_8042 (L := L) (t := t)
  have := aux_lem_415 hB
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
  have h_step_8686 : ∀ τ ∈ T, ∃ c ∈ N.1, lift τ c ≠ c := by
    intro τ hτ
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    exact (Finset.mem_erase.1 hτ).1 (AlgHom.ext fun c => (hlift τ c).symm.trans (h c c.2))
  have h_step_32982 : ∀ τ ∈ T, AuxNs46 (auxDef_11864 N (lift τ)) := fun τ hτ => of_alg_hom_lem_210 hB hM N _ (h_step_8686 τ hτ)
  let S : aux_sym_3292 L t → Finset (N.1 →ₐ[L⟮t⟯] Ω) := fun b =>
    Finset.univ.filter fun τ => ∀ c : N.1, b.1 (τ c) = b.1 c
  have aux_sym_10702 : ∀ τ b, auxDef_11864 N (lift τ) b = if τ ∈ S b then b.aux_sym_303 N else 0 := by
    intro τ b
    have key : (∀ c ∈ N.1, b.1 (lift τ c) = b.1 c) ↔ τ ∈ S b := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h c => by rw [← hlift]; exact h c c.2, fun h c hc => by
        have := h ⟨c, hc⟩
        rwa [← hlift] at this⟩
    by_cases h : τ ∈ S b
    · rw [eq_of_alg_hom_lem_128 N _ (key.2 h)]
      simp [h]
    · rw [eq_zero_of_alg_hom_lem_44 N _ (mt key.1 h)]
      simp [h]
  have h_step_7784 : ∀ b, ∑ τ ∈ T, auxDef_11864 N (lift τ) b = ((S b).card - 1 : ℝ) * b.aux_sym_303 N := by
    intro b
    have aux_sym_7472 : incl ∈ S b := by simp [S, incl]
    simp only [aux_sym_10702]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    have : T.filter (· ∈ S b) = (S b).erase incl := by
      ext τ
      simp [T, and_comm]
    rw [this, Finset.card_erase_of_mem aux_sym_7472, Nat.cast_sub (Finset.card_pos.2 ⟨incl, aux_sym_7472⟩)]
    simp
  have h_step_16316 : ∀ b, 1 - b.aux_sym_303 N ≤ ∑ τ ∈ T, auxDef_11864 N (lift τ) b := by
    intro b
    obtain ⟨m, f, hf, hk, h1⟩ := aux_lem_32931 hB hM N b
    have h_step_19773 : m ≤ (S b).card := by
      have := Finset.card_le_card_of_injOn f (s := Finset.univ) (t := S b)
        (fun j _ => by simp [S, hk j]) (fun i _ j _ h => hf h)
      simpa using this
    have hu := (hM.aux_sym_4795 N b).1
    rw [h_step_7784 b]
    have : (m : ℝ) * b.aux_sym_303 N ≤ (S b).card * b.aux_sym_303 N :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h_step_19773) hu.le
    linarith
  obtain ⟨hψ, h_step_47938⟩ := hI.aux_sym_39 hM.both T (fun τ => auxDef_11864 N (lift τ)) h_step_32982
  have hφ : AuxNs46 fun b : aux_sym_3292 L t => 1 - b.aux_sym_303 N := by
    refine ⟨⟨N, fun b b' h => by show 1 - b.aux_sym_303 N = 1 - b'.aux_sym_303 N; rw [aux_eq_lem_9600 N h]⟩, ?_⟩
    obtain ⟨a, ha, hp⟩ := aux_lem_19815 hM T (fun τ b => auxDef_11864 N (lift τ) b = 0)
      fun τ hτ => eq_zero_of_alg_hom_lem_2 hM N _ (h_step_8686 τ hτ)
    refine ⟨a, ha, fun b hb => ?_⟩
    have h0 : ∑ τ ∈ T, auxDef_11864 N (lift τ) b = 0 := Finset.sum_eq_zero (hp b hb)
    have := h_step_16316 b
    have := aux_le_lem_7977 N b
    linarith
  have hle : N.aux_decl_336 + 2 ≤ ∑ τ ∈ T, aux_sym_181 (auxDef_11864 N (lift τ)) := by
    rw [← h_step_47938, AuxNs345.aux_decl_336, sub_add_cancel]
    exact hI.mono hM.both hφ hψ fun b => by rw [Finset.sum_apply]; exact h_step_16316 b
  have hT : T.Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    have := Module.finrank_pos (R := L⟮t⟯) (M := N.1)
    omega
  obtain ⟨τ₀, h_step_13602, hmax⟩ := T.exists_max_image (fun τ => aux_sym_181 (auxDef_11864 N (lift τ))) hT
  have h0 : 0 ≤ aux_sym_181 (auxDef_11864 N (lift τ₀)) :=
    hI.nonneg _ (h_step_32982 τ₀ h_step_13602) fun b => le_of_alg_hom_lem_16 hM N _ b
  have h_step_13241 : (T.card : ℝ) ≤ finrank L⟮t⟯ N.1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
    exact_mod_cast Nat.sub_le _ _
  refine ⟨lift τ₀, h_step_8686 τ₀ h_step_13602, ?_⟩
  calc N.aux_decl_336 + 2 ≤ ∑ τ ∈ T, aux_sym_181 (auxDef_11864 N (lift τ)) := hle
    _ ≤ T.card • aux_sym_181 (auxDef_11864 N (lift τ₀)) := Finset.sum_le_card_nsmul _ _ _ hmax
    _ = T.card * aux_sym_181 (auxDef_11864 N (lift τ₀)) := nsmul_eq_mul _ _
    _ ≤ finrank L⟮t⟯ N.1 * aux_sym_181 (auxDef_11864 N (lift τ₀)) := mul_le_mul_of_nonneg_right h_step_13241 h0

end aux_sym_5167.AuxNs6291.Pair
