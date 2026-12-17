import Proofs.Derivation.DerivationMatrixDet29
import Proofs.Valuation.ValuationRingHomAlgHomEq

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs3879

open Module Finset
open scoped NNReal Classical

theorem aux_lem_30500 : auxDef_9946 := by
  intro hA hM hSt h_step_19339 hR hP h_step_32599 hQ hT h_step_52087 hD h_step_46096 L Ω F _ _ _ _ _ _ t hb hg C h_step_34892 b r q c hq
  have aux_sym_3102 := hA.mean L Ω t hb
  obtain ⟨S, M, hm, h_step_20114, hk⟩ := hSt L Ω F t hb hg C b
  obtain ⟨N₀, h0⟩ := hQ L Ω F t hb hg C b S M hm h_step_20114 hk
  have hc : ∀ β : S.aux_sym_10325, ∃ x : Ω, β ∈ S.aux_decl_114 → M.par β * M.par (S.aux_sym_2786 β) = algebraMap Ω F x := fun β => by
    by_cases h : β ∈ S.aux_decl_114
    · obtain ⟨x, -, -, hx⟩ := (hm.par β).2.2 h
      exact ⟨x, fun _ => hx⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose x hx using hc
  obtain ⟨N', hle, hmem, -⟩ := aux_sym_3102.level N₀ (univ.image c ∪ S.aux_decl_114.image x)
  have hq' : auxDef_3171 C b M N' := fun γ h1 h2 => h0 γ h1 fun a ha => h2 a (hle ha)
  obtain ⟨e, u, ζ, γ, ht⟩ := (hT L Ω t hb C.N N' b).1
  obtain ⟨G, h_step_23599, hlen⟩ := h_step_52087 L Ω F t hb hg C b S M hm h_step_20114 hk γ ht.aux_sym_8187
  obtain ⟨⟨lam, D, hch⟩, h_step_52168⟩ := hD L Ω F t hb hg C b S M hm h_step_20114 hk N' e u ζ γ G hq' ht h_step_23599 hlen fun β hβ =>
    ⟨x β, hmem _ (mem_union_right _ (mem_image_of_mem _ hβ)), hx β hβ⟩
  obtain ⟨e1, e2⟩ := h_step_46096 L Ω F t hb hg C b S M hm h_step_20114 hk N' e u ζ γ G r q c ht (by simpa using h_step_23599 1)
    (hR L S G e ζ lam D).1 hq fun j => hmem _ (mem_union_left _ (mem_image_of_mem _ (mem_univ j)))
  have hu := (aux_sym_3102.aux_sym_4795 C.N b).1
  have hδ := (h_step_19339 L Ω F t hb hg C).2.1 b S M hm h_step_20114
  have hl : ∀ β ∈ S.aux_decl_114, 0 ≤ M.aux_sym_272 β := fun β hβ =>
    ((hM.coord L Ω F t hb C.X b S M hm.pre β).2.2.2 hβ).1.le
  have aux_sym_6035 : 0 ≤ delta L C.X b.1 := hδ ▸ div_nonneg (sum_nonneg hl) zero_le_two
  have h_step_27897 := (hP L S G e ζ lam D).1
  refine ⟨fun p hp => ⟨S, M, hm, h_step_20114, .inl ⟨0, fun _ => ⟨le_rfl, zero_le_one⟩, fun i => ?_, by simpa using hp⟩⟩, aux_sym_6035,
    ?_, fun h_step_21078 => ?_⟩
  · simpa using (h_step_20114.1 i).1
  · rw [← e1, ← e2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h_step_27897 hu.le
  have aux_sym_8921 : ∑ i, S.d i = 2 * aux_sym_2928 Ω F - 2 := hM.degree L Ω F t hb C.X b S M hm.pre
  obtain ⟨h_step_47666, h2⟩ := h_step_32599 L S G e ζ lam D (by rw [aux_sym_8921]; omega) (by
    by_contra h
    push Not at h
    exact h_step_21078 (h_step_52168 h.1 h.2))
  rw [← e1]
  refine ⟨fun p hp => ⟨S, M, hm, h_step_20114, ?_⟩, ?_⟩
  · rcases h_step_47666 with ⟨τ, h1, h3, h4⟩ | ⟨β, hβ, h1, h3, h4⟩
    · refine .inl ⟨τ, h1, h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_right h4 hu.le
      rw [sum_mul] at h5
      rw [sum_congr rfl fun β hβ => show (2 * τ β - τ β ^ 2) * M.aux_decl_49 β / 2 =
        (2 * τ β - τ β ^ 2) * aux_sym_3447 S e lam β / 2 * b.aux_sym_303 C.N by rw [hch β hβ]; ring]
      linarith
    · refine .inr ⟨β, hβ, h1, h3, ?_⟩
      have h5 := mul_le_mul_of_nonneg_right h4 hu.le
      rw [hch β hβ]
      linarith
  · have h_step_37854 : 0 ≤ G.A e ζ := by
      unfold AuxNs120.A submoduleSumDef
      positivity
    rcases h2 with h | ⟨β, hβ, h⟩
    · have := mul_le_mul_of_nonneg_right h hu.le
      linarith
    · have hn := (mem_filter.1 hβ).1
      have hf := (mem_filter.1 (((hM.skel L S).2.2.2.2.1 h_step_20114 β hn).2 hβ).2).1
      have h1 := single_le_sum hl hn
      have h3 := single_le_sum hl hf
      have h4 := mul_le_mul_of_nonneg_right h hu.le
      have h5 := mul_nonneg h_step_37854 hu.le
      rw [← hch β hβ, AuxStruct121.aux_decl_49] at h4
      rw [hδ, AuxStruct121.aux_sym_134]
      linarith

end aux_sym_5167.AuxNs6291.AuxNs3879
