import Proofs.Valuation.ValuationAlgHomSubringEq2
import Proofs.IntermediateField.IntermediateFieldValuationPoly14
import Proofs.Submodule.SubmoduleLocalRingAlgHomEqZero2
import Proofs.IntermediateField.IntermediateFieldPolyAlgHom5

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_32207 : auxDef_6754 := by
  intro hC hK h_step_24630 hS hO hB hL L Ω F _ _ _ _ _ _ b S V hb hV f β hn hβ
  have k := hK L Ω F b S V hb hV
  have ch := h_step_24630 L Ω F b S V hb hV f hn.full
  have aux_sym_8265 := (hO L Ω F b S V hb hV f hn).2.2
  have go : V.AuxNs6868 Ω f β (S.aux_sym_2786 β) := (aux_sym_8265 β _ hβ).2 (Or.inr rfl)
  have slope : ∀ a, a ≠ 0 → ∑ᶠ (x) (_ : V.aux_sym_995 b f β x), x.aux_sym_61 a =
      V.aux_sym_120 Ω β a + if β ∈ S.aux_decl_114 then V.aux_sym_120 Ω (S.aux_sym_2786 β) a else 0 := fun a ha => by
    rw [hS L Ω F b S V hb hV f β a hn.full hβ ha, sum_eq_of_finset_lem_29 _ _ {β, S.aux_sym_2786 β} fun γ h _ => by
      simpa using (aux_sym_8265 β γ hβ).1 h, Finset.filter_true_of_mem fun γ h => (aux_sym_8265 β γ hβ).2 (by simpa using h)]
    split_ifs with h
    · exact Finset.sum_pair (S.aux_iff_lem_1779.1 h).symm
    · simp [S.aux_iff_lem_272.1 h]
  have unit : ∀ s ∈ V.A Ω f, ∀ γ, V.aux_sym_8954 f γ → V.ev γ s = 1 →
      s ≠ 0 ∧ V.v γ.1 s = 1 ∧ V.v γ.1 s⁻¹ ≤ 1 ∧ V.aux_sym_8954 s⁻¹ γ := fun s hs γ hγ h =>
    aux_lem_26386 hC hV ⟨hs.2 _, ch.reg s hs γ hγ⟩ fun hh => one_ne_zero (h.symm.trans ((aux_iff_lem_1017 hC).1 hh).2.2)
  refine ⟨by_contra fun h => ?_, fun a ha => ?_, fun y hy => ?_, slope⟩
  · have pos : ∀ γ, V.aux_sym_8954 f γ → 1 ≤ V.aux_sym_120 Ω γ (f - aux_sym_2745 Ω (V.ev γ f)) := fun γ hγ => by
      have h1 : V.v γ.1 (f - aux_sym_2745 Ω (V.ev γ f)) = 1 := (ch.aux_sym_3533 _ _).2.trans (max_eq_left (hb.aux_le_lem_15 _))
      rw [k.aux_sym_7887 γ _ 1 (by rwa [one_smul]), one_smul]
      exact (γ.2.aux_iff_lem_967 ((hV.aux_iff_lem_2068 h1.le).1 h1)).1 (aux_lem_30433 hC hb hV ⟨ch.self.2 _, hγ⟩).2
    have h1 := slope _ (sub_ne_zero.2 (ch.aux_sym_1074 (algebraMap L Ω (V.ev β f))))
    rw [sum_eq_of_finset_lem_29 _ _ ∅ fun x hx _ => absurd ⟨x, hx⟩ h, Finset.filter_empty, Finset.sum_empty] at h1
    have h2 := pos β hβ
    have h3 := pos _ go.2.1
    rw [← go.2.2 f ch.self] at h3
    simp only [aux_sym_2745] at h2 h3
    split_ifs at h1 <;> omega
  · obtain ⟨s, hs, s1, hsa⟩ := hL L Ω F b S V hb hV f β hn hβ a ha
    have u := unit s hs β hβ s1
    have aux_sym_5026 : V.aux_sym_8954 a β := by
      simpa [u.1] using (aux_lem_30819 hC hV ⟨u.2.2.1, u.2.2.2⟩ ⟨hsa.2 _, ch.reg _ hsa β hβ⟩).2
    refine ⟨aux_sym_5026, fun x hx => ?_⟩
    have e1 : V.ev β (s * a) = V.ev β a := by
      unfold AuxStruct285.ev at s1 ⊢
      rw [hV.aux_sym_6601 _ _ _ (hs.2 _) ha.2.1,
        β.2.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (ch.reg s hs β hβ) aux_sym_5026, s1, one_mul]
    have h1 := hx.2.2 s hs
    have h2 := hx.2.2 _ hsa
    rw [e1, x.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 (hs.1 x hx.2.1) (ha.1 x hx)] at h2
    have h3 := hb.aux_le_lem_1249 h2
    rw [s1] at h1
    rw [map_mul, (hb.iff_of_alg_hom_lem_24 h1).2 one_ne_zero, one_mul] at h3
    have h4 : b ((x.val s - algebraMap L Ω 1) * x.val a) < 1 := by
      rw [map_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left zero_le h1 h3
    convert b.map_sub_lt h2 h4 using 2
    rw [map_one]; ring
  · obtain ⟨s, hs, a, ha, s1, -, r1, r2⟩ := hB L Ω F b S V hb hV f β y hn hβ hy
    have u := unit s hs β hβ s1
    have u' := unit s hs _ go.2.1 (go.2.2 s hs ▸ s1)
    refine ⟨a / s, ⟨fun x hx => ?_, by simpa [u.2.1] using ha.2 _, by simpa [u'.2.1] using ha.2 _⟩, ?_, fun h => ?_⟩
    · have h1 := (x.aux_iff_lem_31 hC u.1 (hs.1 x hx.2.1)).1 fun h => by simpa [h, s1] using hx.2.2 s hs
      simpa [div_eq_mul_inv] using x.aux_sym_1014 hC.aux_sym_7194 (ha.1 x hx.2.1) (x.aux_lem_32867 hC u.1 h1)
    · rw [hV.aux_eq_lem_15086 (ha.2 _) u.2.1, r1, mul_div_cancel_right₀ _ ((hV.aux_iff_lem_2068 (hs.2 _)).1 u.2.1)]
    · rw [hV.aux_eq_lem_15086 (ha.2 _) u'.2.1, r2 h, Algebra.smul_def,
        mul_div_cancel_right₀ _ ((hV.aux_iff_lem_2068 (hs.2 _)).1 u'.2.1)]

end aux_sym_5167.AuxNs6291.AuxNs6813
