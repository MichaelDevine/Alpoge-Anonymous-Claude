import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

theorem aux_sym_2330 : auxDef_11544 := by
  intro k h_step_16159 L Ω F _ _ _ _ _ _ t hB C N ν W h_step_27805 h_step_50180 hG
  have hM := k.aux_sym_5298 hB
  obtain ⟨b₀⟩ := k.aux_lem_18890 hB
  obtain ⟨r, e, h_step_26873, h_step_2341⟩ := h_step_27805 b₀
  have hli : LinearIndependent Ω e := h_step_2341.lin_indep_lem
  have h_step_39866 : ∀ i, e i ∈ W := fun i => h_step_26873 ▸ Submodule.subset_span ⟨i, rfl⟩
  choose AuxStruct65 h_step_16341 using fun i => C.cont (e i)
  have := C.N.2
  have := N.2
  have : ∀ i, FiniteDimensional L⟮t⟯ (AuxStruct65 i).1 := fun i => (AuxStruct65 i).2
  let N' : AuxNs345 L t := ⟨C.N.1 ⊔ N.1 ⊔ ⨆ i, (AuxStruct65 i).1, inferInstance⟩
  refine ⟨h_step_27805, N', r, e, h_step_26873, ?_, ?_⟩
  · intro γ b b' h_step_27897 a
    have hfix : ∀ c ∈ N'.1, γ c = c := fun c hc => γ.commutes ⟨c, hc⟩
    let γ' : Ω ≃ₐ[C.N.1] Ω := AlgEquiv.ofRingEquiv (f := (γ : Ω ≃+* Ω))
      (fun c => hfix _ ((le_sup_left.trans le_sup_left : C.N.1 ≤ N'.1) c.2))
    have hγ' : ∀ c, γ' c = γ c := fun _ => rfl
    have h_step_2523 : ∀ c ∈ N.1, γ' c = c := fun c hc =>
      (hγ' c).trans (hfix c ((le_sup_right.trans le_sup_left : N.1 ≤ N'.1) hc))
    have h_step_29654 : b.AuxNs3684 γ' b' := fun c => by rw [hγ']; exact h_step_27897 c
    have h_step_10896 : ∀ i, C.ρ γ' (e i) = e i := fun i => h_step_16341 i γ' fun c hc => (hγ' c).trans
      (hfix c (((le_iSup (fun j => (AuxStruct65 j).1) i).trans le_sup_right : (AuxStruct65 i).1 ≤ N'.1) hc))
    have hρ : C.ρ γ' (∑ i, a i • e i) = ∑ i, γ (a i) • e i := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, map_mul, C.aux_sym_1933, h_step_10896, hγ', Algebra.smul_def]
    have hmem : ∀ a' : Fin r → Ω, ∑ i, a' i • e i ∈ W := fun a' =>
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_step_39866 i)
    have h := h_step_50180 γ' b b' h_step_2523 h_step_29654 _ (hmem a) (hρ ▸ hmem _)
    rw [h, hρ]
  · have hx : ∀ c, C.X.x ≠ algebraMap Ω F c := by
      intro c h
      have h1 := C.X.hD
      rw [h, Derivation.map_algebraMap] at h1
      exact zero_ne_one h1
    obtain ⟨a, ha, hab⟩ := hM.both _ _ hG (h_step_16159 L Ω F t hB C.X.x r e hx hli)
    refine ⟨a, ha, fun b hb => ?_⟩
    obtain ⟨⟨w, hw, h_step_25197⟩, hw'⟩ := hab b hb
    intro a'
    rw [h_step_25197 _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (h_step_39866 i))]
    exact hw' w hw a'

end aux_sym_5167.AuxNs6225.AuxNs36
