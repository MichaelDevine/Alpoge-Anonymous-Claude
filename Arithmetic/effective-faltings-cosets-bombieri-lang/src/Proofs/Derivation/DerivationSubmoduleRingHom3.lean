module
public import Proofs.Derivation.DerivationMatrixDet3

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs1934.aux_sym_66
open aux_sym_5167.V.AuxNs1934 aux_sym_5167.V.AuxNs1934.AuxStruct121

private def ringHomDef_9 (X : AuxStruct121) : AuxStruct121.AuxNs447 X X where
  j := RingHom.id X.K
  e := Function.Embedding.refl _
  coord _ := rfl
  const _ hx := hx
  size _ _ hx := hx
  val _ hx := ⟨hx, rfl⟩

private theorem eq_zero_of_derivation_submodule_lem {K ι : Type} [Field K] [CharZero K] {S : Set K}
    {v : ι → Derivation ℚ K K} (aux_sym_6589 : ∀ a, ∀ x ∈ S, v a x = 0) {u : Derivation ℚ K K}
    (hu : u ∈ Submodule.span K (Set.range v)) : ∀ x ∈ S, u x = 0 := by
  intro x hx
  induction hu using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, rfl⟩ := hy
    exact aux_sym_6589 a x hx
  | zero => exact Derivation.zero_apply x
  | add y z _ _ hy hz => rw [Derivation.add_apply, hy, hz, add_zero]
  | smul c y _ hy => rw [Derivation.smul_apply, hy, smul_zero]

private theorem of_derivation_lem_78 (X : AuxStruct121) (g r : ℕ) (v : Fin r → Derivation ℚ X.K X.K)
    (aux_sym_6589 : X.AuxNs670 g v) : derivation_submodule_aux (ringHomDef_9 X) v v := by
  intro u
  constructor
  · intro hu
    refine ⟨eq_zero_of_derivation_submodule_lem (S := (X.κ : Set X.K)) aux_sym_6589.1 hu, ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun X.K).1 hu
    exact ⟨c, fun x => by simp [ringHomDef_9]⟩
  · rintro ⟨-, c, hc⟩
    have hu : u = ∑ a, c a • v a := by
      ext x
      have hx := hc x
      simp only [ringHomDef_9, RingHom.id_apply] at hx
      simp [hx]
    rw [hu]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

theorem aux_lem_1735 : auxDef_7139 := by
  intro G aux_sym_6938 X E Φ Φ' r g v J hX hΦ h_step_43071 hsub aux_sym_6589
  exact aux_sym_6938 X X (ringHomDef_9 X) E Φ Φ' r r g g v v J le_rfl hX hX hΦ h_step_43071
    (fun f hf => hsub hf) aux_sym_6589 aux_sym_6589 (of_derivation_lem_78 X g r v aux_sym_6589)

end aux_sym_5167.V.AuxNs1934.aux_sym_66
