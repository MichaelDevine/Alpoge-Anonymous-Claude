module

public import Proofs.Measure.MeasureGaloisNumberFieldDefs18
public import Proofs.Measure.MeasureGaloisNumberFieldNe10
public import Proofs.Measure.MeasureFinsetCard2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3726
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869 aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_alg_hom_nnreal_lem_2 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] {K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ} {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    {Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172} {X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)} {pos : κ → ν} {ω : ℕ} [NeZero ω]
    {W : κ → aux_sym_1797 → aux_sym_8728 w.D ω} (hG : AlgHomNnrealCardStruct2 K aux_sym_4014 a Λ X pos ω W) (α : κ) :
    aux_sym_297 (fun o => auxDef_7175 p (auxDef_5517 w X pos W (pos α)) o ≠ auxDef_7175 p (X (pos α)) o + auxDef_7175 p (W α) o) ≤ sc.τ / 4 := by
  have hc : auxDef_5517 w X pos W (pos α) = w.auxDef_6287 1 (X (pos α)) (w.algHomDef_175 1 (W α)) := by
    unfold auxDef_5517
    split_ifs with h
    · rw [show h.choose = α from hG.inj h.choose_spec]
    · exact absurd ⟨α, rfl⟩ h
  have h_step_16836 : AuxNs2909 (aux_sym_352 (X (pos α)) (W α)) := by
    let f : ((∀ γ, aux_sym_8728 w.D (aux_sym_4014 γ)) × (κ → aux_sym_8728 w.D ω)) →+ aux_sym_8728 w.D (aux_sym_4014 (pos α)) × aux_sym_8728 w.D ω :=
      ((Pi.evalAddMonoidHom (fun γ => aux_sym_8728 w.D (aux_sym_4014 γ)) (pos α)).comp (AddMonoidHom.fst _ _)).prod
        ((Pi.evalAddMonoidHom (fun _ : κ => aux_sym_8728 w.D ω) α).comp (AddMonoidHom.snd _ _))
    have hf : Function.Surjective f := by
      rintro ⟨x, y⟩
      refine ⟨(Function.update 0 (pos α) x, Function.update 0 α y), ?_⟩
      simp [f]
    exact AuxNs2909.comp hG.fld_1969 (aux_lem_30302 f hf)
  have aux_sym_6589 := MeasureGaloisNs194.card_le_lem_227 w h_step_16836 1
  simp only [Int.cast_one, one_mul, Int.natAbs_one, Nat.cast_one, mul_one] at aux_sym_6589
  have hQ : (0 : ℝ) < aux_sym_4014 (pos α) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
  have hb : (Fintype.card w.D : ℝ) * ω / aux_sym_4014 (pos α) ≤ sc.τ / 4 := by
    rw [div_le_iff₀ hQ]
    have := hG.side α
    linarith only [this]
  refine le_trans ?_ (aux_sym_6589.trans hb)
  unfold aux_sym_297
  refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro he
  apply ho
  simp only [auxDef_7175, hc, he, map_add]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs1830.AuxNs3726
