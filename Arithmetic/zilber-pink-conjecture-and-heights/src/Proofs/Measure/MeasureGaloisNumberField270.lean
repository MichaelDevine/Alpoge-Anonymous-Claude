module
public import Proofs.Measure.MeasureGaloisNumberField336
public import Proofs.Measure.MeasureGaloisNumberField367
public import Proofs.NumberField.NumberFieldFinrankLinearMapEq3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4982
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_9833 aux_sym_9833.Field aux_sym_9833.Field.AuxNs305 aux_sym_9833.Field.AuxNs305.AuxNs6869

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem of_alg_hom_nnreal_lem_10 {w : AuxNs1686 L} {c cF : ℕ} {sc : AuxStruct286} {g : aux_sym_6503} {aux_sym_5427 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : aux_sym_360 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : AuxNs3404 w c cF sc g aux_sym_5427 σ p κ) {ν : Type} [Fintype ν]
    [DecidableEq ν] {aux_sym_4014 : ν → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {a : ν × (L ≃ₐ[ℚ] L) → ℕ → ℝ → ℝ≥0} {aux_sym_3172 : ℝ}
    (Λ : w.AuxStruct302 sc ν aux_sym_4014 a aux_sym_3172) (X : ∀ γ, aux_sym_1797 → aux_sym_8728 w.D (aux_sym_4014 γ)) (pos : κ → ν) (hinj : Function.Injective pos)
    (hpos : ∀ α, K.logCardDef_6 (aux_sym_4014 (pos α))) (ω : ℕ) [NeZero ω] (W : κ → aux_sym_1797 → aux_sym_8728 w.D ω)
    (h_step_16836 : AuxNs2909 (fun o => ((fun γ => X γ o), (fun α => W α o)))) :
    aux_sym_6129 (w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) (K.aux_lem_28808 hpos) fun α => X (pos α)))
             (w.auxDef_6224 p (Λ.aux_sym_283 (auxDef_5517 w X pos W))) =
      aux_sym_6129 (w.auxDef_6224 p (K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) (K.aux_lem_28808 hpos) (auxDef_14196 w X pos W)))
        (w.auxDef_6224 p (Λ.aux_sym_283 X)) := by
  classical
  obtain ⟨h_step_10031, h_step_25290, h_step_23585⟩ := aux_sym_3104.mp h_step_16836
  have h_step_45997 : ∀ γ, AuxNs2909 (X γ) := (aux_iff_lem_1763.mp h_step_10031).1
  let h_step_18719 : (κ → aux_sym_8728 w.D ω) → ∀ γ, aux_sym_8728 w.D (aux_sym_4014 γ) := fun u γ =>
    if h : ∃ α, pos α = γ then zmodDef_268 (w.aux_decl_33 1) (aux_sym_4014 γ) (aux_sym_1850 (w.aux_decl_33 1) (u h.choose)) else 0
  obtain ⟨g, hg, h_step_11129⟩ := aux_lem_23983 h_step_10031 h_step_23585 fun u => Equiv.addRight (h_step_18719 u)
  have h_step_22154 : ∀ γ, aux_decl_574 g (X γ) = auxDef_5517 w X pos W γ := by
    intro γ
    funext o
    have h1 : aux_decl_574 g (X γ) o = X γ o + h_step_18719 (fun α => W α o) γ := congrFun (congrFun hg o) γ
    rw [h1]
    unfold auxDef_5517
    simp only [h_step_18719]
    split_ifs with h
    · rfl
    · exact add_zero _
  have h_step_53399 : ∀ α, aux_decl_574 g (W α) = W α := fun α => by
    funext o
    exact congrFun (congrFun h_step_11129 o) α
  have h_step_6912 : ∀ α, aux_decl_574 g (auxDef_14196 w X pos W α) = X (pos α) := by
    intro α
    funext o
    have hex : ∃ α', pos α' = pos α := ⟨α, rfl⟩
    have hch : hex.choose = α := hinj hex.choose_spec
    have h1 : X (pos α) (g.1.symm o) = auxDef_3892 (w.aux_decl_33 1) (X (pos α) o) (aux_sym_1850 (w.aux_decl_33 1) (W α o)) := by
      have h := congrFun (h_step_22154 (pos α)) o
      rw [show auxDef_5517 w X pos W (pos α) = w.auxDef_6287 1 (X (pos α)) (w.algHomDef_175 1 (W α)) by
        unfold auxDef_5517; rw [dif_pos hex, hch]] at h
      exact h
    have h2 : W α (g.1.symm o) = W α o := congrFun (h_step_53399 α) o
    show auxDef_3892 (w.aux_decl_33 1) (X (pos α) (g.1.symm o)) (-aux_sym_1850 (w.aux_decl_33 1) (W α (g.1.symm o))) = X (pos α) o
    rw [h1, h2]
    simp only [auxDef_3892]
    rw [add_assoc, ← aux_eq_lem_9790, add_neg_cancel, aux_eq_zero_lem_1679, add_zero]
  have hUf : ∀ α, AuxNs2909 (auxDef_14196 w X pos W α) := by
    intro α
    have h : aux_decl_574 g⁻¹ (X (pos α)) = auxDef_14196 w X pos W α := by
      rw [← h_step_6912 α]
      funext o
      simp [aux_decl_574, Equiv.Perm.inv_def]
    rw [← h]
    exact (h_step_45997 (pos α)).aux_decl_574 g⁻¹
  have hu : g • K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) (K.aux_lem_28808 hpos) (auxDef_14196 w X pos W) =
      K.U.aux_sym_10815 (fun α => aux_sym_4014 (pos α)) (K.aux_lem_28808 hpos) fun α => X (pos α) := by
    simp only [AuxNs1686.AuxNs4423.aux_sym_10815, eq_of_finset_lem_52]
    congr 1
    funext α
    rw [AuxNs1686.AuxStruct96.eqv _ g _ (hUf α), h_step_6912 α]
  have aux_sym_6589 : g • Λ.aux_sym_283 X = Λ.aux_sym_283 (auxDef_5517 w X pos W) := by
    simp only [AuxNs1686.AuxStruct302.aux_sym_283, eq_of_finset_lem_52]
    congr 1
    funext γ
    rw [Λ.eqv γ g (X γ) (h_step_45997 γ), h_step_22154 γ]
  rw [← hu, ← aux_sym_6589, AuxStruct53.aux_eq_lem_22, AuxStruct53.aux_eq_lem_22, AuxStruct6.aux_lem_31005, AuxStruct6.aux_lem_31005, AuxStruct53.aux_eq_lem_13580]

end aux_sym_9833.Field.AuxNs305.AuxNs6869.AuxNs4982
