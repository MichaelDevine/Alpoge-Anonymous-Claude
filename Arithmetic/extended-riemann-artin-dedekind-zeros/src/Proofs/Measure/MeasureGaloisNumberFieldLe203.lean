module

public import Proofs.Measure.MeasureGaloisNumberField210
public import Proofs.Galois.GaloisNumberFieldDistEqZero2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4305.AuxNs6305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_decl_213 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
    ∀ u' : E.w.W.M.F, AuxNs305.AuxNs6591 E.w.toAuxStruct6 u' → aux_sym_6440.aux_sym_9799 (aux_sym_9505 E.w.W F.X.V) u' →
      (∀ y : E.w.W.M.F, aux_sym_34 F.X.V y → aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W F.X.V) u' y) →
      (∀ y : E.w.W.M.F, AuxNs3846 y → aux_sym_34 F.X.aux_sym_1535 y → aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W F.X.V) u' y) →
      E.S.b (F.aux_sym_594 ⊞₂ aux_sym_9505 E.w.W F.X.V) (E.S.aux_sym_344 F.auxDef_5833) + E.S.b u' (E.S.aux_sym_344 F.auxDef_5833) ≤
        E.S.b F.aux_sym_594 (E.S.aux_sym_344 F.auxDef_5833) + E.g.β * (E.Z ^ k)⁻¹ / 2 := by
  intro k
  refine ⟨0, 0, ?_⟩
  intro E _ F _ u' hu' hO _ h_step_51372
  have := E.w.aux_lem_6289
  have h_step_10872 : Loc F.X.V := F.X.aux_sym_4795.1.comp (fun t => t.2.1)
  have h_step_41594 : AuxNs305.AuxNs6591 E.w.toAuxStruct6 (aux_sym_9505 E.w.W F.X.V) := ⟨_, aux_lem_15041 h_step_10872, rfl⟩
  have h_step_43915 : AuxNs2909 F.X.aux_sym_1535 := aux_sym_1069.aux_sym_9113 F.X.aux_sym_4795
  have h_step_20527 := F.fld_2063
  have h_step_32598 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (E.aux_sym_8338 F.v) :=
    ⟨h_step_20527.1, h_step_20527.2.1, E.g, E.aux_sym_7415, E.fld_2971, h_step_20527.2.2.2.1⟩
  have h_step_1106 : AuxNs3846 F.aux_sym_594 := E.ℛ.aux_sym_3123 F.X.aux_sym_1535 h_step_32598 h_step_20527.2.2.2.2 h_step_43915
  have h_step_38693 : aux_sym_34 F.X.aux_sym_1535 F.aux_sym_594 := E.ℛ.fix F.X.aux_sym_1535 h_step_32598 h_step_20527.2.2.2.2 h_step_43915
  have h_step_50299 : aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W F.X.V) u' F.aux_sym_594 := h_step_51372 _ h_step_1106 h_step_38693
  have h_step_24308 : aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W F.X.V) u' (aux_sym_9505 E.w.W F.X.V) := hO.aux_sym_5519
  have h_step_1474 : aux_sym_6440.AuxNs5301 u' (aux_sym_9505 E.w.W F.X.V) (F.aux_sym_594 ⊞₂ aux_sym_9505 E.w.W F.X.V) := (hO.aux_lem_29127 h_step_50299 h_step_24308).symm
  have h_step_47938 : (F.aux_sym_594 ⊞₂ aux_sym_9505 E.w.W F.X.V).aux_sym_181 = 0 := by
    rw [aux_sym_6440.aux_eq_lem_2289, h_step_1106.aux_sym_181, (aux_lem_13361 h_step_10872).aux_sym_181, add_zero]
  have hvol : E.S.aux_sym_10069 (E.S.aux_sym_344 F.auxDef_5833) = 0 := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem F.auxDef_5833 F.auxDef_5833).2.1
  have hs := AuxNs2966.aux_le_lem_6738 E.S hu' h_step_41594 hO.symm h_step_1474 h_step_47938 _ hvol
  rw [hO.aux_eq_lem_8972 h_step_50299] at hs
  have aux_sym_5944 : 0 < E.Z := by linarith [E.aux_sym_5516]
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ / 2 := by
    have := E.g.fld_2271
    positivity
  linarith

end aux_sym_10207.AuxNs3964.AuxNs4305.AuxNs6305

end
