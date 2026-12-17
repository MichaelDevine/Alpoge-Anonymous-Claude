module

public import Proofs.Measure.MeasureGaloisNumberField218
public import Proofs.Galois.GaloisNumberFieldNnrealEqZero3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs5206
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_9456 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    (E.A : ℝ) * aux_sym_6129 F.B (aux_sym_4646 F 0) ≤ E.S.b F.B (E.S.aux_sym_344 (E.A • aux_sym_4646 F 0)) := by
  refine ⟨0, fun E _ F => ?_⟩
  have h_step_34073 := F.aux_sym_10919
  have h_step_6903 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (E.aux_sym_8338 F.v) :=
    ⟨h_step_34073.1, h_step_34073.2.1, E.g, E.aux_sym_7415, E.fld_2971, h_step_34073.2.2.2.1⟩
  have hu0 := F.X.aux_lem_18355 0 (Nat.zero_le _)
  have hu1 : AuxNs2909 fun ω => ((fun i : Fin (F.S.r + 1 - 0) => F.X.X (0 + (i : ℕ)) ω), F.X.U ω) :=
    aux_sym_1069.aux_sym_10511 (E := fun ω (i : Fin 0) => F.X.X' (i : ℕ) ω) hu0
  have hu2 : AuxNs2909 fun ω (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)) ω :=
    aux_sym_1069.aux_sym_9113 (E' := F.X.U) hu1
  have hu3 := (aux_iff_lem_1763
    (E := fun (i : Fin (F.S.r + 1 - 0)) ω => F.X.X (0 + (i : ℕ)) ω)).1 hu2 |>.1 ⟨0, by omega⟩
  have hunif : AuxNs2909 (F.X.X 0) := by simpa using hu3
  have hn : AuxNs3846 F.B := E.ℛ.aux_sym_3123 (F.X.X 0) h_step_6903 h_step_34073.2.2.2.2 hunif
  have hB : F.B.aux_sym_181 = 0 := GaloisNumberFieldNs45.aux_eq_zero_lem_826 E.w.toExt hn
  have key := (E.S.aux_sym_195.dist_eq_zero_lem_4 F.B (E.A • aux_sym_4646 F 0)).1
  rw [GaloisNumberFieldNs45.aux_eq_lem_1889 E.w.toExt hB, eq_of_nnreal_lem_359] at key
  exact key

end aux_sym_10207.AuxNs3964.AuxNs2764.AuxNs5206

end
