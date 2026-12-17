module

public import Proofs.Measure.MeasureGaloisNumberField89
public import Proofs.Measure.MeasureGaloisNumberFieldLe45
public import Proofs.Measure.MeasureGaloisNumberFieldExists18

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs1851
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : AuxNs3964 L}

private theorem aux_exists_lem_42 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    aux_sym_270 E.w.toExt E.sc.T F.B := by
  obtain ⟨c, hc⟩ := log_nnreal_le_lem_2 (L := L) 0
  refine ⟨c, fun E hE F => ?_⟩
  have hu0 := F.X.aux_lem_18355 0 (Nat.zero_le _)
  have hu1 : AuxNs2909 fun ω => ((fun i : Fin (F.S.r + 1 - 0) => F.X.X (0 + (i : ℕ)) ω), F.X.U ω) :=
    aux_sym_1069.aux_sym_10511 (E := fun ω (i : Fin 0) => F.X.X' (i : ℕ) ω) hu0
  have hu2 : AuxNs2909 fun ω (i : Fin (F.S.r + 1 - 0)) => F.X.X (0 + (i : ℕ)) ω :=
    aux_sym_1069.aux_sym_9113 (E' := F.X.U) hu1
  have hu3 := (aux_iff_lem_1763
    (E := fun (i : Fin (F.S.r + 1 - 0)) ω => F.X.X (0 + (i : ℕ)) ω)).1 hu2 |>.1 ⟨0, by omega⟩
  have h_step_54353 : AuxNs2909 (F.X.X 0) := by simpa using hu3
  have h := hc E hE (ν := Unit) (μ := Fin 0) F.m (fun _ => E.aux_sym_8338 F.v) (fun _ => F.S.N 0)
    (fun _ => F.X.X 0) (fun _ => Unit) (fun _ _ => ()) (fun _ => 1) (fun _ => 0)
    (by simp) (by simp) (fun _ => F.aux_sym_10919) (fun _ => h_step_54353) (fun j => j.elim0) (fun j => j.elim0)
    (fun _ => le_refl _) (fun _ => zero_le_one)
  simpa [aux_sym_4518, AuxNs1635.B] using h.1

theorem small (hH : AuxNs305.expNnrealDef_4 L) : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs1635,
    aux_sym_270 E.w.toExt E.sc.T F.B ∧ ∀ j < F.S.r, aux_sym_270 E.w.toExt E.sc.T (wt F j) := by
  obtain ⟨c₁, h₁⟩ := aux_exists_lem_42 (L := L)
  obtain ⟨c₂, h₂⟩ := AuxNs4137.aux_lt_lem_37 hH
  exact ⟨max c₁ c₂, fun E hE F =>
    ⟨h₁ E (hE.mono (le_max_left _ _)) F, h₂ E (hE.mono (le_max_right _ _)) F⟩⟩

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs1851

end
