module

public import Proofs.Measure.MeasureGaloisNumberField210
public import Proofs.Measure.MeasureGaloisNumberField110
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Galois.GaloisNumberFieldDistEqZero4
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureMatrixRingHom4
public import Proofs.Measure.MeasurePrimeFilterLe12
public import Proofs.Measure.MeasureFilterDistEqZero3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_10388 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
      E.S.b F.aux_sym_594 (E.S.aux_sym_344 F.auxDef_5833) ≤ E.S.b F.aux_sym_594 (E.S.aux_sym_344 (E.finsetDef_11 F.σ F.r F.X.aux_sym_1535)) + E.g.β * (E.Z ^ k)⁻¹ := by
  intro k
  refine ⟨0, 0, ?_⟩
  intro E _ F _
  haveI : E.w.W.IsDense := E.w.aux_lem_6289
  have hU := F.X.aux_sym_4795
  have h_step_51372 : AuxNs2909 F.X.aux_sym_1535 :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 (E := F.X.aux_sym_1535) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω)) hU
  have hR : AuxNs2909 fun ω => (F.X.V ω, F.X.A ω, F.X.U ω) :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10511 (E := F.X.aux_sym_1535) (E' := fun ω => (F.X.V ω, F.X.A ω, F.X.U ω)) hU
  have hV : AuxNs2909 F.X.V :=
    aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 (E := F.X.V) (E' := fun ω => (F.X.A ω, F.X.U ω)) hR
  have hIR : aux_sym_4249.aux_sym_1256.Indep F.X.aux_sym_1535 fun ω => (F.X.V ω, F.X.A ω, F.X.U ω) :=
    (aux_sym_3104.mp hU).2.2
  have hI : aux_sym_4249.aux_sym_1256.Indep F.X.aux_sym_1535 F.X.V :=
    hIR.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have h_step_7630 : AuxNs2909 (aux_sym_352 F.X.V F.X.aux_sym_1535) :=
    aux_sym_3104.mpr ⟨hV, h_step_51372, hI.symm⟩
  have h_step_32598 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (E.aux_sym_8338 F.v) :=
    ⟨F.fld_2063.1, F.fld_2063.2.1, E.g, E.aux_sym_7415, E.fld_2971, F.fld_2063.2.2.2.1⟩
  have h_step_30224 : AuxNs3846 F.aux_sym_594 := E.ℛ.aux_sym_3123 F.X.aux_sym_1535 h_step_32598 F.fld_2063.2.2.2.2 h_step_51372
  have h_step_28516 : aux_sym_34 F.X.aux_sym_1535 F.aux_sym_594 := E.ℛ.fix F.X.aux_sym_1535 h_step_32598 F.fld_2063.2.2.2.2 h_step_51372
  have hres : ∀ j : ℕ, auxDef_10189 (E.aux_sym_81 (j + 1) F.X.aux_sym_1535) F.X.aux_sym_1535 := by
    intro j o o' h
    exact congrArg (fun x : aux_sym_8728 E.w.D F.S.Ω =>
      zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ (j + 1)) (E.w.algHomDef_175 1 (fun _ => x) o)) h
  have h_step_45759 : ∀ j : ℕ, Loc (E.aux_sym_81 (j + 1) F.X.aux_sym_1535) := fun j => h_step_51372.1.aux_decl_1006 (hres j)
  have h_step_40411 : AuxNs3846 (E.finsetDef_11 F.σ F.r F.X.aux_sym_1535) :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_266 E.w _ fun j _ =>
      ((aux_sym_9833.Field.AuxNs305.aux_lem_23461 (h := E.w.toAuxStruct6) (h_step_45759 j)).smul _).aux_sym_3123
  have h_step_52492 : aux_sym_34 F.X.aux_sym_1535 (E.finsetDef_11 F.σ F.r F.X.aux_sym_1535) :=
    aux_sym_9833.Field.AuxNs305.AuxNs6869.MeasureGaloisNs55.of_finset_lem_243 E.w _ fun j _ =>
      aux_sym_4249.aux_sym_1256.AuxNs1721.of_nnreal_lem_478 ((aux_sym_9660 (h_step_45759 j)).mono (hres j)) _
  set t : ℝ≥0 := (F.σ 0).toNNReal with ht
  have hu : aux_sym_9833.Field.AuxNs305.AuxNs6591 E.w.toAuxStruct6 (t • aux_sym_9505 E.w.W F.X.V) :=
    (aux_sym_9833.Field.AuxNs305.aux_lem_23461 (h := E.w.toAuxStruct6) hV.1).smul t
  obtain ⟨u', hu', h_step_19063, -, h_step_47642⟩ := aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) h_step_7630 t
  have key := E.S.aux_lem_12011 hu hu' h_step_19063 (h_step_47642 _ h_step_40411 h_step_52492) (h_step_47642 _ h_step_30224 h_step_28516) h_step_40411.aux_sym_181 h_step_30224.aux_sym_181
  have hip : aux_sym_6129 F.aux_sym_594 (t • aux_sym_9505 E.w.W F.X.V) = 0 := by
    rw [eq_of_nnreal_lem_359, (aux_eq_zero_lem_205 hI h_step_28516).2, mul_zero]
  have hpos : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.aux_sym_5516
    exact mul_nonneg E.g.fld_2271.le (inv_nonneg.mpr (pow_pos h_step_1054 k).le)
  show E.S.b F.aux_sym_594 (E.S.aux_sym_344 (E.finsetDef_11 F.σ F.r F.X.aux_sym_1535 ⊞₂ t • aux_sym_9505 E.w.W F.X.V)) ≤ _
  rw [key, hip]
  linarith

end aux_sym_10207.AuxNs3964.AuxNs4305

end
