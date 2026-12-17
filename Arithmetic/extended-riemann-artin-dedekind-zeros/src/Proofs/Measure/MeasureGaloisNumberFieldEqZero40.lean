module

public import Proofs.Measure.MeasureGaloisNumberField23
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.ZMod.ZmodFinsetCard15
public import Proofs.Measure.MeasureEventuallyFilterEq6
public import Proofs.Galois.GaloisNumberFieldDist3
public import Proofs.Measure.MeasureMatrixRingHom4
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Topology.FilterContinuousDistEqZero2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs6460
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field aux_sym_10207.aux_sym_141.AuxNs5544 aux_sym_1069

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem nnreal_eq_zero_lem_18 {X : Type*} [MetricSpace X] [aux_sym_10020 X] (x : X) : (0 : ℝ≥0) • x = 0 :=
  AuxNs3948.aux_eq_lem_10541 (by rw [aux_sym_10020.aux_eq_lem_14871, AuxNs3948.aux_eq_zero_lem_235, AuxNs3948.aux_eq_zero_lem_2150]; simp)

theorem aux_lem_24267 {S : AuxNs6424} {D : Type} [Fintype D] [DecidableEq D] (X : AuxNs4832 S D) :
    auxDef_10189 (X.X 0) (aux_sym_352 X.aux_sym_1535 X.V) := by
  intro ω ω' h
  simp only [aux_sym_352, Prod.mk.injEq] at h
  funext c
  simp [AuxNs4832.X, AuxNs4832.aux_sym_7132, AuxNs4832.T, h.1, h.2]

theorem aux_eq_lem_8900 (E : AuxNs3964 L) (F : E.AuxNs1635) :
    E.S.b F.B (E.S.aux_sym_344 (auxDef_2059 F)) = E.S.b F.B (E.S.aux_sym_344 F.auxDef_5833) := by
  have hU : AuxNs2909 (aux_sym_352 F.X.aux_sym_1535 (aux_sym_352 F.X.V (aux_sym_352 F.X.A F.X.U))) := F.X.aux_sym_4795
  obtain ⟨h_step_51372, h_step_6601, h_step_29798⟩ := aux_sym_3104.1 hU
  obtain ⟨hV, hAU, h_step_44672⟩ := aux_sym_3104.1 h_step_6601
  obtain ⟨hA, -, -⟩ := aux_sym_3104.1 hAU
  have h_step_21057 : aux_sym_4249.aux_sym_1256.Indep (aux_sym_352 F.X.aux_sym_1535 F.X.V) (aux_sym_352 F.X.A F.X.U) := (Indep.aux_lem_58 h_step_29798 h_step_44672).1
  have h_step_15547 : aux_sym_4249.aux_sym_1256.Indep (aux_sym_352 F.X.aux_sym_1535 F.X.V) F.X.A := h_step_21057.mono (aux_lem_22342 _) (aux_sym_10186 _ _)
  have h_step_1304 : AuxNs2909 (aux_sym_352 F.X.aux_sym_1535 F.X.V) :=
    aux_sym_3104.2 ⟨h_step_51372, hV, h_step_29798.mono (aux_lem_22342 _) (aux_sym_10186 _ _)⟩
  have h_step_16059 : AuxNs2909 (aux_sym_352 F.X.A (aux_sym_352 F.X.aux_sym_1535 F.X.V)) := aux_sym_3104.2 ⟨hA, h_step_1304, h_step_15547.symm⟩
  obtain ⟨u', hu', h_step_19063, -, h_step_47642⟩ :=
    aux_sym_10207.AuxNs2966.aux_lem_25785 (h := E.w.toAuxStruct6) h_step_16059 (F.σ 0).toNNReal
  by_cases ht : (F.σ 0).toNNReal = 0
  · have h0 : (F.σ 0).toNNReal • aux_sym_9505 E.w.W F.X.A = 0 := by rw [ht]; exact nnreal_eq_zero_lem_18 _
    rw [show auxDef_2059 F = F.auxDef_5833 ⊞₂ (F.σ 0).toNNReal • aux_sym_9505 E.w.W F.X.A from rfl, h0, aux_sym_4274]
  have hu : AuxNs305.AuxNs6591 E.w.toAuxStruct6 ((F.σ 0).toNNReal • aux_sym_9505 E.w.W F.X.A) :=
    ⟨(aux_sym_1917.F (Setoid.ker F.X.A)).aux_sym_226 (F.σ 0).toNNReal,
      aux_sym_10855.scale (aux_lem_15041 hA.1) (lt_of_le_of_ne (F.σ 0).toNNReal.2 (Ne.symm (by exact_mod_cast ht))),
      E.w.W.scale _ _ ht (aux_lem_15041 hA.1)⟩
  have h_step_54353 : AuxNs2909 (F.X.X 0) := by
    have h0 := F.X.aux_lem_18355 0 (Nat.zero_le _)
    have h1 := (aux_sym_3104.1 (aux_sym_3104.1 h0).2.1).1
    exact (aux_iff_lem_1763.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_step_6903 : AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (E.aux_sym_8338 F.v) :=
    ⟨F.aux_sym_10919.1, F.aux_sym_10919.2.1, E.g, E.aux_sym_7415, E.fld_2971, F.aux_sym_10919.2.2.2.1⟩
  have hBN : AuxNs3846 F.B := E.ℛ.aux_sym_3123 (F.X.X 0) h_step_6903 F.aux_sym_10919.2.2.2.2 h_step_54353
  have aux_sym_9408 : aux_sym_34 (aux_sym_352 F.X.aux_sym_1535 F.X.V) F.B :=
    aux_sym_34.mono (E.ℛ.fix (F.X.X 0) h_step_6903 F.aux_sym_10919.2.2.2.2 h_step_54353) (aux_lem_24267 F.X)
  have h_step_40898 : Loc F.X.aux_sym_1535 := h_step_51372.1
  have hres : ∀ j : ℕ, auxDef_10189 (E.aux_sym_81 (j + 1) F.X.aux_sym_1535) (aux_sym_352 F.X.aux_sym_1535 F.X.V) := by
    intro j ω ω' h
    simp only [aux_sym_352, Prod.mk.injEq] at h
    exact congrArg (fun x => zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ (j + 1)) (E.w.algHomDef_175 1 (fun _ => x) ω)) h.1
  have h_step_12618 := (aux_lem_5172 (X := E.w.W.M.F) (aux_sym_352 F.X.aux_sym_1535 F.X.V)).1
  have h_step_52492 : aux_sym_34 (aux_sym_352 F.X.aux_sym_1535 F.X.V) (E.finsetDef_11 F.σ F.r F.X.aux_sym_1535) := by
    refine h_step_12618.aux_sym_4518 fun j _ => h_step_12618.smul _ _ ?_
    exact aux_sym_34.mono (aux_sym_9660 (h_step_1304.1.aux_decl_1006 (hres j))) (hres j)
  have h_step_9898 : aux_sym_34 (aux_sym_352 F.X.aux_sym_1535 F.X.V) ((F.σ 0).toNNReal • aux_sym_9505 E.w.W F.X.V) :=
    h_step_12618.smul _ _ (aux_sym_34.mono (aux_sym_9660 hV.1) (aux_sym_2975 _ _))
  have h_step_31766 : aux_sym_34 (aux_sym_352 F.X.aux_sym_1535 F.X.V) F.auxDef_5833 := h_step_12618.box _ h_step_52492 _ h_step_9898
  have h_step_7475 := Ext.aux_lem_1820 E.w.toExt
  have h_step_1813 : AuxNs5943 {x : E.w.W.M.F | AuxNs3846 x} := ⟨by
      have h0 := aux_lem_13361 (W := E.w.W) (Loc.aux_decl_1006 hA.1 (Z' := fun _ : aux_sym_1797 => ()) (fun _ _ _ => rfl))
      rwa [aux_eq_zero_lem_579] at h0, fun c x hx => h_step_7475.2.2 c x hx, fun x hx y hy => h_step_7475.2.1 x y hx hy⟩
  have h_step_40411 : AuxNs3846 (E.finsetDef_11 F.σ F.r F.X.aux_sym_1535) :=
    h_step_1813.aux_sym_4518 fun j _ => h_step_1813.smul _ _ (aux_lem_13361 (h_step_1304.1.aux_decl_1006 (hres j)))
  have h_step_16531 : AuxNs3846 F.auxDef_5833 := h_step_1813.box _ h_step_40411 _ (h_step_1813.smul _ _ (aux_lem_13361 hV.1))
  have h_step_45986 := aux_sym_10207.AuxNs2966.aux_lem_12011 E.S hu hu' h_step_19063 (h_step_47642 _ h_step_16531 h_step_31766) (h_step_47642 _ hBN aux_sym_9408) h_step_16531.aux_sym_181 hBN.aux_sym_181
  have hip : aux_sym_6129 F.B ((F.σ 0).toNNReal • aux_sym_9505 E.w.W F.X.A) = 0 := by
    have : E.w.W.IsDense := Ext.aux_lem_6289 E.w.toExt
    rw [AuxNs3948.eq_of_nnreal_lem_359, (aux_eq_zero_lem_205 h_step_15547 aux_sym_9408).2, mul_zero]
  rw [show auxDef_2059 F = F.auxDef_5833 ⊞₂ (F.σ 0).toNNReal • aux_sym_9505 E.w.W F.X.A from rfl, h_step_45986, hip, add_zero]

end aux_sym_10207.AuxNs3964.AuxNs6460

end
