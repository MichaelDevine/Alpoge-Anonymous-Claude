module

public import Proofs.Measure.MeasureGaloisNumberField210
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Measure.MeasureGaloisNumberField197
public import Proofs.Galois.GaloisNumberFieldDistEq6
public import Proofs.Galois.GaloisNumberFieldDistEqZero4
public import Proofs.Galois.GaloisNumberFieldDist3
public import Proofs.Metric.DistNnreal4
public import Proofs.LinearMap.LinearMapZmodFilterIff
public import Proofs.Measure.MeasureFilterDistExists3
public import Proofs.Measure.MeasureSubgroupTendstoDefs2
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureZmodFilterLe30
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureLogFinsetEq2
public import Proofs.Measure.MeasureIntegralFilterLe4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs4305.AuxNs6305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace AuxNs832

theorem of_finset_lem_348 (E : AuxNs3964 L) {Γ σ : Type} (Z : aux_sym_1797 → Γ) (s : Finset σ) (u : σ → E.w.W.M.F)
    (hu : ∀ i, aux_sym_4249.aux_sym_1256.aux_sym_34 Z (u i) ∧ AuxNs3846 (u i)) :
    aux_sym_4249.aux_sym_1256.aux_sym_34 Z (aux_sym_4518 s u) ∧ AuxNs3846 (aux_sym_4518 s u) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · rw [aux_sym_4249.aux_sym_1256.eq_of_finset_lem_52]
    exact congrArg (aux_sym_4518 s) (funext fun i => (hu i).1 g hg)
  · unfold aux_sym_4518
    generalize s.toList = l
    induction l with
    | nil => exact (aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14.aux_lem_403 E.w.toAuxStruct6 Z).2
    | cons i l ih =>
      simp only [List.map_cons, List.foldr_cons]
      exact (aux_sym_9833.Field.Ext.aux_lem_1820 E.w.toAuxStruct6.toExt).2.1 _ _ (hu i).2 ih

theorem aux_eq_zero_lem_1177 (E : AuxNs3964 L) (σ : ℕ → ℝ) (r : ℕ) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q)
    (hres : ∀ j, Loc (E.aux_sym_81 (j + 1) X) ∧ auxDef_10189 (E.aux_sym_81 (j + 1) X) X) :
    (E.finsetDef_11 σ r X).aux_sym_181 = 0 ∧ aux_sym_4249.aux_sym_1256.aux_sym_34 X (E.finsetDef_11 σ r X) ∧ AuxNs3846 (E.finsetDef_11 σ r X) := by
  have hpp : ∀ j, aux_sym_9833.Field.AuxNs305.AuxNs6591 E.w.toAuxStruct6 ((σ j - σ (j + 1)).toNNReal • aux_sym_9505 E.w.W (E.aux_sym_81 (j + 1) X)) :=
    fun j => (aux_sym_9833.Field.AuxNs305.aux_lem_23461 (hres j).1).smul _
  refine ⟨?_, of_finset_lem_348 E X _ _ fun j => ⟨?_, (hpp j).aux_sym_3123⟩⟩
  · unfold AuxNs3964.finsetDef_11
    rw [aux_sym_9833.Field.AuxNs305.of_finset_lem_230]
    exact Finset.sum_eq_zero fun j _ => (hpp j).aux_sym_8397
  · intro g hg
    rw [smul_comm g, ((aux_sym_4249.aux_sym_1256.aux_sym_9660 (hres j).1).mono (hres j).2) g hg]

theorem aux_lem_17042 (E : AuxNs3964 L) {q : ℕ} (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (hX : Loc X) (k : ℕ) :
    Loc (E.aux_sym_81 k X) ∧ auxDef_10189 (E.aux_sym_81 k X) X := by
  refine ⟨hX.comp fun x => zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ k) (aux_sym_1850 (E.w.aux_decl_33 1) x), fun ω ω' h => ?_⟩
  show zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ k) (aux_sym_1850 (E.w.aux_decl_33 1) (X ω)) = zmodDef_268 (E.w.aux_decl_33 1) (E.P ^ k) (aux_sym_1850 (E.w.aux_decl_33 1) (X ω'))
  rw [h]

theorem aux_le_lem_5855 (E : AuxNs3964 L) (F : E.AuxNs1635)
    (hres : ∀ j, Loc (E.aux_sym_81 (j + 1) F.X.aux_sym_1535) ∧ auxDef_10189 (E.aux_sym_81 (j + 1) F.X.aux_sym_1535) F.X.aux_sym_1535)
    (u' : E.w.W.M.F) (hu' : AuxNs305.AuxNs6591 E.w.toAuxStruct6 u') (h_step_19063 : aux_sym_6440.aux_sym_9799 (aux_sym_9505 E.w.W F.X.V) u')
    (h_step_47642 : ∀ y : E.w.W.M.F, AuxNs3846 y → aux_sym_34 F.X.aux_sym_1535 y → aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W F.X.V) u' y) :
    -(F.σ 0 * H F.X.V) ≤ E.S.b u' (E.S.aux_sym_344 F.auxDef_5833) := by
  have hU := F.X.aux_sym_4795
  have h_step_51372 : AuxNs2909 F.X.aux_sym_1535 := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 hU
  have hV : AuxNs2909 F.X.V := aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_10511 hU)
  have h_step_23585 : aux_sym_4249.aux_sym_1256.Indep F.X.aux_sym_1535 F.X.V :=
    (aux_sym_4249.aux_sym_1256.AuxNs2909.aux_lem_150 hU).mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have h_step_10872 : Loc F.X.V := hV.1
  have h_step_41279 : 0 ≤ F.σ 0 := by
    have := F.fld_670 (Nat.zero_le F.r)
    rw [F.fld_2615 F.r le_rfl] at this
    exact this
  set t : ℝ≥0 := (F.σ 0).toNNReal with ht
  set y := aux_sym_9505 E.w.W F.X.V with hy
  set x := E.finsetDef_11 F.σ F.r F.X.aux_sym_1535 with hx
  obtain ⟨hxm, h_step_53012, h_step_14239⟩ := aux_eq_zero_lem_1177 E F.σ F.r F.X.aux_sym_1535 hres
  have h_step_20408 : aux_sym_9833.Field.AuxNs305.AuxNs6591 E.w.toAuxStruct6 y := aux_sym_9833.Field.AuxNs305.aux_lem_23461 h_step_10872
  have h_step_2463 : aux_sym_4249.aux_sym_1256.aux_sym_34 F.X.V y := aux_sym_4249.aux_sym_1256.aux_sym_9660 h_step_10872
  have h_step_8980 : aux_sym_6440.AuxNs5301 y u' x := h_step_47642 x h_step_14239 h_step_53012
  have h_step_8148 : aux_sym_6440.AuxNs5301 y u' y := aux_sym_6440.aux_sym_9799.aux_sym_5519 h_step_19063
  have h_step_53370 : aux_sym_6440.AuxNs5301 y u' u' := aux_sym_6440.aux_sym_9799.aux_lem_6816 h_step_19063
  have h_step_768 : aux_sym_6440.aux_sym_9799 (t • y) (t • u') := h_step_19063.smul t
  have hkx : aux_sym_6440.AuxNs5301 (t • y) (t • u') x := aux_sym_6440.aux_sym_9799.of_nnreal_lem_149 h_step_19063 h_step_8980 t
  have hku : aux_sym_6440.AuxNs5301 (t • y) (t • u') u' := aux_sym_6440.aux_sym_9799.of_nnreal_lem_149 h_step_19063 h_step_53370 t
  have h_step_45986 := aux_sym_10207.AuxNs2966.aux_lem_12011 E.S (h_step_20408.smul t) (hu'.smul t) h_step_768 hkx hku hxm hu'.aux_sym_8397
  have h_step_32943 : F.auxDef_5833 = x ⊞₂ t • y := rfl
  rw [h_step_32943, h_step_45986]
  have hbase : aux_sym_6129 u' x ≤ E.S.b u' (E.S.aux_sym_344 x) := by
    have := (E.S.aux_sym_195.dist_eq_zero_lem_4 u' x).1
    rwa [aux_sym_9833.aux_eq_lem_12444 hu'.aux_sym_8397, aux_sym_9833.aux_eq_lem_12444 hxm] at this
  have hyx : aux_sym_6129 y x = 0 := by
    have h2 := aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14.aux_eq_lem_13979 E.w.toAuxStruct6 h_step_23585 (a := x) (a' := 0) (b := 0) (b' := y)
      ⟨h_step_53012, h_step_14239⟩ (aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14.aux_lem_403 E.w.toAuxStruct6 F.X.aux_sym_1535)
      (aux_sym_9833.Field.AuxNs305.MeasureGaloisNs14.aux_lem_403 E.w.toAuxStruct6 F.X.V) ⟨h_step_2463, h_step_20408.aux_sym_3123⟩
    rw [aux_sym_10020.aux_sym_876]
    simpa using h2
  have h_step_54074 : aux_sym_6129 u' x = 0 := by
    have h1 := (aux_sym_6440.aux_sym_9799.aux_sym_6701 h_step_19063 x).1 h_step_8980
    rw [aux_sym_10020.aux_sym_876 x y, hyx] at h1
    rw [aux_sym_10020.aux_sym_876]
    linarith
  have h_step_17688 : aux_sym_6129 y y = H F.X.V := by
    rw [aux_sym_10020.aux_sym_2604, hy, aux_sym_4249.aux_sym_1256.aux_eq_lem_12804 h_step_10872]
  have huy : aux_sym_6129 u' (t • y) = -(F.σ 0 * H F.X.V) := by
    have h1 := (aux_sym_6440.aux_sym_9799.aux_sym_6701 h_step_19063 y).1 h_step_8148
    rw [aux_sym_10020.eq_of_nnreal_lem_359, aux_sym_10020.aux_sym_876 u' y, ht, Real.coe_toNNReal _ h_step_41279]
    rw [h_step_17688] at h1
    have : aux_sym_6129 y u' = -H F.X.V := by linarith
    rw [this]
    ring
  linarith

end AuxNs832

theorem aux_lem_63 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs1635, E.AuxNs2658 F.m F.r (E.Z ^ k')⁻¹ (E.aux_sym_8338 F.v) →
    ∀ u' : E.w.W.M.F, AuxNs305.AuxNs6591 E.w.toAuxStruct6 u' → aux_sym_6440.aux_sym_9799 (aux_sym_9505 E.w.W F.X.V) u' →
      (∀ y : E.w.W.M.F, aux_sym_34 F.X.V y → aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W F.X.V) u' y) →
      (∀ y : E.w.W.M.F, AuxNs3846 y → aux_sym_34 F.X.aux_sym_1535 y → aux_sym_6440.AuxNs5301 (aux_sym_9505 E.w.W F.X.V) u' y) →
      -(F.σ 0 * H F.X.V) - E.g.β * (E.Z ^ k)⁻¹ / 2 ≤ E.S.b u' (E.S.aux_sym_344 F.auxDef_5833) := by
  intro k
  refine ⟨0, 0, fun E _ F _ u' hu' h_step_19063 _ h_step_47642 => ?_⟩
  have h_step_1054 : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.aux_sym_5516
  have hβ : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_nonneg E.g.fld_2271.le (inv_nonneg.2 (pow_pos h_step_1054 k).le)
  have := AuxNs832.aux_le_lem_5855 E F (fun j =>
    AuxNs832.aux_lem_17042 E F.X.aux_sym_1535 (aux_sym_4249.aux_sym_1256.aux_sym_1069.aux_sym_9113 F.X.aux_sym_4795).1 (j + 1)) u' hu' h_step_19063 h_step_47642
  linarith

end aux_sym_10207.AuxNs3964.AuxNs4305.AuxNs6305

end
