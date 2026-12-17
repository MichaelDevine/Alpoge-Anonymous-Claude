module
public import Proofs.Galois.GaloisNumberFieldNnrealEqZero5
public import Proofs.Metric.DistNnrealLe17
public import Proofs.Topology.TendstoNhdsFilterLe28
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Galois.GaloisNumberFieldDistEqZero6
import Proofs.Measure.MeasureGaloisNumberField325
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Measure.MeasureFilterDistLe16
import Proofs.Measure.MeasureIntegralFilterLe4
import Proofs.Measure.MeasureZmodFinsetIff2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem le_of_dist_nnreal_lem_8 {h : AuxStruct6 L} (hI : distDef_18 h) (p : aux_sym_360 L) {Γ h_step_34881 h_step_385 h_step_5517 h_step_2850 h_step_36710 : Type} [Fintype Γ] [AddCommGroup Γ]
    [Fintype h_step_34881] [Fintype h_step_385] [Fintype h_step_5517] [Fintype h_step_2850] [Fintype h_step_36710]
    (m : (aux_sym_1797 → Γ) → h.W.M.F) (hm : AuxStruct273 m) {s : ℝ≥0} (hle : Le m fun E => s • aux_sym_9505 h.W E)
    (hmp : ∀ E, AuxNs2909 E → AuxNs6591 h (m E)) (aux_sym_7616 : (aux_sym_1797 → Γ) → h.W.M.F) (h_step_51467 : Eqv aux_sym_7616)
    (h_step_34274 : ∀ E, AuxNs2909 E → AuxNs3846 (aux_sym_7616 E))
    (Z : aux_sym_1797 → Γ) (G : aux_sym_1797 → h_step_34881) (Y₀ : aux_sym_1797 → h_step_385) (U : aux_sym_1797 → h_step_5517) (aux_sym_3093 : aux_sym_1797 → h_step_2850) (W : aux_sym_1797 → h_step_36710)
    (h_step_42526 : AuxNs2909 (aux_sym_352 Z (aux_sym_352 G Y₀))) (hZU : AuxNs2909 (aux_sym_352 Z (aux_sym_352 U (aux_sym_352 aux_sym_3093 W)))) (h_step_55333 : auxDef_10189 U G)
    (h_step_4577 : auxDef_10189 aux_sym_3093 (aux_sym_352 G Y₀)) (hW : auxDef_10189 W (aux_sym_352 G Y₀))
    {aux_sym_1384 e₀ h_step_41388 h_step_39580 h_step_31259 : h.W.M.F} (heU : aux_sym_34 U aux_sym_1384) (he₀ : aux_sym_34 (aux_sym_352 U aux_sym_3093) e₀) (h_step_21259 : aux_sym_34 aux_sym_3093 h_step_41388)
    (h_step_52918 : aux_sym_34 (aux_sym_352 aux_sym_3093 W) h_step_39580) (h_step_35023 : aux_sym_34 G h_step_31259) (h_step_48896 : AuxNs3846 aux_sym_1384) (h_step_47883 : AuxNs3846 e₀)
    (h_step_46301 : AuxNs3846 h_step_41388) (h_step_5675 : AuxNs3846 h_step_39580) (h_step_11390 : AuxNs3846 h_step_31259)
    (κ : h_step_5517 × h_step_2850 → Γ) (κ' : h_step_34881 → Γ) (σ : auxDef_4947) (h_step_28405 : aux_decl_574 σ Z = Z) (h_step_21001 : aux_decl_574 σ U = U) (h_step_27321 : aux_decl_574 σ W = W)
    (h_step_44511 : σ • h_step_41388 = h_step_39580) {η γ₁ γ₂ o o' ϱ : ℝ}
    (hη : dist ((h.aux_sym_195 p).aux_sym_344 (aux_sym_1384 ⊞₂ h_step_41388)) ((h.aux_sym_195 p).aux_sym_344 (e₀ ⊞₂ h_step_41388)) ≤ η)
    (h_step_24658 : γ₁ ≤ aux_sym_6129 (aux_sym_7616 fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) ((e₀ ⊞₂ h_step_41388) ⊞₂ m Z))
    (ho : dist (aux_sym_7616 (aux_decl_574 σ fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) ⊞₂ aux_sym_9505 h.W W)
      (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) ⊞₂ aux_sym_9505 h.W W) ≤ o)
    (ho' : dist h_step_39580 h_step_31259 ≤ o') (h_step_49616 : ∀ B : aux_sym_788, B.Is W → -γ₂ ≤ aux_sym_6129 h_step_39580 (B.aux_sym_191 h.W))
    (h_step_2350 : aux_sym_2804 ((aux_sym_1384 ⊞₂ h_step_39580) ⊞₂ m Z) ≤ ϱ) :
    γ₁ - γ₂ - aux_sym_2804 (aux_sym_7616 fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) * (η + o') - o * ϱ ≤
      (h.aux_sym_195 p).b (aux_sym_7616 fun ω => Z ω + κ (U ω, aux_sym_3093 ω))
        ((h.aux_sym_195 p).aux_sym_344 (m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((aux_sym_1384 ⊞₂ h_step_31259) ⊞₂ s • aux_sym_9505 h.W G))) := by
  classical
  haveI : h.W.IsDense := h.aux_lem_6289
  have h_step_48896 : aux_sym_1384.aux_sym_181 = 0 := h_step_48896.aux_sym_181
  have h_step_47883 : e₀.aux_sym_181 = 0 := h_step_47883.aux_sym_181
  have h_step_46301 : h_step_41388.aux_sym_181 = 0 := h_step_46301.aux_sym_181
  have h_step_5675 : h_step_39580.aux_sym_181 = 0 := h_step_5675.aux_sym_181
  have h_step_11390 : h_step_31259.aux_sym_181 = 0 := h_step_11390.aux_sym_181
  obtain ⟨h_step_18853, h_step_44645, h_step_55282⟩ := aux_sym_3104.1 hZU
  obtain ⟨-, h_step_52789, h_step_51012⟩ := aux_sym_3104.1 h_step_42526
  obtain ⟨h_step_38913, -, -⟩ := aux_sym_3104.1 h_step_52789
  have h_step_37848 : auxDef_10189 (aux_sym_352 U aux_sym_3093) (aux_sym_352 U (aux_sym_352 aux_sym_3093 W)) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh ⊢; exact ⟨hh.1, hh.2.1⟩
  have h_step_20043 : Indep Z (aux_sym_352 U aux_sym_3093) := h_step_55282.mono (aux_sym_1069.aux_lem_22342 Z) h_step_37848
  have h_step_23663 : Indep Z G := h_step_51012.mono (aux_sym_1069.aux_lem_22342 Z) (aux_sym_1069.aux_sym_10186 G Y₀)
  obtain ⟨-, hYW, h_step_55534⟩ := aux_sym_3104.1 h_step_44645
  obtain ⟨-, -, h_step_52622⟩ := aux_sym_3104.1 hYW
  have h_step_30428 : Indep (aux_sym_352 U aux_sym_3093) W := (Indep.aux_lem_58 h_step_55534 h_step_52622).1
  have hfr : auxDef_10189 (aux_sym_352 (aux_sym_352 U aux_sym_3093) W) (aux_sym_352 U (aux_sym_352 aux_sym_3093 W)) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh ⊢; exact ⟨⟨hh.1, hh.2.1⟩, hh.2.2⟩
  have h_step_26629 : Indep Z (aux_sym_352 (aux_sym_352 U aux_sym_3093) W) := h_step_55282.mono (aux_sym_1069.aux_lem_22342 Z) hfr
  have h_step_40729 : Indep (aux_sym_352 Z (aux_sym_352 U aux_sym_3093)) W := (Indep.aux_lem_58 h_step_26629 h_step_30428).1
  obtain ⟨-, h_step_29740, -⟩ := aux_sym_3104.1 hYW
  have h_step_35240 : Indep W (aux_sym_352 Z (aux_sym_352 U aux_sym_3093)) := h_step_40729.symm
  have h_step_55675 : auxDef_10189 (aux_sym_352 U aux_sym_3093) (aux_sym_352 G Y₀) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh ⊢
    exact ⟨h_step_55333 ω ω' hh.1, h_step_4577 ω ω' (by simp [hh.1, hh.2])⟩
  let f : h_step_34881 × h_step_385 → Γ := fun c => if hc : ∃ ω, (G ω, Y₀ ω) = c then κ (U hc.choose, aux_sym_3093 hc.choose) else 0
  have hf : ∀ ω, κ (U ω, aux_sym_3093 ω) = f (G ω, Y₀ ω) := by
    intro ω
    have hc : ∃ ω', (G ω', Y₀ ω') = (G ω, Y₀ ω) := ⟨ω, rfl⟩
    dsimp only [f]
    rw [dif_pos hc]
    exact (congrArg κ (h_step_55675 _ _ hc.choose_spec)).symm
  have h_step_45126 := Indep.aux_sym_4519 h_step_18853 h_step_51012 (fun c => Equiv.addRight (f c))
  have h_step_29448 : (fun ω => Equiv.addRight (f (G ω, Y₀ ω)) (Z ω)) = (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) := by
    funext ω; simp [hf ω]
  rw [h_step_29448] at h_step_45126
  obtain ⟨h_step_45997, h_step_7611⟩ := h_step_45126
  have h_step_34443 : Indep (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) G := h_step_7611.mono (aux_sym_1069.aux_lem_22342 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) (aux_sym_1069.aux_sym_10186 G Y₀)
  have h_step_55840 := Indep.aux_sym_4519 h_step_18853 h_step_23663 (fun c => Equiv.addRight (κ' c))
  obtain ⟨h_step_43715, h_step_41262⟩ := h_step_55840
  have h_step_18367 : AuxNs3846 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) := h_step_34274 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) h_step_45997
  have hy0 : (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))).aux_sym_181 = 0 := h_step_18367.aux_sym_181
  have h_step_44705 : aux_sym_34 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) := h_step_51467.aux_sym_35 h_step_45997
  have h_step_38147 : AuxNs6591 h (m Z) := hmp Z h_step_18853
  have h_step_49270 : (m Z).aux_sym_181 = 0 := h_step_38147.aux_sym_8397
  have h_step_20282 : AuxNs3846 (m Z) := h_step_38147.aux_sym_3123
  have h_step_8079 : aux_sym_34 Z (m Z) := hm.eqv.aux_sym_35 h_step_18853
  have h_step_35875 : auxDef_10189 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) (aux_sym_352 Z (aux_sym_352 U aux_sym_3093)) := fun ω ω' hh => by
    simp only [Prod.mk.injEq] at hh; simp [hh.1, hh.2.1, hh.2.2]
  have hvol : ∀ u0 : h.W.M.F, (h.aux_sym_195 p).aux_sym_10069 ((h.aux_sym_195 p).aux_sym_344 u0) = 0 := fun u0 => ((h.aux_sym_195 p).dist_nnreal_eq_zero_lem u0 u0).2.1
  have h_step_9040 : ∀ a u0 : h.W.M.F, a.aux_sym_181 = 0 → u0.aux_sym_181 = 0 → aux_sym_6129 a u0 ≤ (h.aux_sym_195 p).b a ((h.aux_sym_195 p).aux_sym_344 u0) := fun a u0 ha hp => by
    have := ((h.aux_sym_195 p).dist_eq_zero_lem_4 a u0).1; rwa [aux_eq_lem_12444 ha, aux_eq_lem_12444 hp] at this
  have aux_sym_3668 : ∀ a b : h.W.M.F, (a ⊞₂ b).aux_sym_181 = a.aux_sym_181 + b.aux_sym_181 := fun a b => aux_sym_6440.aux_eq_lem_2289 a b
  have aux_sym_2439 : ((e₀ ⊞₂ h_step_41388) ⊞₂ m Z).aux_sym_181 = 0 := by simp only [aux_sym_3668, aux_sym_3668, h_step_47883, h_step_46301, h_step_49270, add_zero, zero_add]
  have c1 : γ₁ ≤ (h.aux_sym_195 p).b (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ((h.aux_sym_195 p).aux_sym_344 ((e₀ ⊞₂ h_step_41388) ⊞₂ m Z)) := h_step_24658.trans (h_step_9040 _ _ hy0 aux_sym_2439)
  have hp0 : (aux_sym_1384 ⊞₂ h_step_41388).aux_sym_181 = 0 := by simp only [aux_sym_3668, h_step_48896, h_step_46301, add_zero, zero_add]
  have h_step_30657 : (e₀ ⊞₂ h_step_41388).aux_sym_181 = 0 := by simp only [aux_sym_3668, h_step_47883, h_step_46301, add_zero, zero_add]
  have hpf : aux_sym_34 (aux_sym_352 U aux_sym_3093) (aux_sym_1384 ⊞₂ h_step_41388) :=
    (aux_lem_5172 _).1.box _ (heU.mono (aux_sym_1069.aux_sym_10186 U aux_sym_3093)) _ (h_step_21259.mono (aux_sym_1069.aux_sym_2975 U aux_sym_3093))
  have h_step_42647 : aux_sym_34 (aux_sym_352 U aux_sym_3093) (e₀ ⊞₂ h_step_41388) :=
    (aux_lem_5172 _).1.box _ he₀ _ (h_step_21259.mono (aux_sym_1069.aux_sym_2975 U aux_sym_3093))
  obtain ⟨aux_sym_874, hpz, h_step_3619⟩ := h_step_38147
  have aux_sym_1538 : aux_sym_3781 (h.aux_sym_195 p) (m Z) (aux_sym_1384 ⊞₂ h_step_41388) = 0 := by
    rw [← h_step_3619]; exact aux_eq_zero_lem_191 hI p h_step_20043 hpz (h_step_3619 ▸ h_step_8079) hpf hp0
  have aux_sym_5488 : aux_sym_3781 (h.aux_sym_195 p) (m Z) (e₀ ⊞₂ h_step_41388) = 0 := by
    rw [← h_step_3619]; exact aux_eq_zero_lem_191 hI p h_step_20043 hpz (h_step_3619 ▸ h_step_8079) h_step_42647 h_step_30657
  have c2 : dist ((h.aux_sym_195 p).aux_sym_344 ((aux_sym_1384 ⊞₂ h_step_41388) ⊞₂ m Z)) ((h.aux_sym_195 p).aux_sym_344 ((e₀ ⊞₂ h_step_41388) ⊞₂ m Z)) ≤ η :=
    (dist_le_lem_54 (h.aux_sym_195 p) hp0 h_step_30657 h_step_49270 aux_sym_1538 aux_sym_5488).trans hη
  have aux_sym_10146 : γ₁ - aux_sym_2804 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) * η ≤ (h.aux_sym_195 p).b (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ((h.aux_sym_195 p).aux_sym_344 ((aux_sym_1384 ⊞₂ h_step_41388) ⊞₂ m Z)) := by
    have hh := dist_le_lem_36 (h.aux_sym_195 p) hy0 (hvol ((aux_sym_1384 ⊞₂ h_step_41388) ⊞₂ m Z)) (hvol ((e₀ ⊞₂ h_step_41388) ⊞₂ m Z))
    have hn : 0 ≤ aux_sym_2804 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) := aux_sym_6881 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)))
    have := mul_le_mul_of_nonneg_left c2 hn
    linarith [abs_le.1 hh]
  obtain ⟨B, h_step_41714, h_step_43842⟩ := h_step_29740.aux_lem_17258 h_step_35240
  have h_step_18438 : B.top h.W = aux_sym_9505 h.W W := aux_sym_788.Is.top (W := h.W) h_step_41714
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (B.top h.W) (B.aux_sym_191 h.W) := aux_sym_788.aux_sym_2786 (W := h.W) B
  have hsum : B.top h.W ⊞₂ B.aux_sym_191 h.W = 0 := h_step_19063
  have hsum' : B.aux_sym_191 h.W ⊞₂ B.top h.W = 0 := by rw [aux_sym_7494]; exact hsum
  have h_step_8461 : AuxNs6591 h (B.top h.W) := h_step_18438 ▸ aux_lem_23461 h_step_41714.aux_decl_367
  have h_step_5044 : AuxNs6591 h (B.aux_sym_191 h.W) := aux_lem_8548 B
  have h_step_473 : (B.top h.W).aux_sym_181 = 0 := h_step_8461.aux_sym_8397
  have h_step_17697 : (B.aux_sym_191 h.W).aux_sym_181 = 0 := h_step_5044.aux_sym_8397
  have h_step_13446 := aux_sym_788.aux_sym_3123 (W := h.W) B
  have hon := aux_sym_788.aux_lem_7423 (W := h.W) B
  have hoff : ∀ u0 : h.W.M.F, aux_sym_34 (aux_sym_352 Z (aux_sym_352 U aux_sym_3093)) u0 → B.aux_sym_10349 h.W u0 := fun u0 hp => aux_sym_34.aux_sym_90 (W := h.W) hp h_step_43842
  have h_step_5338 : B.aux_sym_10349 h.W (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) := hoff (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) (h_step_44705.mono h_step_35875)
  have hyk := aux_eq_zero_lem_1848 h_step_19063 ⟨h_step_13446.1, hon.1⟩ ⟨h_step_13446.2, hon.2⟩ h_step_5338
  set pt := (aux_sym_1384 ⊞₂ h_step_41388) ⊞₂ m Z with h_step_23029
  have h_step_34896 : aux_sym_34 (aux_sym_352 Z (aux_sym_352 U aux_sym_3093)) pt :=
    (aux_lem_5172 _).1.box _ (hpf.mono (aux_sym_1069.aux_sym_2975 Z (aux_sym_352 U aux_sym_3093))) _
      (h_step_8079.mono (aux_sym_1069.aux_sym_10186 Z (aux_sym_352 U aux_sym_3093)))
  have h_step_37209 : pt.aux_sym_181 = 0 := by simp only [h_step_23029, aux_sym_3668, h_step_48896, h_step_46301, h_step_49270, add_zero, zero_add]
  have h_step_33577 := aux_eq_zero_lem_1848 h_step_19063 ⟨h_step_13446.1, hon.1⟩ ⟨h_step_13446.2, hon.2⟩ (hoff pt h_step_34896)
  have d1 : (h.aux_sym_195 p).b (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ((h.aux_sym_195 p).aux_sym_344 pt) + (h.aux_sym_195 p).b (B.top h.W) ((h.aux_sym_195 p).aux_sym_344 pt) ≤ (h.aux_sym_195 p).b ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W) ((h.aux_sym_195 p).aux_sym_344 pt) :=
    aux_lem_17363 (h.aux_sym_195 p) hy0 h_step_473 h_step_17697 hsum (h_step_8461.dist_eq_of_nnreal_lem_6 hI p h_step_5044)
      (by rw [aux_sym_876, hyk.2.1, aux_sym_876, hyk.2.2]; ring) (hvol pt)
  have d2 : 0 ≤ (h.aux_sym_195 p).b (B.top h.W) ((h.aux_sym_195 p).aux_sym_344 pt) := by
    have := h_step_9040 _ _ h_step_473 h_step_37209; rwa [h_step_33577.2.1] at this
  have aux_sym_10046 : γ₁ - aux_sym_2804 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) * η ≤ (h.aux_sym_195 p).b ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W) ((h.aux_sym_195 p).aux_sym_344 pt) := by linarith
  set aux_sym_2431 := (aux_sym_1384 ⊞₂ h_step_39580) ⊞₂ m Z with h_step_21950
  have h_step_17473 : σ • pt = aux_sym_2431 := by
    rw [h_step_23029, h_step_21950, aux_sym_5795, aux_sym_5795, heU σ h_step_21001, h_step_44511, h_step_8079 σ h_step_28405]
  have h_step_10138 : σ • ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W) = aux_sym_7616 (aux_decl_574 σ (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W := by
    rw [aux_sym_5795, h_step_51467 σ (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) h_step_45997, h_step_18438, aux_sym_7913 (W := h.W) σ h_step_41714.aux_decl_367, h_step_27321]
  have aux_sym_4544 : γ₁ - aux_sym_2804 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) * η ≤ (h.aux_sym_195 p).b (aux_sym_7616 (aux_decl_574 σ (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W) ((h.aux_sym_195 p).aux_sym_344 aux_sym_2431) := by
    have h1 := MeasureGaloisNs222.aux_sym_3378 h p σ pt
    have h2 := MeasureGaloisNs222.aux_sym_1591 h p σ ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W) ((h.aux_sym_195 p).aux_sym_344 pt)
    rw [← AuxStruct53.aux_eq_lem_22] at h1
    rw [← AuxStruct53.aux_eq_lem_22, ← h1] at h2
    rw [h_step_17473] at h2
    rw [h_step_10138] at h2
    rw [h2]; exact aux_sym_10046
  have h_step_28424 : aux_sym_2431.aux_sym_181 = 0 := by simp only [h_step_21950, aux_sym_3668, aux_sym_3668, h_step_48896, h_step_5675, h_step_49270, add_zero, zero_add]
  have h_step_18089 : (aux_sym_7616 (aux_decl_574 σ (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)))).aux_sym_181 = 0 := (h_step_34274 _ (h_step_45997.aux_decl_574 σ)).aux_sym_181
  have aux_sym_6327 : γ₁ - aux_sym_2804 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) * η - o * ϱ ≤ (h.aux_sym_195 p).b ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W) ((h.aux_sym_195 p).aux_sym_344 aux_sym_2431) := by
    have hh := dist_le_lem_61 (h.aux_sym_195 p) (y := aux_sym_7616 (aux_decl_574 σ (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W) (y' := (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W) (by simp only [aux_sym_3668, h_step_18089, h_step_473, add_zero, zero_add]) (by simp only [aux_sym_3668, hy0, h_step_473, add_zero, zero_add]) (hvol aux_sym_2431)
    have hd : dist ((h.aux_sym_195 p).aux_sym_344 aux_sym_2431) AuxNs423.o = aux_sym_2804 aux_sym_2431 := by rw [(h.aux_sym_195 p).dist_eq_lem_21, aux_eq_lem_12444 h_step_28424]
    have h_step_6475 : 0 ≤ o := dist_nonneg.trans ho
    have hdist : dist (aux_sym_7616 (aux_decl_574 σ (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W) ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W) ≤ o := by rw [h_step_18438]; exact ho
    have := mul_le_mul hdist (hd ▸ h_step_2350) dist_nonneg h_step_6475
    linarith [abs_le.1 hh]
  have aux_sym_5649 : aux_sym_10020.aux_sym_5591 (B.top h.W) (B.aux_sym_191 h.W) (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) := (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 h_step_19063).1 (aux_sym_788.aux_lem_1993 (W := h.W) h_step_5338)
  have h_step_12140 : aux_sym_10020.aux_sym_5591 (B.top h.W) (B.aux_sym_191 h.W) ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W) := aux_sym_10020.aux_sym_5591.box hsum aux_sym_5649 (aux_sym_10020.aux_lem_7677 hsum)
  have hkx := (aux_sym_6440.aux_sym_9799.aux_sym_6701 h_step_19063 ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W)).1 ((aux_sym_6440.aux_sym_9799.aux_iff_lem_232 h_step_19063).2 h_step_12140)
  have g1 : (h.aux_sym_195 p).b ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W) ((h.aux_sym_195 p).aux_sym_344 aux_sym_2431) + (h.aux_sym_195 p).b (B.aux_sym_191 h.W) ((h.aux_sym_195 p).aux_sym_344 aux_sym_2431) ≤ (h.aux_sym_195 p).b (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ((h.aux_sym_195 p).aux_sym_344 aux_sym_2431) := by
    have hh := aux_lem_17363 (h.aux_sym_195 p) (x := (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top h.W) (by simp only [aux_sym_3668, hy0, h_step_473, add_zero, zero_add]) h_step_17697 h_step_473 hsum' (h_step_5044.dist_eq_of_nnreal_lem_6 hI p h_step_8461)
      (by linarith) (hvol aux_sym_2431)
    rwa [aux_sym_10020.aux_sym_5591.aux_lem_114 hsum aux_sym_5649] at hh
  have h_step_55066 : ∀ u0 : h.W.M.F, aux_sym_34 U u0 → aux_sym_34 (aux_sym_352 Z (aux_sym_352 U aux_sym_3093)) u0 := fun u0 hp =>
    hp.mono (fun ω ω' hh => aux_sym_1069.aux_sym_10186 U aux_sym_3093 ω ω' (aux_sym_1069.aux_sym_2975 Z (aux_sym_352 U aux_sym_3093) ω ω' hh))
  have h_step_30725 := aux_eq_zero_lem_1848 h_step_19063 ⟨h_step_13446.1, hon.1⟩ ⟨h_step_13446.2, hon.2⟩ (hoff aux_sym_1384 (h_step_55066 aux_sym_1384 heU))
  have aux_sym_9143 := aux_eq_zero_lem_1848 h_step_19063 ⟨h_step_13446.1, hon.1⟩ ⟨h_step_13446.2, hon.2⟩
    (hoff (m Z) (h_step_8079.mono (aux_sym_1069.aux_sym_10186 Z (aux_sym_352 U aux_sym_3093))))
  have g2 : -γ₂ ≤ (h.aux_sym_195 p).b (B.aux_sym_191 h.W) ((h.aux_sym_195 p).aux_sym_344 aux_sym_2431) := by
    have h1 := h_step_9040 _ _ h_step_17697 h_step_28424
    have h2 := aux_lem_27896 (B.aux_sym_191 h.W) (aux_sym_1384 ⊞₂ h_step_39580) (m Z)
    have h3 := aux_lem_27896 (B.aux_sym_191 h.W) aux_sym_1384 h_step_39580
    have h4 := h_step_49616 B h_step_41714
    rw [aux_sym_876] at h4
    rw [h_step_30725.2.2] at h3; rw [aux_sym_9143.2.2] at h2
    linarith
  have aux_sym_6317 : γ₁ - γ₂ - aux_sym_2804 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) * η - o * ϱ ≤ (h.aux_sym_195 p).b (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ((h.aux_sym_195 p).aux_sym_344 aux_sym_2431) := by linarith
  set h_step_10409 := (aux_sym_1384 ⊞₂ h_step_31259) ⊞₂ m Z with h_step_44095
  have h_step_28974 : h_step_10409.aux_sym_181 = 0 := by simp only [h_step_44095, aux_sym_3668, aux_sym_3668, h_step_48896, h_step_11390, h_step_49270, add_zero, zero_add]
  have aux_sym_4986 : γ₁ - γ₂ - aux_sym_2804 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) * (η + o') - o * ϱ ≤ (h.aux_sym_195 p).b (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ((h.aux_sym_195 p).aux_sym_344 h_step_10409) := by
    have hh := dist_le_lem_36 (h.aux_sym_195 p) hy0 (hvol aux_sym_2431) (hvol h_step_10409)
    have hν : dist ((h.aux_sym_195 p).aux_sym_344 aux_sym_2431) ((h.aux_sym_195 p).aux_sym_344 h_step_10409) ≤ dist aux_sym_2431 h_step_10409 := by
      have := ((h.aux_sym_195 p).dist_nnreal_eq_zero_lem aux_sym_2431 h_step_10409).1; rwa [aux_eq_lem_12444 h_step_28424, aux_eq_lem_12444 h_step_28974] at this
    have hd : dist aux_sym_2431 h_step_10409 ≤ o' := by
      have h1 := dist_lem_19 (aux_sym_1384 ⊞₂ h_step_39580) (m Z) (aux_sym_1384 ⊞₂ h_step_31259) (m Z)
      have h2 := dist_lem_19 aux_sym_1384 h_step_39580 aux_sym_1384 h_step_31259
      simp only [dist_self] at h1 h2
      linarith
    have := mul_le_mul_of_nonneg_left (hν.trans hd) (aux_sym_6881 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))))
    linarith [abs_le.1 hh]
  obtain ⟨B', h_step_13824, h_step_12329⟩ := h_step_38913.aux_lem_17258 h_step_23663.symm
  have h_step_19809 : B'.top h.W = aux_sym_9505 h.W G := aux_sym_788.Is.top (W := h.W) h_step_13824
  have h_step_768 : aux_sym_6440.aux_sym_9799 (B'.top h.W) (B'.aux_sym_191 h.W) := aux_sym_788.aux_sym_2786 (W := h.W) B'
  have h_step_10244 : s • B'.top h.W ⊞₂ s • B'.aux_sym_191 h.W = 0 := aux_sym_10020.aux_lem_20007 h_step_768 s
  have h_step_36531 : AuxNs6591 h (B'.top h.W) := h_step_19809 ▸ aux_lem_23461 h_step_13824.aux_decl_367
  have h_step_3542 : AuxNs6591 h (B'.aux_sym_191 h.W) := aux_lem_8548 B'
  have ha : aux_sym_34 G (aux_sym_1384 ⊞₂ h_step_31259) := (aux_lem_5172 _).1.box _ (heU.mono h_step_55333) _ h_step_35023
  have hpa : aux_sym_10020.aux_sym_5591 (B'.top h.W) (B'.aux_sym_191 h.W) (aux_sym_1384 ⊞₂ h_step_31259) :=
    (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 h_step_768).1 (aux_sym_788.aux_lem_21342 (W := h.W) (aux_sym_34.on ha (le_of_eq (Eq.symm h_step_13824))))
  have aux_sym_6094 : aux_sym_10020.aux_sym_5591 (B'.top h.W) (B'.aux_sym_191 h.W) (m Z) :=
    (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 h_step_768).1 (aux_sym_788.aux_lem_1993 (W := h.W) (aux_sym_34.aux_sym_90 (W := h.W) h_step_8079 h_step_12329))
  have h_step_17755 := (aux_sym_6440.aux_sym_9799.aux_sym_6701 h_step_768 h_step_10409).1 ((aux_sym_6440.aux_sym_9799.aux_iff_lem_232 h_step_768).2 (aux_sym_10020.aux_sym_5591.box h_step_768 hpa aux_sym_6094))
  have h_step_45986 := aux_lem_12011 (h.aux_sym_195 p) h_step_28974 (by rw [aux_sym_6440.aux_sym_1080, h_step_36531.aux_sym_8397, mul_zero])
    (by rw [aux_sym_6440.aux_sym_1080, h_step_3542.aux_sym_8397, mul_zero]) hy0 h_step_10244
    ((h_step_36531.smul s).dist_eq_of_nnreal_lem_6 hI p (h_step_3542.smul s))
    (by rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, ← mul_add, h_step_17755, mul_zero])
  have h_step_44231 : aux_sym_6129 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) (s • B'.top h.W) = 0 := by
    rw [eq_of_nnreal_lem_359, h_step_19809, aux_eq_zero_lem_338 h_step_34443 h_step_18367 h_step_44705 (aux_sym_9660 (W := h.W) h_step_13824.aux_decl_367), mul_zero]
  have hc : aux_sym_34 G (s • aux_sym_9505 h.W G) := (aux_lem_5172 _).1.smul s _ (aux_sym_9660 (W := h.W) h_step_13824.aux_decl_367)
  have h_step_45081 : AuxNs2909 (fun ω => Z ω + κ' (G ω)) := h_step_43715
  have h_step_2662 : Indep (fun ω => Z ω + κ' (G ω)) G := h_step_41262
  have h_step_8810 : (m fun ω => Z ω + κ' (G ω)).aux_sym_181 = 0 := (hmp _ h_step_45081).aux_sym_8397
  have e1 : h_step_10409 ⊞₂ s • aux_sym_9505 h.W G = m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((aux_sym_1384 ⊞₂ h_step_31259) ⊞₂ s • aux_sym_9505 h.W G) := by
    have n1 := (dist_eq_lem_62 h_step_23663 h_step_20282 h_step_8079 ha hc).2
    have aux_sym_6544 := (dist_eq_lem_62 h_step_23663 h_step_20282 h_step_8079 hc ha).2
    have aux_sym_1186 := (dist_eq_lem_62 h_step_2662 (hmp _ h_step_45081).aux_sym_3123 (hm.eqv.aux_sym_35 h_step_45081) hc ha).2
    have aux_sym_9071 := eq_of_nnreal_lem_301 hm.eqv hle h_step_18853 h_step_23663 κ'
    rw [h_step_44095, aux_sym_7494 (aux_sym_1384 ⊞₂ h_step_31259) (m Z), ← n1, aux_sym_7494 (aux_sym_1384 ⊞₂ h_step_31259), aux_sym_6544, ← aux_sym_9071, ← aux_sym_1186]
  rw [h_step_19809, e1] at h_step_45986
  rw [h_step_19809] at h_step_44231
  linarith

end aux_sym_9833.Field.AuxNs305
