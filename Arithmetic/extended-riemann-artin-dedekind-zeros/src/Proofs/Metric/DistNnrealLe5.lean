module

public import Proofs.General.NnrealEqZero2
public import Proofs.Metric.DistNnrealLe6
public import Proofs.Topology.TendstoNhdsFilterLe27
public import Proofs.Measure.MeasureFilterDist28
public import Proofs.Metric.DistNnrealEqZero2
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureFilterDistEq13
import Proofs.Measure.MeasureFilterDistLe16
import Proofs.Measure.MeasureIntegralFilterLe4
import Proofs.Measure.MeasureZmodFinsetIff2

@[expose] public section

noncomputable section
open scoped NNReal
namespace aux_sym_9833
open aux_sym_4249 aux_sym_10020 aux_sym_4249.aux_sym_1256

variable {A : aux_sym_279}

theorem le_of_dist_nnreal_lem_8 (hI : distDef_18 A) (ℓ : Nat.Primes) {Γ h_step_34881 h_step_385 h_step_5517 h_step_2850 h_step_36710 : Type} [Fintype Γ] [AddCommGroup Γ]
    [Fintype h_step_34881] [Fintype h_step_385] [Fintype h_step_5517] [Fintype h_step_2850] [Fintype h_step_36710]
    (m : (aux_sym_1797 → Γ) → A.M.F) (hm : AuxStruct273 m) {s : ℝ≥0} (hle : Le m fun E => s • aux_sym_9505 A.toAuxStruct53 E)
    (hmp : ∀ E, AuxNs2909 E → AuxNs6591 A (m E)) (aux_sym_7616 : (aux_sym_1797 → Γ) → A.M.F) (h_step_51467 : Eqv aux_sym_7616)
    (h_step_34274 : ∀ E, AuxNs2909 E → (aux_sym_7616 E).aux_sym_181 = 0)
    (Z : aux_sym_1797 → Γ) (G : aux_sym_1797 → h_step_34881) (Y₀ : aux_sym_1797 → h_step_385) (U : aux_sym_1797 → h_step_5517) (aux_sym_3093 : aux_sym_1797 → h_step_2850) (W : aux_sym_1797 → h_step_36710)
    (h_step_42526 : AuxNs2909 (aux_sym_352 Z (aux_sym_352 G Y₀))) (hZU : AuxNs2909 (aux_sym_352 Z (aux_sym_352 U (aux_sym_352 aux_sym_3093 W)))) (h_step_55333 : auxDef_10189 U G)
    (h_step_4577 : auxDef_10189 aux_sym_3093 (aux_sym_352 G Y₀)) (hW : auxDef_10189 W (aux_sym_352 G Y₀))
    {aux_sym_1384 e₀ h_step_41388 h_step_39580 h_step_31259 : A.M.F} (heU : aux_sym_34 U aux_sym_1384) (he₀ : aux_sym_34 (aux_sym_352 U aux_sym_3093) e₀) (h_step_21259 : aux_sym_34 aux_sym_3093 h_step_41388)
    (h_step_52918 : aux_sym_34 (aux_sym_352 aux_sym_3093 W) h_step_39580) (h_step_35023 : aux_sym_34 G h_step_31259) (h_step_48896 : aux_sym_1384.aux_sym_181 = 0) (h_step_47883 : e₀.aux_sym_181 = 0)
    (h_step_46301 : h_step_41388.aux_sym_181 = 0) (h_step_5675 : h_step_39580.aux_sym_181 = 0) (h_step_11390 : h_step_31259.aux_sym_181 = 0)
    (κ : h_step_5517 × h_step_2850 → Γ) (κ' : h_step_34881 → Γ) (σ : auxDef_4947) (h_step_28405 : aux_decl_574 σ Z = Z) (h_step_21001 : aux_decl_574 σ U = U) (h_step_27321 : aux_decl_574 σ W = W)
    (h_step_44511 : σ • h_step_41388 = h_step_39580) {η γ₁ γ₂ o o' ϱ : ℝ}
    (hη : dist ((A.pl ℓ).aux_sym_344 (aux_sym_1384 ⊞₂ h_step_41388)) ((A.pl ℓ).aux_sym_344 (e₀ ⊞₂ h_step_41388)) ≤ η)
    (h_step_24658 : γ₁ ≤ aux_sym_6129 (aux_sym_7616 fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) ((e₀ ⊞₂ h_step_41388) ⊞₂ m Z))
    (ho : dist (aux_sym_7616 (aux_decl_574 σ fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) ⊞₂ aux_sym_9505 A.toAuxStruct53 W)
      (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) ⊞₂ aux_sym_9505 A.toAuxStruct53 W) ≤ o)
    (ho' : dist h_step_39580 h_step_31259 ≤ o') (h_step_49616 : ∀ B : aux_sym_788, B.Is W → -γ₂ ≤ aux_sym_6129 h_step_39580 (B.aux_sym_191 A.toAuxStruct53))
    (h_step_2350 : aux_sym_2804 ((aux_sym_1384 ⊞₂ h_step_39580) ⊞₂ m Z) ≤ ϱ) :
    γ₁ - γ₂ - aux_sym_2804 (aux_sym_7616 fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) * (η + o') - o * ϱ ≤
      (A.pl ℓ).b (aux_sym_7616 fun ω => Z ω + κ (U ω, aux_sym_3093 ω))
        ((A.pl ℓ).aux_sym_344 (m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((aux_sym_1384 ⊞₂ h_step_31259) ⊞₂ s • aux_sym_9505 A.toAuxStruct53 G))) := by
  classical
  obtain ⟨h_step_18853, h_step_44645, h_step_55282⟩ := aux_sym_3104.1 hZU
  obtain ⟨-, h_step_52789, h_step_51012⟩ := aux_sym_3104.1 h_step_42526
  obtain ⟨h_step_38913, -, -⟩ := aux_sym_3104.1 h_step_52789
  have h_step_37848 : auxDef_10189 (aux_sym_352 U aux_sym_3093) (aux_sym_352 U (aux_sym_352 aux_sym_3093 W)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨h.1, h.2.1⟩
  have h_step_20043 : Indep Z (aux_sym_352 U aux_sym_3093) := h_step_55282.mono (aux_sym_1069.aux_lem_22342 Z) h_step_37848
  have h_step_23663 : Indep Z G := h_step_51012.mono (aux_sym_1069.aux_lem_22342 Z) (aux_sym_1069.aux_sym_10186 G Y₀)
  obtain ⟨-, hYW, h_step_55534⟩ := aux_sym_3104.1 h_step_44645
  obtain ⟨-, -, h_step_52622⟩ := aux_sym_3104.1 hYW
  have h_step_30428 : Indep (aux_sym_352 U aux_sym_3093) W := (Indep.aux_lem_58 h_step_55534 h_step_52622).1
  have hfr : auxDef_10189 (aux_sym_352 (aux_sym_352 U aux_sym_3093) W) (aux_sym_352 U (aux_sym_352 aux_sym_3093 W)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢; exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
  have h_step_26629 : Indep Z (aux_sym_352 (aux_sym_352 U aux_sym_3093) W) := h_step_55282.mono (aux_sym_1069.aux_lem_22342 Z) hfr
  have h_step_40729 : Indep (aux_sym_352 Z (aux_sym_352 U aux_sym_3093)) W := (Indep.aux_lem_58 h_step_26629 h_step_30428).1
  obtain ⟨-, h_step_29740, -⟩ := aux_sym_3104.1 hYW
  have h_step_35240 : Indep W (aux_sym_352 Z (aux_sym_352 U aux_sym_3093)) := h_step_40729.symm
  have h_step_55675 : auxDef_10189 (aux_sym_352 U aux_sym_3093) (aux_sym_352 G Y₀) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨h_step_55333 ω ω' h.1, h_step_4577 ω ω' (by simp [h.1, h.2])⟩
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
  have hy0 : (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))).aux_sym_181 = 0 := h_step_34274 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) h_step_45997
  have h_step_44705 : aux_sym_34 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) := h_step_51467.aux_sym_35 h_step_45997
  have h_step_38147 : AuxNs6591 A (m Z) := hmp Z h_step_18853
  have h_step_49270 : (m Z).aux_sym_181 = 0 := h_step_38147.aux_sym_8397
  have h_step_8079 : aux_sym_34 Z (m Z) := hm.eqv.aux_sym_35 h_step_18853
  have h_step_35875 : auxDef_10189 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) (aux_sym_352 Z (aux_sym_352 U aux_sym_3093)) := fun ω ω' h => by
    simp only [Prod.mk.injEq] at h; simp [h.1, h.2.1, h.2.2]
  have hvol : ∀ p : A.M.F, (A.pl ℓ).aux_sym_10069 ((A.pl ℓ).aux_sym_344 p) = 0 := fun p => ((A.pl ℓ).dist_nnreal_eq_zero_lem p p).2.1
  have h_step_9040 : ∀ a p : A.M.F, a.aux_sym_181 = 0 → p.aux_sym_181 = 0 → aux_sym_6129 a p ≤ (A.pl ℓ).b a ((A.pl ℓ).aux_sym_344 p) := fun a p ha hp => by
    have := ((A.pl ℓ).dist_eq_zero_lem_4 a p).1; rwa [aux_eq_lem_12444 ha, aux_eq_lem_12444 hp] at this
  have aux_sym_3668 : ∀ a b : A.M.F, (a ⊞₂ b).aux_sym_181 = a.aux_sym_181 + b.aux_sym_181 := fun a b => aux_sym_6440.aux_eq_lem_2289 a b
  have aux_sym_2439 : ((e₀ ⊞₂ h_step_41388) ⊞₂ m Z).aux_sym_181 = 0 := by simp only [aux_sym_3668, aux_sym_3668, h_step_47883, h_step_46301, h_step_49270, add_zero, zero_add]
  have c1 : γ₁ ≤ (A.pl ℓ).b (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ((A.pl ℓ).aux_sym_344 ((e₀ ⊞₂ h_step_41388) ⊞₂ m Z)) := h_step_24658.trans (h_step_9040 _ _ hy0 aux_sym_2439)
  have hp0 : (aux_sym_1384 ⊞₂ h_step_41388).aux_sym_181 = 0 := by simp only [aux_sym_3668, h_step_48896, h_step_46301, add_zero, zero_add]
  have h_step_30657 : (e₀ ⊞₂ h_step_41388).aux_sym_181 = 0 := by simp only [aux_sym_3668, h_step_47883, h_step_46301, add_zero, zero_add]
  have hpf : aux_sym_34 (aux_sym_352 U aux_sym_3093) (aux_sym_1384 ⊞₂ h_step_41388) :=
    (aux_lem_5172 _).1.box _ (heU.mono (aux_sym_1069.aux_sym_10186 U aux_sym_3093)) _ (h_step_21259.mono (aux_sym_1069.aux_sym_2975 U aux_sym_3093))
  have h_step_42647 : aux_sym_34 (aux_sym_352 U aux_sym_3093) (e₀ ⊞₂ h_step_41388) :=
    (aux_lem_5172 _).1.box _ he₀ _ (h_step_21259.mono (aux_sym_1069.aux_sym_2975 U aux_sym_3093))
  obtain ⟨aux_sym_874, hpz, h_step_3619⟩ := h_step_38147
  have aux_sym_1538 : aux_sym_3781 (A.pl ℓ) (m Z) (aux_sym_1384 ⊞₂ h_step_41388) = 0 := by
    rw [← h_step_3619]; exact aux_eq_zero_lem_191 hI ℓ h_step_20043 hpz (h_step_3619 ▸ h_step_8079) hpf hp0
  have aux_sym_5488 : aux_sym_3781 (A.pl ℓ) (m Z) (e₀ ⊞₂ h_step_41388) = 0 := by
    rw [← h_step_3619]; exact aux_eq_zero_lem_191 hI ℓ h_step_20043 hpz (h_step_3619 ▸ h_step_8079) h_step_42647 h_step_30657
  have c2 : dist ((A.pl ℓ).aux_sym_344 ((aux_sym_1384 ⊞₂ h_step_41388) ⊞₂ m Z)) ((A.pl ℓ).aux_sym_344 ((e₀ ⊞₂ h_step_41388) ⊞₂ m Z)) ≤ η :=
    (dist_le_lem_54 (A.pl ℓ) hp0 h_step_30657 h_step_49270 aux_sym_1538 aux_sym_5488).trans hη
  have aux_sym_10146 : γ₁ - aux_sym_2804 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) * η ≤ (A.pl ℓ).b (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ((A.pl ℓ).aux_sym_344 ((aux_sym_1384 ⊞₂ h_step_41388) ⊞₂ m Z)) := by
    have h := dist_le_lem_36 (A.pl ℓ) hy0 (hvol ((aux_sym_1384 ⊞₂ h_step_41388) ⊞₂ m Z)) (hvol ((e₀ ⊞₂ h_step_41388) ⊞₂ m Z))
    have hn : 0 ≤ aux_sym_2804 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) := aux_sym_6881 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)))
    have := mul_le_mul_of_nonneg_left c2 hn
    linarith [abs_le.1 h]
  obtain ⟨B, h_step_41714, h_step_43842⟩ := h_step_29740.aux_lem_17258 h_step_35240
  have h_step_18438 : B.top A.toAuxStruct53 = aux_sym_9505 A.toAuxStruct53 W := aux_sym_788.Is.top (W := A.toAuxStruct53) h_step_41714
  have h_step_19063 : aux_sym_6440.aux_sym_9799 (B.top A.toAuxStruct53) (B.aux_sym_191 A.toAuxStruct53) := aux_sym_788.aux_sym_2786 (W := A.toAuxStruct53) B
  have hsum : B.top A.toAuxStruct53 ⊞₂ B.aux_sym_191 A.toAuxStruct53 = 0 := h_step_19063
  have hsum' : B.aux_sym_191 A.toAuxStruct53 ⊞₂ B.top A.toAuxStruct53 = 0 := by rw [aux_sym_7494]; exact hsum
  have h_step_8461 : AuxNs6591 A (B.top A.toAuxStruct53) := h_step_18438 ▸ aux_lem_23461 h_step_41714.aux_decl_367
  have h_step_5044 : AuxNs6591 A (B.aux_sym_191 A.toAuxStruct53) := aux_lem_8548 B
  have h_step_473 : (B.top A.toAuxStruct53).aux_sym_181 = 0 := h_step_8461.aux_sym_8397
  have h_step_17697 : (B.aux_sym_191 A.toAuxStruct53).aux_sym_181 = 0 := h_step_5044.aux_sym_8397
  have h_step_13446 := aux_sym_788.aux_sym_3123 (W := A.toAuxStruct53) B
  have hon := aux_sym_788.aux_lem_7423 (W := A.toAuxStruct53) B
  have hoff : ∀ p : A.M.F, aux_sym_34 (aux_sym_352 Z (aux_sym_352 U aux_sym_3093)) p → B.aux_sym_10349 A.toAuxStruct53 p := fun p hp => aux_sym_34.aux_sym_90 (W := A.toAuxStruct53) hp h_step_43842
  have h_step_5338 : B.aux_sym_10349 A.toAuxStruct53 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) := hoff (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) (h_step_44705.mono h_step_35875)
  have hyk := aux_eq_zero_lem_1848 h_step_19063 ⟨h_step_13446.1, hon.1⟩ ⟨h_step_13446.2, hon.2⟩ h_step_5338
  set pt := (aux_sym_1384 ⊞₂ h_step_41388) ⊞₂ m Z with h_step_23029
  have h_step_34896 : aux_sym_34 (aux_sym_352 Z (aux_sym_352 U aux_sym_3093)) pt :=
    (aux_lem_5172 _).1.box _ (hpf.mono (aux_sym_1069.aux_sym_2975 Z (aux_sym_352 U aux_sym_3093))) _
      (h_step_8079.mono (aux_sym_1069.aux_sym_10186 Z (aux_sym_352 U aux_sym_3093)))
  have h_step_37209 : pt.aux_sym_181 = 0 := by simp only [h_step_23029, aux_sym_3668, h_step_48896, h_step_46301, h_step_49270, add_zero, zero_add]
  have h_step_33577 := aux_eq_zero_lem_1848 h_step_19063 ⟨h_step_13446.1, hon.1⟩ ⟨h_step_13446.2, hon.2⟩ (hoff pt h_step_34896)
  have d1 : (A.pl ℓ).b (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ((A.pl ℓ).aux_sym_344 pt) + (A.pl ℓ).b (B.top A.toAuxStruct53) ((A.pl ℓ).aux_sym_344 pt) ≤ (A.pl ℓ).b ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53) ((A.pl ℓ).aux_sym_344 pt) :=
    aux_lem_17363 (A.pl ℓ) hy0 h_step_473 h_step_17697 hsum (h_step_8461.dist_eq_of_nnreal_lem_6 hI ℓ h_step_5044)
      (by rw [aux_sym_876, hyk.2.1, aux_sym_876, hyk.2.2]; ring) (hvol pt)
  have d2 : 0 ≤ (A.pl ℓ).b (B.top A.toAuxStruct53) ((A.pl ℓ).aux_sym_344 pt) := by
    have := h_step_9040 _ _ h_step_473 h_step_37209; rwa [h_step_33577.2.1] at this
  have aux_sym_10046 : γ₁ - aux_sym_2804 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) * η ≤ (A.pl ℓ).b ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53) ((A.pl ℓ).aux_sym_344 pt) := by linarith
  set aux_sym_2431 := (aux_sym_1384 ⊞₂ h_step_39580) ⊞₂ m Z with h_step_21950
  have h_step_17473 : σ • pt = aux_sym_2431 := by
    rw [h_step_23029, h_step_21950, aux_sym_5795, aux_sym_5795, heU σ h_step_21001, h_step_44511, h_step_8079 σ h_step_28405]
  have h_step_10138 : σ • ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53) = aux_sym_7616 (aux_decl_574 σ (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53 := by
    rw [aux_sym_5795, h_step_51467 σ (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)) h_step_45997, h_step_18438, aux_sym_7913 (W := A.toAuxStruct53) σ h_step_41714.aux_decl_367, h_step_27321]
  have aux_sym_4544 : γ₁ - aux_sym_2804 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) * η ≤ (A.pl ℓ).b (aux_sym_7616 (aux_decl_574 σ (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53) ((A.pl ℓ).aux_sym_344 aux_sym_2431) := by
    have h := A.aux_eq_lem_8588 ℓ σ pt ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53) ((A.pl ℓ).aux_sym_344 pt)
    rw [← AuxStruct53.aux_eq_lem_22, ← AuxStruct53.aux_eq_lem_22, h_step_17473, h_step_10138] at h
    rw [h.1, h.2]; exact aux_sym_10046
  have h_step_28424 : aux_sym_2431.aux_sym_181 = 0 := by simp only [h_step_21950, aux_sym_3668, aux_sym_3668, h_step_48896, h_step_5675, h_step_49270, add_zero, zero_add]
  have h_step_18089 : (aux_sym_7616 (aux_decl_574 σ (fun ω => Z ω + κ (U ω, aux_sym_3093 ω)))).aux_sym_181 = 0 := h_step_34274 _ (h_step_45997.aux_decl_574 σ)
  have aux_sym_6327 : γ₁ - aux_sym_2804 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) * η - o * ϱ ≤ (A.pl ℓ).b ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53) ((A.pl ℓ).aux_sym_344 aux_sym_2431) := by
    have h := dist_le_lem_61 (A.pl ℓ) (y := aux_sym_7616 (aux_decl_574 σ (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53) (y' := (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53) (by simp only [aux_sym_3668, h_step_18089, h_step_473, add_zero, zero_add]) (by simp only [aux_sym_3668, hy0, h_step_473, add_zero, zero_add]) (hvol aux_sym_2431)
    have hd : dist ((A.pl ℓ).aux_sym_344 aux_sym_2431) AuxNs423.o = aux_sym_2804 aux_sym_2431 := by rw [(A.pl ℓ).dist_eq_lem_21, aux_eq_lem_12444 h_step_28424]
    have h_step_6475 : 0 ≤ o := dist_nonneg.trans ho
    have hdist : dist (aux_sym_7616 (aux_decl_574 σ (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53) ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53) ≤ o := by rw [h_step_18438]; exact ho
    have := mul_le_mul hdist (hd ▸ h_step_2350) dist_nonneg h_step_6475
    linarith [abs_le.1 h]
  have aux_sym_5649 : aux_sym_10020.aux_sym_5591 (B.top A.toAuxStruct53) (B.aux_sym_191 A.toAuxStruct53) (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) := (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 h_step_19063).1 (aux_sym_788.aux_lem_1993 (W := A.toAuxStruct53) h_step_5338)
  have h_step_12140 : aux_sym_10020.aux_sym_5591 (B.top A.toAuxStruct53) (B.aux_sym_191 A.toAuxStruct53) ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53) := aux_sym_10020.aux_sym_5591.box hsum aux_sym_5649 (aux_sym_10020.aux_lem_7677 hsum)
  have hkx := (aux_sym_6440.aux_sym_9799.aux_sym_6701 h_step_19063 ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53)).1 ((aux_sym_6440.aux_sym_9799.aux_iff_lem_232 h_step_19063).2 h_step_12140)
  have g1 : (A.pl ℓ).b ((aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53) ((A.pl ℓ).aux_sym_344 aux_sym_2431) + (A.pl ℓ).b (B.aux_sym_191 A.toAuxStruct53) ((A.pl ℓ).aux_sym_344 aux_sym_2431) ≤ (A.pl ℓ).b (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ((A.pl ℓ).aux_sym_344 aux_sym_2431) := by
    have h := aux_lem_17363 (A.pl ℓ) (x := (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ⊞₂ B.top A.toAuxStruct53) (by simp only [aux_sym_3668, hy0, h_step_473, add_zero, zero_add]) h_step_17697 h_step_473 hsum' (h_step_5044.dist_eq_of_nnreal_lem_6 hI ℓ h_step_8461)
      (by linarith) (hvol aux_sym_2431)
    rwa [aux_sym_10020.aux_sym_5591.aux_lem_114 hsum aux_sym_5649] at h
  have h_step_55066 : ∀ p : A.M.F, aux_sym_34 U p → aux_sym_34 (aux_sym_352 Z (aux_sym_352 U aux_sym_3093)) p := fun p hp =>
    hp.mono (fun ω ω' h => aux_sym_1069.aux_sym_10186 U aux_sym_3093 ω ω' (aux_sym_1069.aux_sym_2975 Z (aux_sym_352 U aux_sym_3093) ω ω' h))
  have h_step_30725 := aux_eq_zero_lem_1848 h_step_19063 ⟨h_step_13446.1, hon.1⟩ ⟨h_step_13446.2, hon.2⟩ (hoff aux_sym_1384 (h_step_55066 aux_sym_1384 heU))
  have aux_sym_9143 := aux_eq_zero_lem_1848 h_step_19063 ⟨h_step_13446.1, hon.1⟩ ⟨h_step_13446.2, hon.2⟩
    (hoff (m Z) (h_step_8079.mono (aux_sym_1069.aux_sym_10186 Z (aux_sym_352 U aux_sym_3093))))
  have g2 : -γ₂ ≤ (A.pl ℓ).b (B.aux_sym_191 A.toAuxStruct53) ((A.pl ℓ).aux_sym_344 aux_sym_2431) := by
    have h1 := h_step_9040 _ _ h_step_17697 h_step_28424
    have h2 := aux_lem_27896 (B.aux_sym_191 A.toAuxStruct53) (aux_sym_1384 ⊞₂ h_step_39580) (m Z)
    have h3 := aux_lem_27896 (B.aux_sym_191 A.toAuxStruct53) aux_sym_1384 h_step_39580
    have h4 := h_step_49616 B h_step_41714
    rw [aux_sym_876] at h4
    rw [h_step_30725.2.2] at h3; rw [aux_sym_9143.2.2] at h2
    linarith
  have aux_sym_6317 : γ₁ - γ₂ - aux_sym_2804 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) * η - o * ϱ ≤ (A.pl ℓ).b (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ((A.pl ℓ).aux_sym_344 aux_sym_2431) := by linarith
  set h_step_10409 := (aux_sym_1384 ⊞₂ h_step_31259) ⊞₂ m Z with h_step_44095
  have h_step_28974 : h_step_10409.aux_sym_181 = 0 := by simp only [h_step_44095, aux_sym_3668, aux_sym_3668, h_step_48896, h_step_11390, h_step_49270, add_zero, zero_add]
  have aux_sym_4986 : γ₁ - γ₂ - aux_sym_2804 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) * (η + o') - o * ϱ ≤ (A.pl ℓ).b (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) ((A.pl ℓ).aux_sym_344 h_step_10409) := by
    have h := dist_le_lem_36 (A.pl ℓ) hy0 (hvol aux_sym_2431) (hvol h_step_10409)
    have hν : dist ((A.pl ℓ).aux_sym_344 aux_sym_2431) ((A.pl ℓ).aux_sym_344 h_step_10409) ≤ dist aux_sym_2431 h_step_10409 := by
      have := ((A.pl ℓ).dist_nnreal_eq_zero_lem aux_sym_2431 h_step_10409).1; rwa [aux_eq_lem_12444 h_step_28424, aux_eq_lem_12444 h_step_28974] at this
    have hd : dist aux_sym_2431 h_step_10409 ≤ o' := by
      have h1 := dist_lem_19 (aux_sym_1384 ⊞₂ h_step_39580) (m Z) (aux_sym_1384 ⊞₂ h_step_31259) (m Z)
      have h2 := dist_lem_19 aux_sym_1384 h_step_39580 aux_sym_1384 h_step_31259
      simp only [dist_self] at h1 h2
      linarith
    have := mul_le_mul_of_nonneg_left (hν.trans hd) (aux_sym_6881 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))))
    linarith [abs_le.1 h]
  obtain ⟨B', h_step_13824, h_step_12329⟩ := h_step_38913.aux_lem_17258 h_step_23663.symm
  have h_step_19809 : B'.top A.toAuxStruct53 = aux_sym_9505 A.toAuxStruct53 G := aux_sym_788.Is.top (W := A.toAuxStruct53) h_step_13824
  have h_step_768 : aux_sym_6440.aux_sym_9799 (B'.top A.toAuxStruct53) (B'.aux_sym_191 A.toAuxStruct53) := aux_sym_788.aux_sym_2786 (W := A.toAuxStruct53) B'
  have h_step_10244 : s • B'.top A.toAuxStruct53 ⊞₂ s • B'.aux_sym_191 A.toAuxStruct53 = 0 := aux_sym_10020.aux_lem_20007 h_step_768 s
  have h_step_36531 : AuxNs6591 A (B'.top A.toAuxStruct53) := h_step_19809 ▸ aux_lem_23461 h_step_13824.aux_decl_367
  have h_step_3542 : AuxNs6591 A (B'.aux_sym_191 A.toAuxStruct53) := aux_lem_8548 B'
  have ha : aux_sym_34 G (aux_sym_1384 ⊞₂ h_step_31259) := (aux_lem_5172 _).1.box _ (heU.mono h_step_55333) _ h_step_35023
  have hpa : aux_sym_10020.aux_sym_5591 (B'.top A.toAuxStruct53) (B'.aux_sym_191 A.toAuxStruct53) (aux_sym_1384 ⊞₂ h_step_31259) :=
    (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 h_step_768).1 (aux_sym_788.aux_lem_21342 (W := A.toAuxStruct53) (aux_sym_34.on ha (le_of_eq (Eq.symm h_step_13824))))
  have aux_sym_6094 : aux_sym_10020.aux_sym_5591 (B'.top A.toAuxStruct53) (B'.aux_sym_191 A.toAuxStruct53) (m Z) :=
    (aux_sym_6440.aux_sym_9799.aux_iff_lem_232 h_step_768).1 (aux_sym_788.aux_lem_1993 (W := A.toAuxStruct53) (aux_sym_34.aux_sym_90 (W := A.toAuxStruct53) h_step_8079 h_step_12329))
  have h_step_17755 := (aux_sym_6440.aux_sym_9799.aux_sym_6701 h_step_768 h_step_10409).1 ((aux_sym_6440.aux_sym_9799.aux_iff_lem_232 h_step_768).2 (aux_sym_10020.aux_sym_5591.box h_step_768 hpa aux_sym_6094))
  have h_step_45986 := aux_lem_12011 (A.pl ℓ) h_step_28974 (by rw [aux_sym_6440.aux_sym_1080, h_step_36531.aux_sym_8397, mul_zero])
    (by rw [aux_sym_6440.aux_sym_1080, h_step_3542.aux_sym_8397, mul_zero]) hy0 h_step_10244
    ((h_step_36531.smul s).dist_eq_of_nnreal_lem_6 hI ℓ (h_step_3542.smul s))
    (by rw [eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, ← mul_add, h_step_17755, mul_zero])
  have h_step_44231 : aux_sym_6129 (aux_sym_7616 (fun ω => Z ω + κ (U ω, aux_sym_3093 ω))) (s • B'.top A.toAuxStruct53) = 0 := by
    rw [eq_of_nnreal_lem_359, h_step_19809, aux_eq_zero_lem_338 h_step_34443 (aux_lem_17726 hy0) h_step_44705 (aux_sym_9660 (W := A.toAuxStruct53) h_step_13824.aux_decl_367), mul_zero]
  have hc : aux_sym_34 G (s • aux_sym_9505 A.toAuxStruct53 G) := (aux_lem_5172 _).1.smul s _ (aux_sym_9660 (W := A.toAuxStruct53) h_step_13824.aux_decl_367)
  have h_step_45081 : AuxNs2909 (fun ω => Z ω + κ' (G ω)) := h_step_43715
  have h_step_2662 : Indep (fun ω => Z ω + κ' (G ω)) G := h_step_41262
  have h_step_20282 : AuxNs3846 (m Z) := aux_lem_17726 h_step_49270
  have h_step_8810 : (m fun ω => Z ω + κ' (G ω)).aux_sym_181 = 0 := (hmp _ h_step_45081).aux_sym_8397
  have e1 : h_step_10409 ⊞₂ s • aux_sym_9505 A.toAuxStruct53 G = m (fun ω => Z ω + κ' (G ω)) ⊞₂ ((aux_sym_1384 ⊞₂ h_step_31259) ⊞₂ s • aux_sym_9505 A.toAuxStruct53 G) := by
    have n1 := (dist_eq_lem_62 h_step_23663 h_step_20282 h_step_8079 ha hc).2
    have aux_sym_6544 := (dist_eq_lem_62 h_step_23663 h_step_20282 h_step_8079 hc ha).2
    have aux_sym_1186 := (dist_eq_lem_62 h_step_2662 (aux_lem_17726 h_step_8810) (hm.eqv.aux_sym_35 h_step_45081) hc ha).2
    have aux_sym_9071 := eq_of_nnreal_lem_301 hm.eqv hle h_step_18853 h_step_23663 κ'
    rw [h_step_44095, aux_sym_7494 (aux_sym_1384 ⊞₂ h_step_31259) (m Z), ← n1, aux_sym_7494 (aux_sym_1384 ⊞₂ h_step_31259), aux_sym_6544, ← aux_sym_9071, ← aux_sym_1186]
  rw [h_step_19809, e1] at h_step_45986
  rw [h_step_19809] at h_step_44231
  linarith

end aux_sym_9833
