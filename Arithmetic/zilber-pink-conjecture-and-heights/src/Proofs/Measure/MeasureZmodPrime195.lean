module
public import Proofs.Measure.MeasureZmodPrime172
import Proofs.Measure.MeasureZmodPrime193
import Proofs.Measure.MeasurableMeasureIntegralEqZero7
import Proofs.Measure.MeasureFilterDistEqZero3
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Metric.DistNnrealFinsetEq10
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasureLinIndepZmodEq3
import Proofs.Measure.MeasureFilterDistLe15
import Proofs.Measure.MeasurePrimeFilterLe15
import Proofs.Measure.MeasureIntegralFilterLe4
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Finset.SubgroupFinsetIff

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (aux_sym_9860 : aux_sym_4249.AuxNs4096.aux_sym_10109 D) {n : ℕ}
variable {σ : Type} [Fintype σ] [DecidableEq σ]

theorem of_nnreal_lem_472 {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (θ : ℝ≥0) : AuxNs5949 n fun i μ => min (a i μ) θ := by
  refine ⟨fun m => (ha.1 m).min measurable_const, ⟨θ, fun m μ => min_le_right _ _⟩,
    fun m μ => min_le_min_right θ (ha.2.2.1 m μ), fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem of_nnreal_lem_365 {a : ℕ → ℝ → ℝ≥0} (ha : AuxNs5949 n a) (θ : ℝ≥0) : AuxNs5949 n fun i μ => a i μ - θ := by
  obtain ⟨B, hB⟩ := ha.2.1
  refine ⟨fun m => (ha.1 m).sub measurable_const, ⟨B, fun m μ => tsub_le_self.trans (hB m μ)⟩,
    fun m μ => tsub_le_tsub_right (ha.2.2.1 m μ) θ, fun m hm => ?_⟩
  funext μ
  simp [ha.2.2.2 m hm]

theorem dist_le_lem_246 {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X] (x x' y : X) :
    dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by
  simpa using dist_lem_19 x y x' y

theorem of_finset_lem_389 {J J' : Finset aux_sym_247} (hd : Disjoint J J') {z : W.M.F} (hz : AuxNs6681 J' z) :
    aux_sym_6440.AuxNs5301 (aux_sym_9505 W (aux_sym_9859 J)) (finsetDef_215 W J) z := by
  have htop : AuxNs6681 J (aux_sym_9505 W (aux_sym_9859 J)) := aux_sym_34.aux_sym_7447 (aux_sym_9660 (aux_sym_1069.of_finset_lem_390 J)) (aux_sym_1069.of_finset_lem_354 J)
  have hneg : AuxNs3846 (finsetDef_215 W J) := aux_lem_3602 (of_finset_lem_193 J)
  refine ((of_finset_lem_244 J).aux_sym_6701 z).2 ?_
  rw [aux_sym_876 z, aux_sym_876 z, eq_zero_of_finset_lem_24 hd (aux_lem_13361 (aux_sym_1069.of_finset_lem_390 J)) htop hz, eq_zero_of_finset_lem_24 hd hneg (DistNnrealNs3.of_finset_lem_296 J) hz]
  simp

theorem eq_of_nnreal_finset_lem_10 {I I' : Finset aux_sym_247} (hd : Disjoint I I') {x y : W.M.F} (hx : AuxNs6681 I x)
    (hy : AuxNs6681 I' y) (θ T : ℝ≥0) :
    (((x ⊞₂ T • aux_sym_9505 W (aux_sym_9859 I)) ⊞₂ (y ⊞₂ θ • aux_sym_9505 W (aux_sym_9859 I'))) ⊞₂ T • finsetDef_215 W I) ⊞₂ θ • finsetDef_215 W I' = x ⊞₂ y := by
  have h_step_32622 : AuxNs6681 I' (aux_sym_9505 W (aux_sym_9859 I')) := aux_sym_34.aux_sym_7447 (aux_sym_9660 (aux_sym_1069.of_finset_lem_390 I')) (aux_sym_1069.of_finset_lem_354 I')
  have hu : AuxNs6681 I' (y ⊞₂ θ • aux_sym_9505 W (aux_sym_9859 I')) :=
    (of_finset_lem_31 I').1.box _ hy _ ((of_finset_lem_31 I').1.smul θ _ h_step_32622)
  have ho := (of_finset_lem_244 (W := W) I).smul T
  have ho' := (of_finset_lem_244 (W := W) I').smul θ
  have aux_sym_4128 : aux_sym_6440.AuxNs5301 (T • aux_sym_9505 W (aux_sym_9859 I)) (T • finsetDef_215 W I) x := (of_finset_lem_244 I).of_nnreal_lem_149 (AuxNs6681.aux_sym_10934 hx) T
  have aux_sym_5271 : aux_sym_6440.AuxNs5301 (T • aux_sym_9505 W (aux_sym_9859 I)) (T • finsetDef_215 W I) (y ⊞₂ θ • aux_sym_9505 W (aux_sym_9859 I')) :=
    (of_finset_lem_244 I).of_nnreal_lem_149 (of_finset_lem_389 hd hu) T
  have h_step_43245 : aux_sym_6440.AuxNs5301 (θ • aux_sym_9505 W (aux_sym_9859 I')) (θ • finsetDef_215 W I') x :=
    (of_finset_lem_244 I').of_nnreal_lem_149 (of_finset_lem_389 hd.symm hx) θ
  have ky' : aux_sym_6440.AuxNs5301 (θ • aux_sym_9505 W (aux_sym_9859 I')) (θ • finsetDef_215 W I') y := (of_finset_lem_244 I').of_nnreal_lem_149 (AuxNs6681.aux_sym_10934 hy) θ
  have h1 : (x ⊞₂ T • aux_sym_9505 W (aux_sym_9859 I)) ⊞₂ (y ⊞₂ θ • aux_sym_9505 W (aux_sym_9859 I')) =
      (x ⊞₂ (y ⊞₂ θ • aux_sym_9505 W (aux_sym_9859 I'))) ⊞₂ T • aux_sym_9505 W (aux_sym_9859 I) := by
    rw [aux_sym_7494 (x ⊞₂ _) _, ← ho.aux_eq_lem_3409 aux_sym_5271 aux_sym_4128, aux_sym_7494 _ x]
  rw [h1, ho.aux_eq_lem_8972 (ho.aux_lem_29127 aux_sym_4128 aux_sym_5271), ← ho'.aux_eq_lem_3409 h_step_43245 ky', ho'.aux_eq_lem_8972 (ho'.aux_lem_29127 h_step_43245 ky')]


theorem of_zmod_nnreal_lem_38 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AuxNs5949 n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, A α 0 μ ≤ T) {Θ aux_sym_2771 : Type} [Fintype Θ] [Fintype aux_sym_2771]
    {F F' : aux_sym_1797 → σ → ZMod (p ^ n)} {Q : aux_sym_1797 → Θ} {Q' : aux_sym_1797 → aux_sym_2771} (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 F Q) (aux_sym_352 F' Q'))) :
    (Cone.aux_decl_413 aux_sym_9860 n A (fun o => F o + F' o) ⊞₂ θ • aux_sym_9505 W (aux_sym_352 F' Q')) ⊞₂ T • aux_sym_9505 W (aux_sym_352 F Q) =
      (Cone.aux_decl_413 aux_sym_9860 n (fun α i μ => min (A α i μ) θ) F ⊞₂ T • aux_sym_9505 W (aux_sym_352 F Q)) ⊞₂
        (Cone.aux_decl_413 aux_sym_9860 n (fun α i μ => A α i μ - θ) F' ⊞₂ θ • aux_sym_9505 W (aux_sym_352 F' Q')) := by
  have h_step_7463 : AuxNs2909 (aux_sym_352 F Q) := hU.aux_decl_90
  have h_step_18449 : AuxNs2909 (aux_sym_352 F' Q') := hU.snd
  have hF : AuxNs2909 F := h_step_7463.aux_decl_90
  have hF' : AuxNs2909 F' := h_step_18449.aux_decl_90
  have hQ : AuxNs2909 Q := h_step_7463.snd
  have hQ' : AuxNs2909 Q' := h_step_18449.snd
  have hP : AuxNs2909 (aux_sym_352 (aux_sym_352 F F') (aux_sym_352 Q Q')) := by
    have := aux_sym_1069.aux_lem_17925 hU (Equiv.prodProdProdComm _ _ _ _)
    exact this
  have h_step_29833 : AuxNs2909 (aux_sym_352 F F') := hP.aux_decl_90
  have h_step_3395 : Indep Q (aux_sym_352 (aux_sym_352 F F') Q') := by
    have := aux_sym_1069.aux_lem_17925 hU
      { toFun := fun x => (x.1.2, ((x.1.1, x.2.1), x.2.2))
        invFun := fun y => ((y.2.1.1, y.1), (y.2.1.2, y.2.2))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    exact AuxNs2909.aux_lem_150 this
  have h_step_35447 : Indep Q' (aux_sym_352 F F') := by
    have := aux_sym_1069.aux_lem_17925 hU
      { toFun := fun x => (x.2.2, ((x.1.1, x.2.1), x.1.2))
        invFun := fun y => ((y.2.1.1, y.2.2), (y.2.1.2, y.1))
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h3 : Indep Q' (aux_sym_352 (aux_sym_352 F F') Q) := AuxNs2909.aux_lem_150 this
    exact h3.mono (fun _ _ h => h) (fun _ _ h => congrArg Prod.fst h)
  have h_step_5271 : auxDef_10189 F (aux_sym_352 F F') := fun _ _ h => congrArg Prod.fst h
  have h_step_41885 : auxDef_10189 F' (aux_sym_352 F F') := fun _ _ h => congrArg Prod.snd h
  have h_step_27488 : auxDef_10189 (aux_sym_352 F F') (aux_sym_352 (aux_sym_352 F F') Q') := fun _ _ h => congrArg Prod.fst h
  have h_step_32921 : auxDef_10189 Q' (aux_sym_352 (aux_sym_352 F F') Q') := fun _ _ h => congrArg Prod.snd h
  have hsum : auxDef_10189 (fun o => F o + F' o) (aux_sym_352 F F') := fun ω ω' h => by
    simp only [aux_sym_352, Prod.mk.injEq] at h
    simp only [h.1, h.2]
  rw [(aux_sym_9780 (AuxNs2909.aux_lem_150 h_step_7463)).1, (aux_sym_9780 (AuxNs2909.aux_lem_150 h_step_18449)).1, aux_sym_7451, aux_sym_7451]
  have h_step_47731 : ∀ α, AuxNs5949 n (fun i μ => min (A α i μ) θ) := fun α => of_nnreal_lem_472 (hA α) θ
  have h_step_20999 : ∀ α, AuxNs5949 n (fun i μ => A α i μ - θ) := fun α => of_nnreal_lem_365 (hA α) θ
  have h_step_35699 := Cone.of_zmod_nnreal_lem_44 aux_sym_9860 hA hT h_step_29833 (θ := θ)
  set m := Cone.aux_decl_413 aux_sym_9860 n A (fun o => F o + F' o) with hm
  set c := Cone.aux_decl_413 aux_sym_9860 n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.aux_decl_413 aux_sym_9860 n (fun α i μ => A α i μ - θ) F' with hl
  have aux_sym_4243 : aux_sym_34 (aux_sym_352 F F') m := (Cone.aux_lem_11205 aux_sym_9860 hA (AuxNs5947.aux_lem_3356 h_step_29833)).mono hsum
  have aux_sym_3081 : aux_sym_34 (aux_sym_352 F F') c := (Cone.aux_lem_11205 aux_sym_9860 h_step_47731 hF).mono h_step_5271
  have fl : aux_sym_34 (aux_sym_352 F F') l := (Cone.aux_lem_11205 aux_sym_9860 h_step_20999 hF').mono h_step_41885
  have h_step_7817 : aux_sym_34 (aux_sym_352 F F') (T • aux_sym_9505 W F) := (AuxNs1721.of_nnreal_lem_478 (aux_sym_9660 hF.1) T).mono h_step_5271
  have h_step_47713 : aux_sym_34 (aux_sym_352 F F') (θ • aux_sym_9505 W F') := (AuxNs1721.of_nnreal_lem_478 (aux_sym_9660 hF'.1) θ).mono h_step_41885
  have aux_sym_2268 : AuxNs3846 (T • aux_sym_9505 W Q) := (aux_lem_13361 hQ.1).smul T
  have nb : AuxNs3846 (θ • aux_sym_9505 W Q') := (aux_lem_13361 hQ'.1).smul θ
  have fa : aux_sym_34 Q (T • aux_sym_9505 W Q) := AuxNs1721.of_nnreal_lem_478 (aux_sym_9660 hQ.1) T
  have fb : aux_sym_34 Q' (θ • aux_sym_9505 W Q') := AuxNs1721.of_nnreal_lem_478 (aux_sym_9660 hQ'.1) θ
  have up : ∀ {x : W.M.F}, aux_sym_34 (aux_sym_352 F F') x → aux_sym_34 (aux_sym_352 (aux_sym_352 F F') Q') x := fun h => h.mono h_step_27488
  have h_step_20534 : aux_sym_34 (aux_sym_352 (aux_sym_352 F F') Q') (θ • aux_sym_9505 W Q') := fb.mono h_step_32921
  have L1 : m ⊞₂ (θ • aux_sym_9505 W F' ⊞₂ θ • aux_sym_9505 W Q') = θ • aux_sym_9505 W Q' ⊞₂ (m ⊞₂ θ • aux_sym_9505 W F') := by
    rw [aux_sym_7494 (θ • aux_sym_9505 W F') (θ • aux_sym_9505 W Q')]
    exact (AuxNs1721.aux_eq_lem_14527 h_step_35447 nb fb aux_sym_4243 h_step_47713).symm
  have L2 : (θ • aux_sym_9505 W Q' ⊞₂ (m ⊞₂ θ • aux_sym_9505 W F')) ⊞₂ (T • aux_sym_9505 W F ⊞₂ T • aux_sym_9505 W Q) =
      T • aux_sym_9505 W Q ⊞₂ ((θ • aux_sym_9505 W Q' ⊞₂ (m ⊞₂ θ • aux_sym_9505 W F')) ⊞₂ T • aux_sym_9505 W F) := by
    rw [aux_sym_7494 (T • aux_sym_9505 W F) (T • aux_sym_9505 W Q)]
    exact (AuxNs1721.aux_eq_lem_14527 h_step_3395 aux_sym_2268 fa
      (AuxNs1721.aux_sym_459 h_step_20534 (up (AuxNs1721.aux_sym_459 aux_sym_4243 h_step_47713))) (up h_step_7817)).symm
  have aux_sym_6390 : (θ • aux_sym_9505 W Q' ⊞₂ (m ⊞₂ θ • aux_sym_9505 W F')) ⊞₂ T • aux_sym_9505 W F =
      θ • aux_sym_9505 W Q' ⊞₂ ((m ⊞₂ θ • aux_sym_9505 W F') ⊞₂ T • aux_sym_9505 W F) :=
    ((dist_eq_lem_62 h_step_35447 nb fb (AuxNs1721.aux_sym_459 aux_sym_4243 h_step_47713) h_step_7817).2).symm
  have aux_sym_6736 : c ⊞₂ (T • aux_sym_9505 W F ⊞₂ T • aux_sym_9505 W Q) = T • aux_sym_9505 W Q ⊞₂ (c ⊞₂ T • aux_sym_9505 W F) := by
    rw [aux_sym_7494 (T • aux_sym_9505 W F) (T • aux_sym_9505 W Q)]
    exact (AuxNs1721.aux_eq_lem_14527 h_step_3395 aux_sym_2268 fa (up aux_sym_3081) (up h_step_7817)).symm
  have aux_sym_7689 : l ⊞₂ (θ • aux_sym_9505 W F' ⊞₂ θ • aux_sym_9505 W Q') = θ • aux_sym_9505 W Q' ⊞₂ (l ⊞₂ θ • aux_sym_9505 W F') := by
    rw [aux_sym_7494 (θ • aux_sym_9505 W F') (θ • aux_sym_9505 W Q')]
    exact (AuxNs1721.aux_eq_lem_14527 h_step_35447 nb fb fl h_step_47713).symm
  have aux_sym_4211 : (T • aux_sym_9505 W Q ⊞₂ (c ⊞₂ T • aux_sym_9505 W F)) ⊞₂ (θ • aux_sym_9505 W Q' ⊞₂ (l ⊞₂ θ • aux_sym_9505 W F')) =
      T • aux_sym_9505 W Q ⊞₂ ((c ⊞₂ T • aux_sym_9505 W F) ⊞₂ (θ • aux_sym_9505 W Q' ⊞₂ (l ⊞₂ θ • aux_sym_9505 W F'))) :=
    ((dist_eq_lem_62 h_step_3395 aux_sym_2268 fa (up (AuxNs1721.aux_sym_459 aux_sym_3081 h_step_7817))
      (AuxNs1721.aux_sym_459 h_step_20534 (up (AuxNs1721.aux_sym_459 fl h_step_47713)))).2).symm
  have aux_sym_9861 : (c ⊞₂ T • aux_sym_9505 W F) ⊞₂ (θ • aux_sym_9505 W Q' ⊞₂ (l ⊞₂ θ • aux_sym_9505 W F')) =
      θ • aux_sym_9505 W Q' ⊞₂ ((c ⊞₂ T • aux_sym_9505 W F) ⊞₂ (l ⊞₂ θ • aux_sym_9505 W F')) :=
    (AuxNs1721.aux_eq_lem_14527 h_step_35447 nb fb (AuxNs1721.aux_sym_459 aux_sym_3081 h_step_7817) (AuxNs1721.aux_sym_459 fl h_step_47713)).symm
  rw [L1, L2, aux_sym_6390, aux_sym_6736, aux_sym_7689, aux_sym_4211, aux_sym_9861, h_step_35699]


theorem dist_le_of_zmod_nnreal_lem_8 {A : σ → ℕ → ℝ → ℝ≥0} (hA : ∀ α, AuxNs5949 n (A α)) {θ T : ℝ≥0}
    (hT : ∀ α, ∀ μ ∈ aux_sym_4249.AuxNs4096.aux_decl_165 p, A α 0 μ ≤ T) {I I' : Finset aux_sym_247} (hd : Disjoint I I') {Γ Γ' : Type}
    {Z : aux_sym_1797 → Γ} {X' : aux_sym_1797 → Γ'} (aux_sym_5944 : auxDef_10189 Z (aux_sym_9859 I)) (hZ' : auxDef_10189 (aux_sym_9859 I) Z) (hX : auxDef_10189 X' (aux_sym_9859 I'))
    (hX' : auxDef_10189 (aux_sym_9859 I') X') {Θ aux_sym_2771 : Type} [Fintype Θ] [Fintype aux_sym_2771] {F F' : aux_sym_1797 → σ → ZMod (p ^ n)}
    {Q : aux_sym_1797 → Θ} {Q' : aux_sym_1797 → aux_sym_2771} (hU : AuxNs2909 (aux_sym_352 (aux_sym_352 F Q) (aux_sym_352 F' Q'))) {η₁ η₂ : ℝ}
    (h₁ : dist (aux_sym_9505 W Z) (aux_sym_9505 W (aux_sym_352 F Q)) ≤ η₁) (h₁' : dist (aux_sym_9505 W X') (aux_sym_9505 W (aux_sym_352 F' Q')) ≤ η₁)
    (h₂ : dist (Cone.aux_decl_413 aux_sym_9860 n (fun α i μ => min (A α i μ) θ) F)
      (aux_decl_921 Z (Cone.aux_decl_413 aux_sym_9860 n (fun α i μ => min (A α i μ) θ) F)) ≤ η₂)
    (h₂' : dist (Cone.aux_decl_413 aux_sym_9860 n (fun α i μ => A α i μ - θ) F')
      (aux_decl_921 X' (Cone.aux_decl_413 aux_sym_9860 n (fun α i μ => A α i μ - θ) F')) ≤ η₂) :
    dist ((((Cone.aux_decl_413 aux_sym_9860 n A (fun o => F o + F' o) ⊞₂ θ • aux_sym_9505 W X') ⊞₂ T • aux_sym_9505 W Z) ⊞₂ T • finsetDef_215 W I) ⊞₂
        θ • finsetDef_215 W I')
      (Cone.aux_decl_413 aux_sym_9860 n (fun α i μ => min (A α i μ) θ) F ⊞₂ Cone.aux_decl_413 aux_sym_9860 n (fun α i μ => A α i μ - θ) F') ≤
      (2 * θ + 2 * T) * η₁ + 4 * η₂ := by
  have h_step_35699 := of_zmod_nnreal_lem_38 aux_sym_9860 hA hT hU (θ := θ)
  set m := Cone.aux_decl_413 aux_sym_9860 n A (fun o => F o + F' o) with hm
  set c := Cone.aux_decl_413 aux_sym_9860 n (fun α i μ => min (A α i μ) θ) F with hc
  set l := Cone.aux_decl_413 aux_sym_9860 n (fun α i μ => A α i μ - θ) F' with hl
  have h_step_10056 : aux_sym_9505 W Z = aux_sym_9505 W (aux_sym_9859 I) := aux_eq_lem_12077 aux_sym_5944 hZ'
  have h_step_35875 : aux_sym_9505 W X' = aux_sym_9505 W (aux_sym_9859 I') := aux_eq_lem_12077 hX hX'
  have hpc : AuxNs6681 I (aux_decl_921 Z c) :=
    aux_sym_34.aux_sym_7447 (AuxNs5947.aux_lem_12094 Z c) (AuxNs811.aux_lem_20517 aux_sym_5944 (aux_sym_1069.of_finset_lem_354 I))
  have aux_sym_7039 : AuxNs6681 I' (aux_decl_921 X' l) :=
    aux_sym_34.aux_sym_7447 (AuxNs5947.aux_lem_12094 X' l) (AuxNs811.aux_lem_20517 hX (aux_sym_1069.of_finset_lem_354 I'))
  have h_step_36715 := eq_of_nnreal_finset_lem_10 hd hpc aux_sym_7039 θ T
  rw [← h_step_10056, ← h_step_35875] at h_step_36715
  have hθ : (0 : ℝ) ≤ θ := θ.2
  have aux_sym_4786 : (0 : ℝ) ≤ T := T.2
  have d1 : dist ((((m ⊞₂ θ • aux_sym_9505 W X') ⊞₂ T • aux_sym_9505 W Z) ⊞₂ T • finsetDef_215 W I) ⊞₂ θ • finsetDef_215 W I')
      ((((m ⊞₂ θ • aux_sym_9505 W (aux_sym_352 F' Q')) ⊞₂ T • aux_sym_9505 W (aux_sym_352 F Q)) ⊞₂ T • finsetDef_215 W I) ⊞₂ θ • finsetDef_215 W I') ≤
      θ * η₁ + T * η₁ := by
    refine (dist_le_lem_246 _ _ _).trans ((dist_le_lem_246 _ _ _).trans ((dist_lem_19 _ _ _ _).trans ?_))
    refine add_le_add ((dist_lem_19 _ _ _ _).trans ?_) ?_
    · rw [dist_self, zero_add, aux_sym_10020.dist_eq_of_nnreal_lem]
      exact mul_le_mul_of_nonneg_left h₁' hθ
    · rw [aux_sym_10020.dist_eq_of_nnreal_lem]
      exact mul_le_mul_of_nonneg_left h₁ aux_sym_4786
  have d2 : dist ((((c ⊞₂ T • aux_sym_9505 W (aux_sym_352 F Q)) ⊞₂ (l ⊞₂ θ • aux_sym_9505 W (aux_sym_352 F' Q'))) ⊞₂ T • finsetDef_215 W I) ⊞₂ θ • finsetDef_215 W I')
      ((((c ⊞₂ T • aux_sym_9505 W Z) ⊞₂ (l ⊞₂ θ • aux_sym_9505 W X')) ⊞₂ T • finsetDef_215 W I) ⊞₂ θ • finsetDef_215 W I') ≤
      T * η₁ + θ * η₁ := by
    refine (dist_le_lem_246 _ _ _).trans ((dist_le_lem_246 _ _ _).trans ((dist_lem_19 _ _ _ _).trans ?_))
    refine add_le_add ((dist_lem_19 _ _ _ _).trans ?_) ((dist_lem_19 _ _ _ _).trans ?_)
    · rw [dist_self, zero_add, aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁ aux_sym_4786
    · rw [dist_self, zero_add, aux_sym_10020.dist_eq_of_nnreal_lem, dist_comm]
      exact mul_le_mul_of_nonneg_left h₁' hθ
  have d3 : dist ((((c ⊞₂ T • aux_sym_9505 W Z) ⊞₂ (l ⊞₂ θ • aux_sym_9505 W X')) ⊞₂ T • finsetDef_215 W I) ⊞₂ θ • finsetDef_215 W I')
      ((((aux_decl_921 Z c ⊞₂ T • aux_sym_9505 W Z) ⊞₂ (aux_decl_921 X' l ⊞₂ θ • aux_sym_9505 W X')) ⊞₂ T • finsetDef_215 W I) ⊞₂ θ • finsetDef_215 W I') ≤
      η₂ + η₂ := by
    refine (dist_le_lem_246 _ _ _).trans ((dist_le_lem_246 _ _ _).trans ((dist_lem_19 _ _ _ _).trans ?_))
    exact add_le_add ((dist_le_lem_246 _ _ _).trans h₂) ((dist_le_lem_246 _ _ _).trans h₂')
  have aux_sym_5663 : dist (aux_decl_921 Z c ⊞₂ aux_decl_921 X' l) (c ⊞₂ l) ≤ η₂ + η₂ := by
    refine (dist_lem_19 _ _ _ _).trans (add_le_add ?_ ?_)
    · rw [dist_comm]; exact h₂
    · rw [dist_comm]; exact h₂'
  rw [h_step_35699] at d1
  rw [h_step_36715] at d3
  have key := (dist_triangle4 _ _ _ _).trans
    (add_le_add (add_le_add d1 d2) ((dist_triangle _ _ _).trans (add_le_add d3 aux_sym_5663)))
  refine key.trans (le_of_eq ?_)
  push_cast
  ring

end aux_sym_9833
