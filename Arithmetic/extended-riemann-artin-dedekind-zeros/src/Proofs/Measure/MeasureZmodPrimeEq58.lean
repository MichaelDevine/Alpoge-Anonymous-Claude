module

public import Proofs.Measure.MeasureZmodPrime88
public import Proofs.Measure.MeasureFilterDist28
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasurableMeasureIntegral104
import Proofs.General.Nnreal45
import Proofs.Metric.DistNnrealEqZero
import Proofs.Finset.NnrealFinsetCard19
import Proofs.Measure.MeasureMatrixRingHom4
import Proofs.Measure.MeasureFilterDistExists3
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasureFinsetCard2
import Proofs.Measure.MeasurePrimeFilterEq10
import Proofs.Measure.MeasureFilterDistEq14
import Proofs.Measure.MeasureSubgroupTendstoDefs2
import Proofs.Measure.MeasureFilterContinuousEq3
import Proofs.Topology.FilterContinuousDistMem2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_305.AuxNs172
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355

section Cone
variable {X : Type*} [MetricSpace X] [aux_sym_10020 X] [AuxNs355 X]

private theorem aux_eq_lem_13754 (x : X) : aux_sym_2804 x ^ 2 = aux_sym_6129 x x := by
  unfold aux_sym_6129; rw [dist_self]; ring

private theorem aux_eq_lem_9660 (x y : X) : aux_sym_6129 x y = aux_sym_6129 y x := by
  unfold aux_sym_6129; rw [dist_comm]; ring

private theorem dist_le_lem_253 (u v w : X) : dist (u ⊞₂ w) (v ⊞₂ w) ≤ dist u v := by
  have := dist_lem_19 u w v w; rw [dist_self] at this; linarith

private theorem dist_le_lem_192 (u v w : X) : dist (w ⊞₂ u) (w ⊞₂ v) ≤ dist u v := by
  have := dist_lem_19 w u w v; rw [dist_self] at this; linarith

private theorem eq_of_nnreal_lem_349 (a : ℝ≥0) (x : X) : aux_sym_2804 (a • x) ^ 2 = (a : ℝ) ^ 2 * aux_sym_2804 x ^ 2 := by
  rw [aux_eq_lem_13754, aux_eq_lem_13754, aux_sym_3973]; ring

private theorem le_of_nnreal_lem_82 (a : ℝ≥0) (x : X) : aux_sym_2804 (a • x) ≤ a * aux_sym_2804 x := by
  have h := eq_of_nnreal_lem_349 a x
  have h1 := aux_sym_6881 (a • x)
  have h2 : 0 ≤ (a : ℝ) * aux_sym_2804 x := mul_nonneg a.2 (aux_sym_6881 x)
  nlinarith [sq_nonneg (aux_sym_2804 (a • x) - a * aux_sym_2804 x), sq_nonneg (aux_sym_2804 (a • x) + a * aux_sym_2804 x)]

private theorem dist_le_lem_134 (x y : X) : dist x y ≤ aux_sym_2804 x + aux_sym_2804 y := by
  unfold aux_sym_2804; calc dist x y ≤ dist x 0 + dist 0 y := dist_triangle _ _ _
    _ = dist x 0 + dist y 0 := by rw [dist_comm 0 y]

end Cone

section AuxNs5398
variable {K : Type} [Field K] {W : AuxStruct53 K} [W.IsDense] {Γ : Type}

private theorem aux_eq_lem_9205 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} {α β : W.M.F} (hα : aux_sym_10020.aux_sym_5591 (aux_sym_9505 W Z) (B.aux_sym_191 W) α)
    (hβ : aux_sym_10020.aux_sym_5591 (aux_sym_9505 W Z) (B.aux_sym_191 W) β) (hαβ : aux_sym_10020.aux_sym_5591 (aux_sym_9505 W Z) (B.aux_sym_191 W) (α ⊞₂ β)) :
    aux_sym_6129 (α ⊞₂ β) (aux_sym_9505 W Z) = aux_sym_6129 α (aux_sym_9505 W Z) + aux_sym_6129 β (aux_sym_9505 W Z) := by
  have h1 := aux_lem_27896 (aux_sym_9505 W Z) α β
  have h2 := aux_lem_27896 (B.aux_sym_191 W) α β
  unfold aux_sym_10020.aux_sym_5591 at hα hβ hαβ
  rw [aux_eq_lem_9660 (aux_sym_9505 W Z) α, aux_eq_lem_9660 (aux_sym_9505 W Z) β, aux_eq_lem_9660 (aux_sym_9505 W Z) (α ⊞₂ β)] at h1
  rw [aux_eq_lem_9660 (B.aux_sym_191 W) α, aux_eq_lem_9660 (B.aux_sym_191 W) β, aux_eq_lem_9660 (B.aux_sym_191 W) (α ⊞₂ β)] at h2
  linarith

private theorem of_nnreal_lem_478 {Z : aux_sym_1797 → Γ} {y : W.M.F} (hy : aux_sym_34 Z y) (t : ℝ≥0) : aux_sym_34 Z (t • y) :=
  fun g hg => by rw [smul_comm, hy g hg]

private theorem eq_of_nnreal_lem_397 {B : aux_sym_788} {Z : aux_sym_1797 → Γ} (hB : B.Is Z) (aux_sym_5944 : Loc Z) {α β : W.M.F}
    (hα : aux_sym_10020.aux_sym_5591 (aux_sym_9505 W Z) (B.aux_sym_191 W) α) (hβ : aux_sym_10020.aux_sym_5591 (aux_sym_9505 W Z) (B.aux_sym_191 W) β) (t : ℝ≥0) :
    (α ⊞₂ β) ⊞₂ t • aux_sym_9505 W Z = α ⊞₂ (β ⊞₂ t • aux_sym_9505 W Z) := by
  set F := aux_sym_9505 W Z
  have hF : aux_sym_10020.aux_sym_5591 F (B.aux_sym_191 W) F := aux_sym_305.aux_lem_27129 hB (aux_sym_9660 aux_sym_5944)
  have hαβ := aux_sym_305.aux_lem_17363 hB aux_sym_5944 hα hβ
  have h_step_1908 : aux_sym_10020.aux_sym_5591 F (B.aux_sym_191 W) (β ⊞₂ t • F) := aux_sym_305.aux_lem_17363 hB aux_sym_5944 hβ (aux_sym_305.aux_lem_27129 hB (of_nnreal_lem_478 (aux_sym_9660 aux_sym_5944) t))
  have e1 := aux_eq_lem_9205 hα hβ hαβ
  have aux_sym_7517 : aux_sym_2804 ((α ⊞₂ β) ⊞₂ t • F) ^ 2 = aux_sym_2804 α ^ 2 + aux_sym_2804 β ^ 2 + 2 * aux_sym_6129 α β + (t : ℝ) ^ 2 * aux_sym_2804 F ^ 2 +
      2 * t * (aux_sym_6129 α F + aux_sym_6129 β F) := by
    rw [aux_eq_lem_15214, aux_eq_lem_15214, eq_of_nnreal_lem_349, eq_of_nnreal_lem_359, e1]; ring
  have nR : aux_sym_2804 (α ⊞₂ (β ⊞₂ t • F)) ^ 2 = aux_sym_2804 α ^ 2 + aux_sym_2804 β ^ 2 + 2 * aux_sym_6129 α β + (t : ℝ) ^ 2 * aux_sym_2804 F ^ 2 +
      2 * t * (aux_sym_6129 α F + aux_sym_6129 β F) := by
    rw [aux_eq_lem_15214, aux_eq_lem_15214, eq_of_nnreal_lem_349, eq_of_nnreal_lem_359, aux_sym_305.eq_of_nnreal_lem_479 hB aux_sym_5944 hα hβ t]; ring
  have p1 : aux_sym_6129 ((α ⊞₂ β) ⊞₂ t • F) α = aux_sym_2804 α ^ 2 + aux_sym_6129 α β + t * aux_sym_6129 α F := by
    rw [aux_eq_lem_9660, aux_sym_305.eq_of_nnreal_lem_479 hB aux_sym_5944 hα hαβ t, AuxNs3948.aux_eq_lem_5545]
  have p2 : aux_sym_6129 ((α ⊞₂ β) ⊞₂ t • F) (β ⊞₂ t • F) =
      aux_sym_2804 β ^ 2 + aux_sym_6129 α β + t * (aux_sym_6129 α F + aux_sym_6129 β F) + t * (aux_sym_6129 β F + t * aux_sym_2804 F ^ 2) := by
    have aux_sym_6438 : aux_sym_6129 (α ⊞₂ β) β = aux_sym_2804 β ^ 2 + aux_sym_6129 α β := by
      rw [aux_eq_lem_9660, aux_sym_7494, AuxNs3948.aux_eq_lem_5545, aux_eq_lem_9660 β α]
    rw [aux_eq_lem_9660, aux_sym_305.eq_of_nnreal_lem_479 hB aux_sym_5944 h_step_1908 hαβ t, aux_eq_lem_9660 (β ⊞₂ t • F) (α ⊞₂ β), aux_sym_305.eq_of_nnreal_lem_479 hB aux_sym_5944 hαβ hβ t,
      aux_sym_6438, e1, aux_eq_lem_9660 (β ⊞₂ t • F) F, aux_sym_305.eq_of_nnreal_lem_479 hB aux_sym_5944 hF hβ t, aux_eq_lem_9660 F β, ← aux_eq_lem_13754 F]
  exact AuxNs3948.aux_eq_lem_2126 (le_of_eq (by rw [aux_sym_7517, nR])) (le_of_eq (by rw [nR, p1, p2]; ring))

end AuxNs5398

section Vars

private theorem aux_lem_15813 {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E : aux_sym_1797 → Γ} (h : AuxNs2909 E) (f : Γ → Δ) (g : Δ → Γ)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : AuxNs2909 fun ω => f (E ω) :=
  aux_sym_1069.aux_lem_17925 h ⟨f, g, hgf, hfg⟩

end Vars

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem aux_lem_32242 (g : auxDef_4947) (x : W.M.F) : aux_sym_2804 (g • x) = aux_sym_2804 x := by
  unfold aux_sym_2804
  calc dist (g • x) 0 = dist (g • x) (g • (0 : W.M.F)) := by rw [aux_sym_9332]
    _ = dist x 0 := _root_.dist_smul g x 0

theorem le_of_zmod_nnreal_lem_40 (hW : aux_sym_9833.auxDef_5356) {b : σ → ℕ → ℝ → ℝ≥0} (hb : ∀ α, aux_sym_9833.AuxNs5949 n (b α))
    {K : ℝ≥0} (h_step_44602 : ∀ α i, ∀ μ ∈ aux_decl_165 p, b α i μ ≤ K) {h : (aux_sym_1797 → σ → ZMod (p ^ n)) → W.M.F} (hh : Eqv h)
    {δ : ℝ} (hδ : 0 ≤ δ) (hl₁ : distDef_23 δ (aux_sym_9833.Cone.aux_decl_413 S n b) h) (hl₂ : distDef_23 δ h fun E => K • aux_sym_9505 W E)
    (h₀ : ∀ E : aux_sym_1797 → σ → ZMod (p ^ n), AuxNs2909 E → aux_sym_2804 (aux_sym_10645 (h E)) ≤ δ)
    {E : aux_sym_1797 → σ → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    aux_sym_2804 (h E) ^ 2 - aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n b E) (h E) ≤
      K * (aux_sym_6129 (h E) (aux_sym_9505 W E) - aux_sym_6129 (aux_sym_9833.Cone.aux_decl_413 S n b E) (aux_sym_9505 W E)) +
        9 * δ * (K * aux_sym_2804 (aux_sym_9505 W E) + aux_sym_2804 (h E) + aux_sym_2804 (aux_sym_9833.Cone.aux_decl_413 S n b E) + δ) := by
  set q := aux_sym_9833.Cone.aux_decl_413 S n b
  have hq : AuxStruct273 q := aux_sym_9833.Cone.aux_lem_11819 S hb
  obtain ⟨Z, -, -, aux_sym_5944, -⟩ := aux_lem_31689 ((σ → ZMod (p ^ n)) × (σ → ZMod (p ^ n))) ∅
  set A : aux_sym_1797 → σ → ZMod (p ^ n) := fun ω => (Z ω).1
  set X : aux_sym_1797 → σ → ZMod (p ^ n) := fun ω => (Z ω).2
  set L : aux_sym_1797 → σ → ZMod (p ^ n) := fun ω => A ω + X ω
  set A' : aux_sym_1797 → σ → ZMod (p ^ n) := fun ω => -A ω with h_step_29228
  have h_step_34477 : AuxNs2909 (aux_sym_352 A X) := aux_sym_5944
  have h_step_27813 : AuxNs2909 (aux_sym_352 X A) :=
    aux_lem_15813 h_step_34477 (fun c => (c.2, c.1)) (fun c => (c.2, c.1)) (fun _ => rfl) (fun _ => rfl)
  have h_step_50614 : AuxNs2909 (aux_sym_352 L X) :=
    aux_lem_15813 h_step_34477 (fun c => (c.1 + c.2, c.2)) (fun c => (c.1 - c.2, c.2)) (fun c => by simp) (fun c => by simp)
  have h_step_28218 : AuxNs2909 (aux_sym_352 A' L) :=
    aux_lem_15813 h_step_34477 (fun c => (-c.1, c.1 + c.2)) (fun c => (-c.1, c.1 + c.2)) (fun c => by simp) (fun c => by simp)
  have h_step_42221 : AuxNs2909 (aux_sym_352 A L) :=
    aux_lem_15813 h_step_34477 (fun c => (c.1, c.1 + c.2)) (fun c => (c.1, -c.1 + c.2)) (fun c => by simp) (fun c => by simp)
  have aux_sym_9707 : AuxNs2909 A := (aux_sym_3104.mp h_step_34477).1
  have h_step_15480 : AuxNs2909 X := (aux_sym_3104.mp h_step_34477).2.1
  have h_step_54936 : AuxNs2909 L := (aux_sym_3104.mp h_step_50614).1
  have h_step_17841 : AuxNs2909 A' := (aux_sym_3104.mp h_step_28218).1
  have h_step_32742 : Indep L X := (aux_sym_3104.mp h_step_50614).2.2
  have h_step_23321 : Indep L A' := (aux_sym_3104.mp h_step_28218).2.2.symm
  have h_step_1277 : Indep A L := (aux_sym_3104.mp h_step_42221).2.2
  have h_step_628 : auxDef_10189 A' A := fun ω ω' e => by simp only [h_step_29228, e]
  have h_step_55906 : auxDef_10189 A A' := fun ω ω' e => by simpa [h_step_29228] using e
  have h_step_44322 : aux_sym_9505 W A = aux_sym_9505 W A' := aux_eq_lem_12077 h_step_55906 h_step_628
  have h_step_25674 : aux_sym_34 L (q L) := hq.eqv.aux_sym_35 h_step_54936
  have h_step_30027 : AuxNs3846 (q L) := hq.aux_sym_3123 L h_step_54936
  have h_step_56172 : aux_sym_34 L (h L) := hh.aux_sym_35 h_step_54936
  have h_step_40098 : aux_sym_34 X (h X) := hh.aux_sym_35 h_step_15480
  have h_step_41919 : aux_sym_34 A' (h A') := hh.aux_sym_35 h_step_17841
  have h_step_5715 : aux_sym_34 A' (K • aux_sym_9505 W A) := of_nnreal_lem_478 (h_step_44322 ▸ aux_sym_9660 h_step_17841.1) K
  obtain ⟨aux_sym_1756, hgA⟩ := AuxNs2796.aux_lem_28708 hE aux_sym_9707
  obtain ⟨aux_sym_8722, h_step_54951⟩ := AuxNs2796.aux_lem_28708 hE h_step_54936
  obtain ⟨h_step_15799, h_step_54567⟩ := AuxNs2796.aux_lem_28708 hE h_step_17841
  have aux_sym_10744 : ∀ (g : auxDef_4947) (E' : aux_sym_1797 → σ → ZMod (p ^ n)), aux_decl_574 g E = E' → q E' = g • q E :=
    fun g E' e => by rw [← e]; exact (hq.eqv g E hE).symm
  have aux_sym_8066 : ∀ (g : auxDef_4947) (E' : aux_sym_1797 → σ → ZMod (p ^ n)), aux_decl_574 g E = E' → h E' = g • h E :=
    fun g E' e => by rw [← e]; exact (hh g E hE).symm
  have aux_sym_7955 : ∀ (g : auxDef_4947) (E' : aux_sym_1797 → σ → ZMod (p ^ n)), aux_decl_574 g E = E' → aux_sym_9505 W E' = g • aux_sym_9505 W E :=
    fun g E' e => by rw [← e]; exact (aux_sym_7913 g hE.1).symm
  set aux_sym_4596 := dist (q E) (K • aux_sym_9505 W E) with h_step_16601
  have hD : dist (q A) (K • aux_sym_9505 W A) = aux_sym_4596 := by
    rw [aux_sym_10744 aux_sym_1756 A hgA, aux_sym_7955 aux_sym_1756 A hgA, ← smul_comm, _root_.dist_smul]
  obtain ⟨B₁, hB₁, h_step_23584⟩ := AuxNs2909.aux_lem_17258 h_step_54936 h_step_32742
  obtain ⟨B₂, hB₂, h_step_8409⟩ := AuxNs2909.aux_lem_17258 h_step_54936 h_step_23321
  obtain ⟨B₃, h_step_1611, h_step_34238⟩ := AuxNs2909.aux_lem_17258 aux_sym_9707 h_step_1277
  have h_step_18998 := aux_sym_305.aux_lem_27129 hB₁ h_step_25674
  have h_step_17094 := aux_sym_305.aux_lem_4975 hB₁ (aux_sym_34.aux_sym_90 h_step_40098 h_step_23584)
  have h_step_37066 := aux_sym_305.aux_lem_27129 hB₂ h_step_25674
  have h_step_44798 := aux_sym_305.aux_lem_4975 hB₂ (aux_sym_34.aux_sym_90 h_step_41919 h_step_8409)
  have h_step_33976 := aux_sym_305.aux_lem_27129 hB₂ h_step_56172
  have h_step_37934 := aux_sym_305.aux_lem_4975 hB₂ (aux_sym_34.aux_sym_90 h_step_5715 h_step_8409)
  have h_step_5152 := aux_sym_305.aux_lem_17363 hB₂ h_step_54936.1 h_step_37066 h_step_44798
  have h_step_33206 := aux_sym_305.aux_lem_17363 hB₂ h_step_54936.1 h_step_33976 h_step_37934
  have h_step_10559 := aux_sym_305.aux_lem_4975 h_step_1611 (aux_sym_34.aux_sym_90 h_step_25674 h_step_34238)
  have h_step_43634 := aux_sym_305.aux_lem_27129 h_step_1611 (h_step_41919.mono h_step_628)
  have h_step_36741 := aux_sym_305.aux_lem_4975 h_step_1611 (aux_sym_34.aux_sym_90 h_step_56172 h_step_34238)
  have h_step_48804 := aux_sym_305.aux_lem_17363 h_step_1611 aux_sym_9707.1 h_step_10559 h_step_43634
  have a1 : (q L ⊞₂ h X) ⊞₂ K • aux_sym_9505 W L = q L ⊞₂ (h X ⊞₂ K • aux_sym_9505 W L) := eq_of_nnreal_lem_397 hB₁ h_step_54936.1 h_step_18998 h_step_17094 K
  have a2 : (q L ⊞₂ h A') ⊞₂ K • aux_sym_9505 W L = q L ⊞₂ (h A' ⊞₂ K • aux_sym_9505 W L) := eq_of_nnreal_lem_397 hB₂ h_step_54936.1 h_step_37066 h_step_44798 K
  have t1 : dist (h A' ⊞₂ K • aux_sym_9505 W L) (h X ⊞₂ K • aux_sym_9505 W L) ≤ δ := by
    have e : (fun ω => A' ω + L ω) = X := funext fun ω => neg_add_cancel_left _ _
    have := hl₂ A' L h_step_28218
    rw [e] at this
    rw [dist_comm]; exact this
  have t2 : dist (q L ⊞₂ h X) (q A ⊞₂ h X) ≤ δ := hl₁ A X h_step_34477
  have aux_sym_8421 : dist (h X ⊞₂ K • aux_sym_9505 W A) (h L ⊞₂ K • aux_sym_9505 W A) ≤ δ := by
    have e : (fun ω => X ω + A ω) = L := funext fun ω => add_comm _ _
    have := hl₂ X A h_step_27813
    rw [e] at this
    rw [dist_comm]; exact this
  set x := q L ⊞₂ h A' with hx
  set x' := h L ⊞₂ K • aux_sym_9505 W A with hx'
  have hxx' : dist x x' ≤ aux_sym_4596 + 3 * δ := by
    rw [← aux_sym_305.dist_eq_of_nnreal_lem_8 hB₂ h_step_54936.1 h_step_5152 h_step_33206 K]
    have s1 : dist (x ⊞₂ K • aux_sym_9505 W L) ((q L ⊞₂ h X) ⊞₂ K • aux_sym_9505 W L) ≤ δ := by
      rw [hx, a2, a1]; exact (dist_le_lem_192 _ _ _).trans t1
    have s2 : dist ((q L ⊞₂ h X) ⊞₂ K • aux_sym_9505 W L) ((q A ⊞₂ h X) ⊞₂ K • aux_sym_9505 W L) ≤ δ :=
      (dist_le_lem_253 _ _ _).trans t2
    have aux_sym_7098 : dist ((q A ⊞₂ h X) ⊞₂ K • aux_sym_9505 W L) ((K • aux_sym_9505 W A ⊞₂ h X) ⊞₂ K • aux_sym_9505 W L) ≤ aux_sym_4596 :=
      (dist_le_lem_253 _ _ _).trans ((dist_le_lem_253 _ _ _).trans hD.le)
    have aux_sym_9858 : dist ((K • aux_sym_9505 W A ⊞₂ h X) ⊞₂ K • aux_sym_9505 W L) (x' ⊞₂ K • aux_sym_9505 W L) ≤ δ := by
      rw [aux_sym_7494 (K • aux_sym_9505 W A) (h X)]; exact (dist_le_lem_253 _ _ _).trans aux_sym_8421
    linarith [dist_triangle4 (x ⊞₂ K • aux_sym_9505 W L) ((q L ⊞₂ h X) ⊞₂ K • aux_sym_9505 W L)
      ((q A ⊞₂ h X) ⊞₂ K • aux_sym_9505 W L) ((K • aux_sym_9505 W A ⊞₂ h X) ⊞₂ K • aux_sym_9505 W L),
      dist_triangle (x ⊞₂ K • aux_sym_9505 W L) ((K • aux_sym_9505 W A ⊞₂ h X) ⊞₂ K • aux_sym_9505 W L) (x' ⊞₂ K • aux_sym_9505 W L)]
  have aux_sym_8270 : aux_sym_2804 x ^ 2 = aux_sym_2804 (q E) ^ 2 + aux_sym_2804 (h E) ^ 2 := by
    have := (aux_sym_4366.eq_of_nnreal_lem_205 h_step_23321 h_step_30027 h_step_25674 h_step_41919 h_step_41919 1 1).1
    rw [one_smul] at this
    rw [aux_eq_lem_13754, this, ← aux_eq_lem_13754 (h A'), aux_sym_10744 aux_sym_8722 L h_step_54951, aux_sym_8066 h_step_15799 A' h_step_54567, aux_lem_32242, aux_lem_32242]; push_cast; ring
  have h_step_49106 : aux_sym_2804 x' ^ 2 = aux_sym_2804 (h E) ^ 2 + (K : ℝ) ^ 2 * aux_sym_2804 (aux_sym_9505 W E) ^ 2 := by
    have z : aux_sym_6129 (h L) (aux_sym_9505 W A) = 0 := (aux_eq_zero_lem_205 h_step_1277.symm h_step_56172).2
    rw [hx', aux_eq_lem_15214, eq_of_nnreal_lem_349, eq_of_nnreal_lem_359, z, aux_sym_8066 aux_sym_8722 L h_step_54951, aux_sym_7955 aux_sym_1756 A hgA, aux_lem_32242, aux_lem_32242]; ring
  have aux_sym_4537 : aux_sym_6129 x (aux_sym_9505 W A) = aux_sym_6129 (h E) (aux_sym_9505 W E) := by
    rw [hx, aux_sym_4366.aux_eq_lem_10659 h_step_23321 h_step_30027 h_step_25674 h_step_41919 (h_step_44322 ▸ aux_sym_9660 h_step_17841.1), aux_sym_8066 h_step_15799 A' h_step_54567, h_step_44322,
      aux_sym_7955 h_step_15799 A' h_step_54567, aux_sym_5245]
  have h_step_28831 : aux_sym_6129 x x' = aux_sym_6129 x (h L) + K * aux_sym_6129 (h E) (aux_sym_9505 W E) := by
    rw [hx', aux_sym_305.eq_of_nnreal_lem_479 h_step_1611 aux_sym_9707.1 h_step_48804 h_step_36741 K, aux_sym_4537]
  have pr : aux_sym_6129 x (h L) ≤ aux_sym_6129 (aux_decl_921 L x) (h L) :=
    (dist_le_lem_121 (aux_lem_5172 (X := W.M.F) L).1 (aux_lem_5172 L).2 x).2.2.1 (h L) h_step_56172
  have aux_sym_6955 : aux_decl_921 L x = q L ⊞₂ aux_sym_10645 (h A') := by
    rw [aux_eq_lem_9214 (Z' := aux_sym_352 L (fun _ : aux_sym_1797 => ())) (aux_sym_1069.aux_sym_10186 L _)
      (fun ω ω' e => by show (L ω, ()) = (L ω', ()); rw [e]),
      hx, aux_eq_lem_11515 h_step_23321 (fun _ _ _ => rfl) h_step_30027 h_step_25674 h_step_41919, aux_eq_lem_8332]
  have hp0 : aux_sym_2804 (aux_sym_10645 (h A')) ≤ δ := h₀ A' h_step_17841
  have h_step_14887 : aux_sym_6129 x (h L) ≤ aux_sym_6129 (q E) (h E) + δ * aux_sym_2804 (h E) := by
    have s := dist_le_lem_5 (h L) (q L ⊞₂ aux_sym_10645 (h A')) (q L)
    rw [dist_comm, dist_eq_lem_127] at s
    rw [aux_sym_6955] at pr
    have e1 : aux_sym_6129 (q L) (h L) = aux_sym_6129 (q E) (h E) := by
      rw [aux_sym_10744 aux_sym_8722 L h_step_54951, aux_sym_8066 aux_sym_8722 L h_step_54951, aux_sym_5245]
    have e2 : aux_sym_2804 (h L) = aux_sym_2804 (h E) := by rw [aux_sym_8066 aux_sym_8722 L h_step_54951, aux_lem_32242]
    rw [aux_eq_lem_9660 (h L), aux_eq_lem_9660 (h L), e1, e2] at s
    nlinarith [aux_sym_6881 (h E)]
  have aux_sym_8433 : aux_sym_4596 ^ 2 = aux_sym_2804 (q E) ^ 2 + (K : ℝ) ^ 2 * aux_sym_2804 (aux_sym_9505 W E) ^ 2 - 2 * (K * aux_sym_6129 (q E) (aux_sym_9505 W E)) := by
    rw [h_step_16601, dist_lem, eq_of_nnreal_lem_349, eq_of_nnreal_lem_359]
  have h_step_19628 : aux_sym_4596 ≤ aux_sym_2804 (q E) + K * aux_sym_2804 (aux_sym_9505 W E) :=
    (dist_le_lem_134 _ _).trans (by linarith [le_of_nnreal_lem_82 K (aux_sym_9505 W E)])
  have hD0 : 0 ≤ aux_sym_4596 := dist_nonneg
  have h_step_12493 : dist x x' ^ 2 = aux_sym_2804 x ^ 2 + aux_sym_2804 x' ^ 2 - 2 * aux_sym_6129 x x' := dist_lem x x'
  have hsq : dist x x' ^ 2 ≤ (aux_sym_4596 + 3 * δ) ^ 2 := pow_le_pow_left₀ dist_nonneg hxx' 2
  have h1 := aux_sym_6881 (q E)
  have h2 := aux_sym_6881 (h E)
  have h3 := aux_sym_6881 (aux_sym_9505 W E)
  have hK : (0 : ℝ) ≤ K := K.2
  have h_step_17996 : δ * aux_sym_4596 ≤ δ * (aux_sym_2804 (q E) + K * aux_sym_2804 (aux_sym_9505 W E)) := mul_le_mul_of_nonneg_left h_step_19628 hδ
  nlinarith [mul_nonneg hδ h1, mul_nonneg hδ h2, mul_nonneg hδ (mul_nonneg hK h3), mul_nonneg hδ hδ]

end aux_sym_10207.aux_sym_305.AuxNs172
