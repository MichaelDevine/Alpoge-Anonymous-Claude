module
public import Proofs.Measure.MeasureZmodPrimeDefs15
import Proofs.Measure.MeasureLinIndepZmod

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1594
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open AuxNs112 AuxNs5822

theorem eq_of_nnreal_lem_548 {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N} (d : AuxNs1852 a b)
    {x x' z : M.F} (h : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 x) (d.aux_sym_4638 x')) (hz : aux_sym_6440.AuxNs5301 x x' z) (t : ℝ≥0) :
    d.aux_sym_4638 (z ⊞₂ t • x) = d.aux_sym_4638 z ⊞₂ t • d.aux_sym_4638 x := by
  have hk := aux_eq_lem_854 d.toAuxStruct334 h hz
  have hle : aux_sym_6129 (d.aux_sym_4638 z) (d.aux_sym_4638 (t • x)) ≤ aux_sym_6129 z (t • x) := by
    rw [AuxNs1852.aux_sym_4638, AuxNs1852.aux_sym_4638, eq_of_nnreal_lem_454, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, hk.2.1]
  rw [AuxNs1852.aux_sym_4638, aux_eq_lem_12456 d.toAuxStruct334 hle, eq_of_nnreal_lem_454]
  rfl

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure aux_sym_5838 (σ : AuxNs2746 K p) (l : ℝ≥0) (Φ : AuxNs473 (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  fld_805 : measureNnrealDef p σ.B.m l
  aux_sym_3452 : σ.S.d.aux_sym_4638 Φ.aux_sym_3452 = σ.B.aux_sym_5807 (aux_sym_4209.const l).primeDef_69 (aux_sym_4209.const l).auxDef_13334 0
  aux_sym_9084 : σ.S.d.aux_sym_4638 u = σ.B.aux_sym_5807 (aux_sym_4209.const l).auxDef_13334 (aux_sym_4209.const l).primeDef_69 0
  fixed : ∀ g, σ.S.src.a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) u = u
  aux_sym_4773 : σ.X.auxDef_9106 0 u
def auxDef_10885 {σ : AuxNs2746 K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F :=
  u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

namespace aux_sym_5838
variable {σ : AuxNs2746 K p} {l : ℝ≥0} {Φ : AuxNs473 (l • σ.X) 0} {u : σ.S.src.M.F} (h : aux_sym_5838 σ l Φ u)
include h
theorem aux_lem_6096 : aux_sym_6440.aux_sym_9799 (σ.S.d.aux_sym_4638 Φ.aux_sym_3452) (σ.S.d.aux_sym_4638 u) := by
  rw [h.aux_sym_3452, h.aux_sym_9084]
  exact σ.B.aux_lem_14124 _ _ 0

theorem aux_lem_4409 : (l • σ.X).auxDef_9106 0 u :=
  (aux_lem_22008 σ.X 0).of_nnreal_lem_149 h.aux_sym_4773 l

omit h in
theorem aux_lem_7007 (Φ : AuxNs473 (l • σ.X) 0) : (l • σ.X).auxDef_9106 0 Φ.aux_sym_3452 := by
  have ho := aux_lem_22008 (l • σ.X) 0
  exact ho.aux_lem_29127 (AuxNs473.AuxNs5286.aux_ne_zero_lem_36 Φ Φ.aux_sym_4773).1 (ho.aux_sym_5039 ho.aux_lem_6816 _)

omit h in
private theorem aux_lem_7959 {z : σ.S.src.M.F} (hz : (l • σ.X).auxDef_9106 0 z) :
    (l • σ.X').auxDef_9106 0 (σ.S.d.aux_sym_4638 z) := by
  have hc := σ.aux_sym_1814.smul l
  show aux_sym_6440.AuxNs5301 ((l • σ.X').f 0) ((l • σ.X').h 0) (σ.S.d.aux_sym_4638 z)
  rw [hc.1, hc.2]
  exact (aux_eq_lem_854 σ.S.d.toAuxStruct334 hc.aux_sym_10934 hz).1

private theorem nnreal_eq_lem_2 :
    σ.S.d.aux_sym_4638 Φ.b = σ.S.d.aux_sym_4638 Φ.aux_sym_3452 ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').f 0 ∧
    σ.S.d.aux_sym_4638 (auxDef_10885 l u) = σ.S.d.aux_sym_4638 u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X').h 0 := by
  have hc := σ.aux_sym_1814.smul l
  have hb := (AuxNs473.AuxNs5286.aux_ne_zero_lem_36 Φ Φ.aux_sym_4773).1
  have ho := aux_lem_22008 (l • σ.X') 0
  rw [AuxNs473.aux_sym_3452, auxDef_10885, eq_of_nnreal_lem_548 σ.S.d hc.aux_sym_10934.symm hb.symm, ← hc.2,
    eq_of_nnreal_lem_548 σ.S.d hc.aux_sym_10934.symm h.aux_lem_4409.symm, ← hc.2,
    (ho.symm.smul _).aux_eq_lem_8972 (ho.of_nnreal_lem_149 (aux_lem_7959 hb) _).symm]
  exact ⟨rfl, rfl⟩

theorem aux_eq_lem_447 (g : AuxNs6406 p) : σ.S.src.a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (auxDef_10885 l u) = auxDef_10885 l u := by
  rw [auxDef_10885, AuxNs5822.aux_lem_7942, AuxNs5822.aux_eq_lem_12521, h.fixed, AuxNs5822.aux_eq_lem_15031]

theorem aux_lem_2482 : aux_sym_6440.aux_sym_9799 (σ.S.d.aux_sym_4638 Φ.b) (σ.S.d.aux_sym_4638 (auxDef_10885 l u)) := by
  have ho := aux_lem_22008 (l • σ.X') 0
  rw [h.nnreal_eq_lem_2.1, h.nnreal_eq_lem_2.2]
  exact (ho.smul _).box h.aux_lem_6096 (ho.of_nnreal_lem_149 (aux_lem_7959 (aux_lem_7007 Φ)) _)
    (ho.of_nnreal_lem_149 (aux_lem_7959 h.aux_lem_4409) _)

theorem aux_lem_23758 : aux_sym_6440.aux_sym_9799 Φ.b (auxDef_10885 l u) := aux_lem_12181 σ.S.d.toAuxStruct334 h.aux_lem_2482

theorem aux_lem_32787 (δ : aux_sym_4209) :
    aux_sym_6440.AuxNs5301 (σ.S.d.aux_sym_4638 Φ.b) (σ.S.d.aux_sym_4638 (auxDef_10885 l u)) ((σ.B.aux_sym_8338 δ).f 1) := by
  have hP := aux_lem_22008 (σ.B.aux_sym_8338 δ) 1
  have kf : ∀ γ, (σ.B.aux_sym_8338 δ).auxDef_9106 1 ((σ.B.aux_sym_8338 γ).f 0) := fun γ =>
    (σ.B.aux_sym_258 γ δ).of_zmod_lem_89 (aux_lem_23404 1) (by simp) (aux_ne_zero_lem_5 0) (.inl (by simp))
  have aux_sym_2565 : ∀ γ, (σ.B.aux_sym_8338 δ).auxDef_9106 1 ((σ.B.aux_sym_8338 γ).h 0) := fun γ =>
    (σ.B.aux_sym_258 γ δ).aux_lem_11224 _ (by norm_num)
  have el := σ.B.of_nnreal_lem_358 l
  have kl : (σ.B.aux_sym_8338 δ).auxDef_9106 1 (σ.S.d.aux_sym_4638 Φ.aux_sym_3452) :=
    ((σ.aux_lem_5014 h.fld_805 Φ).2.2.2.2 δ 1 le_rfl).1
  have k₁ : (σ.B.aux_sym_8338 δ).auxDef_9106 1 (σ.S.d.aux_sym_4638 Φ.b) := by
    rw [h.nnreal_eq_lem_2.1, ← el.1]
    exact hP.aux_lem_29127 kl (hP.aux_sym_5039 (kf (aux_sym_4209.const l)) _)
  have k₂ : (σ.B.aux_sym_8338 δ).auxDef_9106 1 (σ.S.d.aux_sym_4638 (auxDef_10885 l u)) := by
    rw [h.nnreal_eq_lem_2.2, ← el.2, h.aux_sym_9084, AuxNs6157.aux_sym_5807]
    exact hP.aux_lem_29127 (hP.aux_lem_29127 (kf (aux_sym_4209.const l).auxDef_13334) (aux_sym_2565 (aux_sym_4209.const l).primeDef_69))
      (hP.aux_sym_5039 (aux_sym_2565 (aux_sym_4209.const l)) _)
  exact (aux_lem_12258 h.aux_lem_2482 hP k₁ k₂).1

theorem aux_lem_17533 {G : AuxNs112 σ.S.src.a} (hc : AuxNs415 σ.X G) (hG : Φ.AuxNs5286 G 0)
    (hu : G.auxDef_9106 1 u) :
    aux_sym_6440.AuxNs5301 Φ.b (auxDef_10885 l u) (G.f 1) ∧ aux_sym_6440.AuxNs5301 Φ.b (auxDef_10885 l u) (G.h 1) := by
  have ho := aux_lem_22008 G 1
  have aux_sym_1352 : G.auxDef_9106 1 Φ.b := by
    simpa using ((AuxNs473.AuxNs5286.aux_ne_zero_lem_36 Φ hG).2 (e p 0) (finsuppDef_53 p 0) (aux_lem_23404 0) (by simp)).1
  have aux_sym_3546 : G.auxDef_9106 1 (auxDef_10885 l u) :=
    ho.aux_lem_29127 hu (ho.aux_sym_5039 (ho.aux_sym_5039 (hc.aux_lem_11224 G zero_ne_one) l) _)
  exact aux_lem_12258 h.aux_lem_23758 ho aux_sym_1352 aux_sym_3546

theorem aux_le_lem_4614 {z : σ.S.src.M.F} (hf : aux_sym_6129 z ((l • σ.X).f 0) = 0)
    (hh : aux_sym_6129 z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ aux_sym_6129 z Φ.aux_sym_3452) (h₂ : 0 ≤ aux_sym_6129 z u) : aux_sym_6440.AuxNs5301 Φ.b (auxDef_10885 l u) z ∧ 0 ≤ aux_sym_6129 z (auxDef_10885 l u) := by
  have ho := aux_lem_22008 (l • σ.X) 0
  have e := (ho.symm.smul (((p : ℝ≥0) + 1) / 2)).aux_eq_lem_8972
    (ho.of_nnreal_lem_149 (AuxNs473.AuxNs5286.aux_ne_zero_lem_36 Φ Φ.aux_sym_4773).1 _).symm
  have i₁ := aux_lem_27896 z Φ.aux_sym_3452 ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have i₂ := aux_lem_27896 z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [AuxNs473.aux_sym_3452] at h₁ i₁
  rw [e, eq_of_nnreal_lem_359, hf] at i₁
  rw [eq_of_nnreal_lem_359, hh, ← auxDef_10885] at i₂
  exact ⟨h.aux_lem_23758.aux_lem_31647 (by linarith), by linarith⟩

theorem aux_lem_21090 {T : AuxNs3481 K (AuxNs6406 p)} (E : Ext (σ.S.aux_sym_81 (aux_sym_1669 p auxDef_5722)) T)
    {c : AuxNs1852 (σ.S.src.a.comp (aux_sym_1669 p auxDef_5722)) T.src.a}
    (hc : aux_sym_3844.AuxNs2751 c.toAuxStruct334 Φ.b (E.i.aux_sym_4638 (auxDef_10885 l u)))
    (hd : ∀ x, aux_sym_6129 (σ.S.d.aux_sym_4638 x) (σ.S.d.aux_sym_4638 Φ.b) ≤ aux_sym_6129 x Φ.b →
      aux_sym_6440.AuxNs5301 (σ.S.d.aux_sym_4638 Φ.b) (σ.S.d.aux_sym_4638 (auxDef_10885 l u)) (σ.S.d.aux_sym_4638 x) →
        T.d.aux_sym_4638 (c.aux_sym_4638 x) = E.i'.aux_sym_4638 (σ.S.d.aux_sym_4638 x)) :
    T.d.aux_sym_4638 (c.aux_sym_4638 Φ.H₀ ⊞₂ E.i.aux_sym_4638 (auxDef_10885 l u)) = E.i'.aux_sym_4638 ((σ.B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).f 1) := by
  obtain ⟨-, hH, hip, -, -⟩ := σ.aux_lem_5014 h.fld_805 Φ
  have ho := h.aux_lem_2482
  have aux_sym_8232 := h.aux_lem_32787 (aux_sym_4209.const l).aux_sym_145
  have aux_sym_1369 := ho.aux_lem_29127 ho.aux_sym_5519 aux_sym_8232
  rw [← hH] at aux_sym_1369
  have e₁ := hd Φ.H₀ hip.le aux_sym_1369
  have e₂ : T.d.aux_sym_4638 (E.i.aux_sym_4638 (auxDef_10885 l u)) = E.i'.aux_sym_4638 (σ.S.d.aux_sym_4638 (auxDef_10885 l u)) := E.comm _
  have a₁ := hc.aux_sym_2786.aux_eq_lem_14407 (hc.aux_sym_10934 Φ.H₀)
  rw [hc.aux_sym_4277] at a₁
  have hle : aux_sym_6129 (T.d.aux_sym_4638 (c.aux_sym_4638 Φ.H₀)) (T.d.aux_sym_4638 (E.i.aux_sym_4638 (auxDef_10885 l u))) ≤
      aux_sym_6129 (c.aux_sym_4638 Φ.H₀) (E.i.aux_sym_4638 (auxDef_10885 l u)) := by
    rw [e₁, e₂, AuxNs651.aux_sym_4638, AuxNs651.aux_sym_4638, aux_eq_lem_5471, ho.aux_eq_lem_14407 aux_sym_1369, hip]
    exact a₁.ge
  refine (aux_eq_lem_12456 T.d.toAuxStruct334 hle).trans ?_
  show T.d.aux_sym_4638 _ ⊞₂ T.d.aux_sym_4638 _ = _
  rw [e₁, e₂, AuxNs651.aux_sym_4638, AuxNs651.aux_sym_4638, AuxNs651.aux_sym_4638, ← aux_sym_1736, hH, aux_sym_7494 (σ.S.d.aux_sym_4638 Φ.b),
    ho.aux_eq_lem_8972 aux_sym_8232]

theorem aux_lem_7597 :
    ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext (σ.S.aux_sym_81 (aux_sym_1669 p auxDef_5722)) T) (Q : AuxNs6656 T.src.a),
    (∀ v ≠ 0, T.d.aux_sym_4638 (Q.F v) = E.i'.aux_sym_4638 ((σ.B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).F (aux_sym_2184 auxDef_5722 v))) ∧
    (p ^ 2 + 1) * aux_sym_2804 (Q.F (e p 0)) ^ 2 ≤ aux_sym_10836 (fun s => Q.F (zmodDef_275 s)) ^ 2 ∧
    (∀ G, AuxNs415 σ.X G → Φ.AuxNs5286 G 0 → G.auxDef_9106 1 u → Q.AuxNs5286 ((G.aux_sym_81 auxDef_5722).aux_decl_668 E.i)) ∧
    ∀ z, aux_sym_6129 z ((l • σ.X).f 0) = 0 → aux_sym_6129 z ((l • σ.X).h 0) = 0 → 0 ≤ aux_sym_6129 z Φ.H₀ → 0 ≤ aux_sym_6129 z Φ.aux_sym_3452 →
      0 ≤ aux_sym_6129 z u → 0 ≤ aux_sym_6129 (E.i.aux_sym_4638 z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, hci, hd⟩ :=
    aux_le_lem_7466 (σ.S.aux_sym_81 (aux_sym_1669 p auxDef_5722)) Φ.b (auxDef_10885 l u) h.aux_lem_2482 Φ.aux_eq_lem_14750 h.aux_eq_lem_447
  obtain ⟨Q, hQ, -, h_step_14244, -, h_step_47818⟩ := AuxNs473.aux_lem_7597 Φ σ.S.src.one (σ.aux_lem_5014 h.fld_805 Φ).1.le
    c hc fun g => (E.i.aux_eq_lem_14431 g _).symm.trans (congrArg E.i.aux_sym_4638 (h.aux_eq_lem_447 g))
  have h0 : T.d.aux_sym_4638 (Q.F (e p 0)) = E.i'.aux_sym_4638 ((σ.B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).f 1) := by
    rw [hQ]
    exact h.aux_lem_21090 E hc hd
  refine ⟨T, E, Q, fun v aux_sym_6589 => ?_, h_step_14244, fun G aux_sym_4071 hG hu => ?_, fun z hf hh hH hbl hu => ?_⟩
  · obtain ⟨g, rfl⟩ := AuxNs5822.aux_lem_16621 aux_sym_6589
    rw [← Q.fld_196 g _ (aux_ne_zero_lem_5 0), AuxNs1852.aux_eq_lem_14431, h0, ← AuxNs651.aux_eq_lem_14431]
    congr 1
    exact AuxNs5822.aux_eq_lem_9636 _ g 0
  · obtain ⟨G', h_step_6688, h_step_10104⟩ := h_step_47818 G hG
    obtain ⟨k₁, k₂⟩ := h.aux_lem_17533 aux_sym_4071 hG hu
    rw [AuxNs6656.AuxNs5286, auxDef_9106, auxDef_9106, h_step_6688.1, h_step_6688.2,
      hci ((G.aux_sym_81 auxDef_5722).f 0) (by rw [AuxNs112.aux_eq_lem_13953]; simpa using k₁),
      hci ((G.aux_sym_81 auxDef_5722).h 0) (by rw [AuxNs112.aux_eq_lem_2392]; simpa using k₂)] at h_step_10104
    exact h_step_10104
  · obtain ⟨aux_sym_8706, nz⟩ := h.aux_le_lem_4614 hf hh hbl hu
    rw [hQ, ← hci z aux_sym_8706]
    have i₁ := aux_lem_27896 (c.aux_sym_4638 z) (c.aux_sym_4638 Φ.H₀) (E.i.aux_sym_4638 (auxDef_10885 l u))
    have i₂ : aux_sym_6129 z Φ.H₀ ≤ aux_sym_6129 (c.aux_sym_4638 z) (c.aux_sym_4638 Φ.H₀) := aux_le_lem_5466 c.toAuxStruct334 z Φ.H₀
    have i₃ : aux_sym_6129 (c.aux_sym_4638 z) (E.i.aux_sym_4638 (auxDef_10885 l u)) = aux_sym_6129 z (auxDef_10885 l u) := by
      rw [hci z aux_sym_8706]
      exact aux_eq_lem_5471 _ _ _ _
    linarith

end aux_sym_5838

end aux_sym_4249.aux_sym_1256.AuxNs1594
