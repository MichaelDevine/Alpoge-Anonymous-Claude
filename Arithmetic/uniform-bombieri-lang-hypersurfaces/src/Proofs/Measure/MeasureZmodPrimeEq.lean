module

public import Proofs.Measure.MeasureZmodPrimeDefs3
import Proofs.Measure.MeasureZmodPrime12

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs1594
open aux_sym_10020 AuxNs355

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open AuxNs112 AuxNs5822

theorem eq_of_nnreal_lem_548 {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N} (d : AuxNs1852 a b) {x x' z : M.F}
    (h : aux_sym_6440.aux_sym_9799 (d.aux_sym_4638 x) (d.aux_sym_4638 x')) (hz : aux_sym_6440.AuxNs5301 x x' z) (t : ℝ≥0) :
    d.aux_sym_4638 (z ⊞₂ t • x) = d.aux_sym_4638 z ⊞₂ t • d.aux_sym_4638 x := by
  simp only [AuxNs1852.aux_sym_4638]
  rw [aux_eq_lem_12456, eq_of_nnreal_lem_454]
  rw [eq_of_nnreal_lem_454, eq_of_nnreal_lem_359, eq_of_nnreal_lem_359, (aux_eq_lem_854 d.toAuxStruct334 h hz).2.1]

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] [IsAlgClosed K]
structure aux_sym_5838 (σ : AuxNs2746 K p) (l : ℝ≥0) (Φ : AuxNs473 (l • σ.X) 0) (u : σ.S.src.M.F) : Prop where
  fld_805 : measureNnrealDef p σ.B.m l
  aux_sym_3452 : σ.S.d.aux_sym_4638 Φ.aux_sym_3452 = σ.B.aux_sym_5807 (aux_sym_4209.const l).primeDef_69 (aux_sym_4209.const l).auxDef_13334 0
  aux_sym_9084 : σ.S.d.aux_sym_4638 u = σ.B.aux_sym_5807 (aux_sym_4209.const l).auxDef_13334 (aux_sym_4209.const l).primeDef_69 0
  fixed : ∀ g, σ.S.src.a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) u = u
  aux_sym_4773 : σ.X.auxDef_9106 0 u
def auxDef_10885 {σ : AuxNs2746 K p} (l : ℝ≥0) (u : σ.S.src.M.F) : σ.S.src.M.F := u ⊞₂ (((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0

set_option linter.unusedSectionVars false
namespace aux_sym_5838
variable {σ : AuxNs2746 K p} {l : ℝ≥0} {Φ : AuxNs473 (l • σ.X) 0} {u : σ.S.src.M.F} (h : aux_sym_5838 σ l Φ u)
include h
theorem aux_lem_6096 : aux_sym_6440.aux_sym_9799 (σ.S.d.aux_sym_4638 Φ.aux_sym_3452) (σ.S.d.aux_sym_4638 u) := by
  rw [h.aux_sym_3452, h.aux_sym_9084]
  exact σ.B.aux_lem_14124 _ _ 0
theorem aux_lem_4409 : (l • σ.X).auxDef_9106 0 u := (aux_lem_22008 σ.X 0).of_nnreal_lem_149 h.aux_sym_4773 l
omit h in
theorem aux_lem_7007 (Φ : AuxNs473 (l • σ.X) 0) : (l • σ.X).auxDef_9106 0 Φ.aux_sym_3452 :=
  (aux_lem_22008 _ 0).aux_lem_29127 (AuxNs473.AuxNs5286.aux_ne_zero_lem_36 Φ Φ.aux_sym_4773).1 ((aux_lem_22008 _ 0).aux_sym_5039 (aux_lem_22008 _ 0).aux_lem_6816 _)
theorem aux_eq_lem_447 (g : AuxNs6406 p) : σ.S.src.a.aux_sym_4638 (aux_sym_1669 p auxDef_5722 g) (auxDef_10885 l u) = auxDef_10885 l u := by
  rw [auxDef_10885, aux_lem_7942, AuxNs5822.aux_eq_lem_12521, h.fixed, aux_eq_lem_15031]
theorem aux_lem_2482 : aux_sym_6440.aux_sym_9799 (σ.S.d.aux_sym_4638 Φ.b) (σ.S.d.aux_sym_4638 (auxDef_10885 l u)) := by
  have o : aux_sym_6440.aux_sym_9799 (σ.S.d.aux_sym_4638 ((l • σ.X).f 0)) (σ.S.d.aux_sym_4638 ((l • σ.X).h 0)) := (σ.aux_lem_27231 l).aux_sym_1814.aux_sym_10934
  rw [← Φ.nnreal_eq_lem_34, auxDef_10885, eq_of_nnreal_lem_548 _ o (aux_lem_7007 Φ), eq_of_nnreal_lem_548 _ o.symm h.aux_lem_4409.symm]
  exact (o.smul _).box h.aux_lem_6096 (o.of_nnreal_lem_149 (aux_eq_lem_854 _ o (aux_lem_7007 Φ)).1 _)
    (o.of_nnreal_lem_149 (aux_eq_lem_854 _ o h.aux_lem_4409).1 _)
theorem aux_lem_23758 : aux_sym_6440.aux_sym_9799 Φ.b (auxDef_10885 l u) := aux_lem_12181 σ.S.d.toAuxStruct334 h.aux_lem_2482
theorem aux_lem_32787 (δ : aux_sym_4209) : aux_sym_6440.AuxNs5301 (σ.S.d.aux_sym_4638 Φ.b) (σ.S.d.aux_sym_4638 (auxDef_10885 l u)) ((σ.B.aux_sym_8338 δ).f 1) := by
  have o := aux_lem_22008 (σ.B.aux_sym_8338 δ) 1
  have aux_sym_1814 := (σ.aux_lem_27231 l).aux_sym_1814
  have kf : ∀ γ, (σ.B.aux_sym_8338 δ).auxDef_9106 1 ((σ.B.aux_sym_8338 γ).f 0) := fun γ =>
    (σ.B.aux_sym_258 γ δ).of_zmod_lem_89 (aux_lem_23404 1) (by simp) (aux_ne_zero_lem_5 0) (.inl (by simp))
  have aux_sym_2565 : ∀ γ, (σ.B.aux_sym_8338 δ).auxDef_9106 1 ((σ.B.aux_sym_8338 γ).h 0) := fun γ => (σ.B.aux_sym_258 γ δ).aux_lem_11224 _ zero_ne_one
  refine (aux_lem_12258 h.aux_lem_2482 o ?_ ?_).1
  · rw [← Φ.nnreal_eq_lem_34, eq_of_nnreal_lem_548 _ aux_sym_1814.aux_sym_10934 (aux_lem_7007 Φ), h.aux_sym_3452, ← aux_sym_1814.1]
    exact o.aux_lem_29127 (o.aux_lem_29127 (kf _) (aux_sym_2565 _)) (o.aux_sym_5039 (kf _) _)
  · rw [auxDef_10885, eq_of_nnreal_lem_548 _ aux_sym_1814.aux_sym_10934.symm h.aux_lem_4409.symm, h.aux_sym_9084, ← aux_sym_1814.2]
    exact o.aux_lem_29127 (o.aux_lem_29127 (kf _) (aux_sym_2565 _)) (o.aux_sym_5039 (aux_sym_2565 _) _)
theorem aux_lem_17533 {G : AuxNs112 σ.S.src.a} (hc : AuxNs415 σ.X G) (hG : Φ.AuxNs5286 G 0) (hu : G.auxDef_9106 1 u) :
    aux_sym_6440.AuxNs5301 Φ.b (auxDef_10885 l u) (G.f 1) ∧ aux_sym_6440.AuxNs5301 Φ.b (auxDef_10885 l u) (G.h 1) := by
  have hc' : AuxNs415 (l • σ.X) G := by simpa only [AuxNs112.nnreal_eq_lem] using hc.smul l 1
  have o := aux_lem_22008 G 1
  exact aux_lem_12258 h.aux_lem_23758 o (Φ.aux_lem_28757 hc' (hG 2 le_rfl) 0).1
    (o.aux_lem_29127 hu (o.aux_sym_5039 (hc'.aux_lem_11224 G zero_ne_one) _))
theorem aux_le_lem_4614 {z : σ.S.src.M.F} (hf : aux_sym_6129 z ((l • σ.X).f 0) = 0) (hh : aux_sym_6129 z ((l • σ.X).h 0) = 0)
    (h₁ : 0 ≤ aux_sym_6129 z Φ.aux_sym_3452) (h₂ : 0 ≤ aux_sym_6129 z u) : aux_sym_6440.AuxNs5301 Φ.b (auxDef_10885 l u) z ∧ 0 ≤ aux_sym_6129 z (auxDef_10885 l u) := by
  have h₃ := aux_lem_27896 z Φ.aux_sym_3452 ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).f 0)
  have h₄ := aux_lem_27896 z u ((((p : ℝ≥0) + 1) / 2) • (l • σ.X).h 0)
  rw [Φ.nnreal_eq_lem_34, eq_of_nnreal_lem_359, hf, mul_zero, add_zero] at h₃
  rw [eq_of_nnreal_lem_359, hh, mul_zero, add_zero] at h₄
  exact ⟨h.aux_lem_23758.aux_lem_31647 (add_nonneg (h₁.trans h₃) (h₂.trans h₄)), h₂.trans h₄⟩

theorem aux_lem_21090 {T : AuxNs3481 K (AuxNs6406 p)} (E : Ext (σ.S.aux_sym_81 (aux_sym_1669 p auxDef_5722)) T)
    {c : AuxNs1852 (σ.S.src.a.comp (aux_sym_1669 p auxDef_5722)) T.src.a} (hc : aux_sym_3844.AuxNs2751 c.toAuxStruct334 Φ.b (E.i.aux_sym_4638 (auxDef_10885 l u)))
    (hd : ∀ x, aux_sym_6129 (σ.S.d.aux_sym_4638 x) (σ.S.d.aux_sym_4638 Φ.b) ≤ aux_sym_6129 x Φ.b →
      aux_sym_6440.AuxNs5301 (σ.S.d.aux_sym_4638 Φ.b) (σ.S.d.aux_sym_4638 (auxDef_10885 l u)) (σ.S.d.aux_sym_4638 x) → T.d.aux_sym_4638 (c.aux_sym_4638 x) = E.i'.aux_sym_4638 (σ.S.d.aux_sym_4638 x)) :
    T.d.aux_sym_4638 (c.aux_sym_4638 Φ.H₀ ⊞₂ E.i.aux_sym_4638 (auxDef_10885 l u)) = E.i'.aux_sym_4638 ((σ.B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).f 1) := by
  obtain ⟨-, split, prod, -⟩ := σ.aux_lem_5014 h.fld_805 Φ
  have o := h.aux_lem_2482
  have aux_sym_1615 := h.aux_lem_32787 (aux_sym_4209.const l).aux_sym_145
  have aux_sym_1369 : aux_sym_6440.AuxNs5301 (σ.S.d.aux_sym_4638 Φ.b) (σ.S.d.aux_sym_4638 (auxDef_10885 l u)) (σ.S.d.aux_sym_4638 Φ.H₀) :=
    split ▸ o.aux_lem_29127 o.aux_sym_5519 aux_sym_1615
  have e₁ := hd _ prod.le aux_sym_1369
  have e₂ : T.d.aux_sym_4638 (E.i.aux_sym_4638 (auxDef_10885 l u)) = E.i'.aux_sym_4638 (σ.S.d.aux_sym_4638 (auxDef_10885 l u)) := E.comm _
  have aux_sym_6375 : aux_sym_6129 (T.d.aux_sym_4638 (c.aux_sym_4638 Φ.H₀)) (T.d.aux_sym_4638 (E.i.aux_sym_4638 (auxDef_10885 l u))) = aux_sym_6129 (c.aux_sym_4638 Φ.H₀) (E.i.aux_sym_4638 (auxDef_10885 l u)) := by
    rw [e₁, e₂, AuxNs651.aux_sym_4638, AuxNs651.aux_sym_4638, aux_eq_lem_5471, o.aux_eq_lem_14407 aux_sym_1369, prod]
    exact ((hc.aux_sym_2786.aux_eq_lem_14407 (hc.aux_sym_10934 _)).trans (congrArg _ (hc.aux_sym_4277 _))).symm
  refine (aux_eq_lem_12456 T.d.toAuxStruct334 aux_sym_6375.le).trans ?_
  change T.d.aux_sym_4638 _ ⊞₂ T.d.aux_sym_4638 _ = _
  rw [e₁, e₂, AuxNs651.aux_sym_4638, AuxNs651.aux_sym_4638, ← aux_sym_1736, split, aux_sym_7494 (σ.S.d.aux_sym_4638 Φ.b), o.aux_eq_lem_8972 aux_sym_1615]
  rfl

theorem aux_lem_7597 : ∃ (T : AuxNs3481 K (AuxNs6406 p)) (E : Ext (σ.S.aux_sym_81 (aux_sym_1669 p auxDef_5722)) T) (Q : AuxNs6656 T.src.a),
    (∀ v ≠ 0, T.d.aux_sym_4638 (Q.F v) = E.i'.aux_sym_4638 ((σ.B.aux_sym_8338 (aux_sym_4209.const l).aux_sym_145).F (aux_sym_2184 auxDef_5722 v))) ∧
    (p ^ 2 + 1) * aux_sym_2804 (Q.F (e p 0)) ^ 2 ≤ aux_sym_10836 (fun s => Q.F (zmodDef_275 s)) ^ 2 ∧
    (∀ G, AuxNs415 σ.X G → Φ.AuxNs5286 G 0 → G.auxDef_9106 1 u → Q.AuxNs5286 ((G.aux_sym_81 auxDef_5722).aux_decl_668 E.i)) ∧
    ∀ z, aux_sym_6129 z ((l • σ.X).f 0) = 0 → aux_sym_6129 z ((l • σ.X).h 0) = 0 → 0 ≤ aux_sym_6129 z Φ.H₀ → 0 ≤ aux_sym_6129 z Φ.aux_sym_3452 → 0 ≤ aux_sym_6129 z u →
      0 ≤ aux_sym_6129 (E.i.aux_sym_4638 z) (Q.F (e p 0)) := by
  obtain ⟨T, E, c, hc, aux_sym_1626, hd⟩ :=
    aux_le_lem_7466 (σ.S.aux_sym_81 (aux_sym_1669 p auxDef_5722)) Φ.b (auxDef_10885 l u) h.aux_lem_2482 Φ.aux_eq_lem_14750 h.aux_eq_lem_447
  obtain ⟨Q, hQ, -, star, -, hG⟩ := Φ.aux_lem_7597 σ.S.src.one (σ.aux_lem_5014 h.fld_805 Φ).1.le c hc fun g => by
    rw [← E.i.aux_eq_lem_14431, AuxStruct247.aux_eq_lem_15653, h.aux_eq_lem_447]
  refine ⟨T, E, Q, fun v aux_sym_6589 => ?_, star, fun G hc' hK hu => ?_, fun z hf hh h₀ h₁ h₂ => ?_⟩
  · obtain ⟨g, rfl⟩ := aux_lem_16621 aux_sym_6589
    rw [← Q.fld_196 g _ (aux_ne_zero_lem_5 0), T.d.aux_eq_lem_14431, hQ, h.aux_lem_21090 E hc hd, ← E.i'.aux_eq_lem_14431, AuxStruct247.aux_eq_lem_15653, aux_eq_lem_9636 _ g 0]
  · obtain ⟨G', aux_sym_1814, aux_sym_4773⟩ := hG G hK
    obtain ⟨kf, aux_sym_2565⟩ := h.aux_lem_17533 hc' hK hu
    have aux_sym_2110 : c.aux_sym_4638 ((G.aux_sym_81 auxDef_5722).f 0) = E.i.aux_sym_4638 ((G.aux_sym_81 auxDef_5722).f 0) := aux_sym_1626 _ (by rwa [aux_eq_lem_13953])
    have aux_sym_8600 : c.aux_sym_4638 ((G.aux_sym_81 auxDef_5722).h 0) = E.i.aux_sym_4638 ((G.aux_sym_81 auxDef_5722).h 0) := aux_sym_1626 _ (by rwa [aux_eq_lem_2392])
    rwa [AuxNs6656.AuxNs5286, auxDef_9106, auxDef_9106, aux_sym_1814.1, aux_sym_1814.2, aux_sym_2110, aux_sym_8600] at aux_sym_4773
  · obtain ⟨aux_sym_8706, h₃⟩ := h.aux_le_lem_4614 hf hh h₁ h₂
    rw [hQ]
    refine le_trans (add_nonneg ?_ ?_) (aux_lem_27896 _ _ _)
    · rw [← aux_sym_1626 z aux_sym_8706]
      exact h₀.trans (aux_le_lem_5466 c.toAuxStruct334 _ _)
    · rwa [AuxNs651.aux_sym_4638, AuxNs651.aux_sym_4638, aux_eq_lem_5471]
end aux_sym_5838

end aux_sym_4249.aux_sym_1256.AuxNs1594
