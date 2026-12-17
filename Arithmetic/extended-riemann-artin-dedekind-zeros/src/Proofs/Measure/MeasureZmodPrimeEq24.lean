module

public import Proofs.Measure.MeasurableMeasureIntegrable98
public import Proofs.Measure.MeasureLinIndepZmod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2598
open aux_sym_10020 AuxNs355 AuxNs112 AuxNs5822
theorem aux_eq_lem_10541 {E : Type*} [MetricSpace E] [aux_sym_10020 E] {x y : E} (h : aux_sym_2804 x ^ 2 ≤ aux_sym_2804 y ^ 2)
    (h' : aux_sym_2804 y ^ 2 ≤ aux_sym_6129 x y) : x = y := by
  rw [aux_sym_6129] at h'
  exact dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
  {b : AuxStruct247 (AuxNs6406 p) N}
section AuxNs5070
variable {X Y A A' C D T : AuxNs112 a}
private theorem aux_lem_8041 (X : AuxNs112 a) (i : ℕ) : aux_sym_6440.aux_sym_9799 (X.f i) (X.h i) :=
  X.aux_sym_1109 (aux_lem_23404 i) (by simp)
theorem aux_lem_31552 (h : AuxNs415 X Y) (i j : ℕ) : Y.auxDef_9106 i (X.f j) :=
  h.of_zmod_lem_89 (aux_lem_23404 i) (by simp) (aux_ne_zero_lem_5 j) <| by
    rcases eq_or_ne i j with rfl | hij; exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij])]
theorem aux_lem_8974 (h : AuxNs415 X Y) (i j : ℕ) : Y.auxDef_9106 i (X.h j) :=
  h.of_zmod_lem_146 (aux_lem_23404 i) (by simp) (aux_lem_23404 j) <| by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, (one_smul _ _).symm⟩, .inl (by simp [hij.symm])]
theorem aux_eq_zero_lem_1203 (h : AuxNs415 X Y) {i j : ℕ} (hij : i ≠ j) : aux_sym_6129 (X.h i) (Y.f j) = 0 := by
  rw [aux_sym_876, h.symm.aux_lem_32212 (aux_lem_23404 i) (aux_ne_zero_lem_5 j)]; simp [hij]
theorem aux_eq_zero_lem_397 (h : AuxNs415 X Y) {i j : ℕ} (hij : i ≠ j) : aux_sym_6129 (X.f i) (Y.f j) = 0 := by
  simpa [h.aux_lem_32212 (aux_lem_23404 j) (aux_ne_zero_lem_5 i), hij.symm] using
    ((aux_lem_8041 Y j).aux_sym_6701 _).1 (aux_lem_31552 h j i)
theorem aux_eq_lem_8723 (hC : AuxNs3724 A D C) (hT : AuxNs3724 A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := aux_lem_8041 D i
  rw [show C.f i = _ from hC.F (aux_ne_zero_lem_5 i), show T.h i = _ from hT.H (aux_lem_23404 i)]
  have hx := aux_lem_31552 hC.1 i i
  have hy := aux_lem_8974 hT.1 i i
  rw [← o.symm.aux_eq_lem_3409 (o.aux_lem_29127 hx o.aux_sym_5519).symm hy.symm, aux_sym_7494 (A.f i ⊞₂ D.f i),
    ← o.aux_eq_lem_3409 hy hx, o.aux_eq_lem_8972 (o.aux_lem_29127 hy hx), aux_sym_7494]
theorem aux_lem_31138 (h : AuxNs3724 X Y C) (i : AuxNs651 a b) : AuxNs3724 (X.aux_decl_668 i) (Y.aux_decl_668 i) (C.aux_decl_668 i) :=
  ⟨(aux_iff_lem_1316 i).2 h.1, (congrArg i.aux_sym_4638 h.2.1).trans (aux_sym_1736 i.hom (i.aux_sym_6360 Unit) _ _),
    (congrArg i.aux_sym_4638 h.2.2).trans (aux_sym_1736 i.hom (i.aux_sym_6360 Unit) _ _)⟩
theorem aux_eq_lem_4795 (X : AuxNs112 a) (i : AuxNs651 a b) :
    (X.aux_decl_668 i).V = i.aux_sym_4638 X.V ∧ (X.aux_decl_668 i).V' = i.aux_sym_4638 X.V' :=
  ⟨(aux_sym_1736 i.hom (i.aux_sym_6360 Unit) _ _).symm, (aux_sym_1736 i.hom (i.aux_sym_6360 Unit) _ _).symm⟩
theorem aux_eq_lem_10039 {d : AuxNs1852 a b} {X' : AuxNs112 b} (h : d.aux_sym_9908 X X') :
    d.aux_sym_4638 X.V = X'.V ∧ d.aux_sym_4638 X.V' = X'.V' := by
  have f₁ : X'.f 1 = d.aux_sym_4638 (X.f 1) := h.F (aux_ne_zero_lem_5 1)
  have h₁ : X'.h 1 = d.aux_sym_4638 (X.h 1) := h.H (aux_lem_23404 1)
  exact ⟨(aux_eq_lem_12456 d.toAuxStruct334 ((congrArg₂ aux_sym_6129 h.1 f₁).symm.trans
    (X'.aux_sym_4337.trans X.aux_sym_4337.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.1 f₁).symm,
    (aux_eq_lem_12456 d.toAuxStruct334 ((congrArg₂ aux_sym_6129 h.2 h₁).symm.trans
    (X'.fld_1046.trans X.fld_1046.symm)).le).trans (congrArg₂ (· ⊞₂ ·) h.2 h₁).symm⟩

end AuxNs5070

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : AuxNs112 a}
  (B : AuxNs6157 X)
def AuxNs2332 (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.aux_sym_8338 δ).auxDef_9106 i u ∧ aux_sym_6129 u ((B.aux_sym_8338 δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem AuxNs2332.aux_eq_zero_lem_959 (h : AuxNs2332 B i u) (δ) : aux_sym_6129 u ((B.aux_sym_8338 δ).h i) = 0 := by
  rw [(aux_lem_8041 (B.aux_sym_8338 δ) i).aux_eq_lem_14407 (h δ).1, (h δ).2, neg_zero]
theorem AuxNs2332.box (h : AuxNs2332 B i u) (h' : AuxNs2332 B i v) : AuxNs2332 B i (u ⊞₂ v) := fun δ => by
  have o := aux_lem_8041 (B.aux_sym_8338 δ) i
  refine ⟨o.aux_lem_29127 (h δ).1 (h' δ).1, ?_⟩
  rw [aux_sym_876, o.aux_eq_lem_12972 (h δ).1 (h' δ).1, aux_sym_876, (h δ).2, aux_sym_876, (h' δ).2, add_zero]
theorem AuxNs2332.smul (h : AuxNs2332 B i u) (t : ℝ≥0) : AuxNs2332 B i (t • u) := fun δ =>
  ⟨(aux_lem_8041 (B.aux_sym_8338 δ) i).aux_sym_5039 (h δ).1 t, by rw [aux_sym_1725, (h δ).2, mul_zero]⟩
theorem aux_lem_20862 (B : AuxNs6157 X) (γ) (h : j ≠ i) : AuxNs2332 B i ((B.aux_sym_8338 γ).f j) := fun δ =>
  ⟨aux_lem_31552 (B.aux_sym_258 γ δ) i j, aux_eq_zero_lem_397 (B.aux_sym_258 γ δ) h⟩
theorem aux_lem_1813 (B : AuxNs6157 X) (γ) (h : j ≠ i) : AuxNs2332 B i ((B.aux_sym_8338 γ).h j) := fun δ =>
  ⟨aux_lem_8974 (B.aux_sym_258 γ δ) i j, aux_eq_zero_lem_1203 (B.aux_sym_258 γ δ) h⟩
theorem aux_lem_25638 (B : AuxNs6157 X) (γ γ') (h : j ≠ i) : AuxNs2332 B i (B.aux_sym_5807 γ γ' j) :=
  (aux_lem_20862 B γ h).box (aux_lem_1813 B γ' h)
theorem AuxNs2332.aux_sym_5807 (h : AuxNs2332 B i u) (γ γ') :
    aux_sym_6440.AuxNs5301 (B.aux_sym_5807 γ γ' i) (B.aux_sym_5807 γ' γ i) u ∧ aux_sym_6129 u (B.aux_sym_5807 γ γ' i) = 0 := by
  have o' := (aux_lem_8041 (B.aux_sym_8338 γ') i).symm
  have k₁ := (aux_lem_31552 (B.aux_sym_258 γ γ') i i).symm
  refine ⟨?_, ?_⟩
  · rw [AuxNs6157.aux_sym_5807, AuxNs6157.aux_sym_5807, aux_sym_7494 ((B.aux_sym_8338 γ').f i)]
    exact o'.aux_lem_9525 (aux_lem_8041 _ i) k₁ (aux_lem_8974 (B.aux_sym_258 γ γ') i i).symm (h γ').1.symm (h γ).1
  · rw [AuxNs6157.aux_sym_5807, o'.aux_lem_27896 k₁ (h γ').1.symm, (h γ).2, h.aux_eq_zero_lem_959, add_zero]
theorem aux_lem_14882 (B : AuxNs6157 X) (γ : aux_sym_4209 (p := p)) (i : ℕ) :
    (B.aux_sym_8338 γ.aux_sym_145).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.aux_sym_8338 γ).h i = B.aux_sym_5807 γ.auxDef_13334 γ.primeDef_69 i := by
  have hC := B.add γ.auxDef_13334 (γ.aux_sym_145.aux_decl_180 γ.auxDef_13334) γ.aux_sym_145 fun _ =>
    (add_tsub_cancel_of_le tsub_le_self).symm
  have hT := B.add γ.primeDef_69 (γ.aux_sym_145.aux_decl_180 γ.auxDef_13334) (γ.smul ((p + 1) / 2)) fun μ => by
    change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
  rw [← eq_of_nnreal_lem_58, ← (B.smul _ γ (γ.smul _) fun _ => rfl).H (aux_lem_23404 i), aux_eq_lem_8723 hC hT i]
  rfl
theorem aux_lem_5775 (B : AuxNs6157 X) (γ γ') :
    a.aux_sym_4638 (primeDef_163 p 0 1) (B.aux_sym_5807 γ γ' 1) = B.aux_sym_5807 γ γ' 0 := by
  have hf : a.aux_sym_4638 (primeDef_163 p 0 1) ((B.aux_sym_8338 γ).f 1) = (B.aux_sym_8338 γ).f 0 := by
    rw [(B.aux_sym_8338 γ).fld_196 _ _ (aux_ne_zero_lem_5 1), aux_eq_lem_15887, Equiv.swap_apply_right]
  have hh : a.aux_sym_4638 (primeDef_163 p 0 1) ((B.aux_sym_8338 γ').h 1) = (B.aux_sym_8338 γ').h 0 :=
    ((B.aux_sym_8338 γ').fld_2958 _ _ (aux_lem_23404 1)).trans
      (congrArg _ ((aux_eq_lem_14229 0 1 1).trans (by rw [Equiv.swap_apply_right])))
  rw [AuxNs6157.aux_sym_5807, AuxNs6157.aux_sym_5807, aux_lem_7942, hf, hh]

end aux_sym_4249.aux_sym_1256.AuxNs2598
