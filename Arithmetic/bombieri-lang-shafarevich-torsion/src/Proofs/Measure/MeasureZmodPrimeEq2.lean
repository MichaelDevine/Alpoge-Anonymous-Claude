module

public import Proofs.Measure.MeasurableMeasureIntegrable20
public import Proofs.Measure.MeasureZmodPrime12

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs2598
open aux_sym_10020 AuxNs355 AuxNs112 AuxNs5822

theorem aux_eq_lem_10541 {E : Type*} [MetricSpace E] [aux_sym_10020 E] {x y : E} (h : aux_sym_2804 x ^ 2 ≤ aux_sym_2804 y ^ 2)
    (h' : aux_sym_2804 y ^ 2 ≤ aux_sym_6129 x y) : x = y :=
  dist_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (by linarith [dist_lem x y]) (sq_nonneg _)))

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M N : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M} {b : AuxStruct247 (AuxNs6406 p) N}
section AuxNs5070
variable {X Y A A' C D T : AuxNs112 a}
theorem aux_lem_31552 (h : AuxNs415 X Y) (i j : ℕ) : Y.auxDef_9106 i (X.f j) :=
  h.of_zmod_lem_89 (aux_lem_23404 i) (by simp) (aux_ne_zero_lem_5 j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij])])
theorem aux_lem_8974 (h : AuxNs415 X Y) (i j : ℕ) : Y.auxDef_9106 i (X.h j) :=
  h.of_zmod_lem_146 (aux_lem_23404 i) (by simp) (aux_lem_23404 j) (by
    rcases eq_or_ne i j with rfl | hij
    exacts [.inr ⟨1, by simp⟩, .inl (by simp [hij.symm])])
theorem aux_eq_zero_lem_1203 (h : AuxNs415 X Y) {i j : ℕ} (hij : i ≠ j) : aux_sym_6129 (X.h i) (Y.f j) = 0 := by
  rw [aux_sym_876, h.symm.aux_lem_32212 (aux_lem_23404 i) (aux_ne_zero_lem_5 j)]
  simp [hij]
theorem aux_eq_zero_lem_397 (h : AuxNs415 X Y) {i j : ℕ} (hij : i ≠ j) : aux_sym_6129 (X.f i) (Y.f j) = 0 := by
  have h₁ := (aux_lem_22008 Y j).aux_eq_lem_14407 (aux_lem_31552 h j i)
  rw [aux_sym_876, aux_eq_zero_lem_1203 h.symm hij.symm] at h₁
  exact neg_eq_zero.1 h₁.symm
theorem aux_eq_lem_8723 (hC : AuxNs3724 A D C) (hT : AuxNs3724 A' D T) (i : ℕ) :
    C.f i ⊞₂ T.h i = A.f i ⊞₂ A'.h i := by
  have o := aux_lem_22008 D i
  have aux_sym_5822 := aux_lem_31552 hC.1 i i
  have h_step_13721 := aux_lem_8974 hT.1 i i
  rw [f, AuxNs112.h, hC.F (aux_ne_zero_lem_5 i), hT.H (aux_lem_23404 i),
    ← o.symm.aux_eq_lem_3409 (o.aux_lem_29127 aux_sym_5822 o.aux_sym_5519).symm h_step_13721.symm, aux_sym_7494 _ (A'.h i), ← o.aux_eq_lem_3409 h_step_13721 aux_sym_5822,
    o.aux_eq_lem_8972 (o.aux_lem_29127 h_step_13721 aux_sym_5822), aux_sym_7494]
theorem aux_lem_31138 (h : AuxNs3724 X Y C) (i : AuxNs651 a b) : AuxNs3724 (X.aux_decl_668 i) (Y.aux_decl_668 i) (C.aux_decl_668 i) :=
  ⟨(aux_iff_lem_1316 i).2 h.1, (congrArg i.aux_sym_4638 h.2.1).trans (aux_sym_1736 _ _ _ _),
    (congrArg i.aux_sym_4638 h.2.2).trans (aux_sym_1736 _ _ _ _)⟩
theorem aux_eq_lem_4795 (X : AuxNs112 a) (i : AuxNs651 a b) : (X.aux_decl_668 i).V = i.aux_sym_4638 X.V ∧ (X.aux_decl_668 i).V' = i.aux_sym_4638 X.V' :=
  ⟨(aux_sym_1736 _ _ _ _).symm, (aux_sym_1736 _ _ _ _).symm⟩
theorem aux_eq_lem_10039 {d : AuxNs1852 a b} {X' : AuxNs112 b} (h : d.aux_sym_9908 X X') : d.aux_sym_4638 X.V = X'.V ∧ d.aux_sym_4638 X.V' = X'.V' := by
  have hf := fun i => h.F (aux_ne_zero_lem_5 i)
  have hh := fun i => h.H (aux_lem_23404 i)
  constructor
  · rw [V, V, f, f, f, f, hf, hf]
    exact aux_eq_lem_12456 d.toAuxStruct334 (by rw [X.aux_sym_4337]; exact (hf 0 ▸ hf 1 ▸ X'.aux_sym_4337).le)
  · rw [V', V', AuxNs112.h, AuxNs112.h, AuxNs112.h, AuxNs112.h, hh, hh]
    exact aux_eq_lem_12456 d.toAuxStruct334 (by rw [X.fld_1046]; exact (hh 0 ▸ hh 1 ▸ X'.fld_1046).le)
end AuxNs5070

variable [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] {X : AuxNs112 a} (B : AuxNs6157 X)
def AuxNs2332 (i : ℕ) (u : M.F) : Prop := ∀ δ, (B.aux_sym_8338 δ).auxDef_9106 i u ∧ aux_sym_6129 u ((B.aux_sym_8338 δ).f i) = 0
variable {B} {i j : ℕ} {u v : M.F}
theorem AuxNs2332.aux_eq_zero_lem_959 (h : AuxNs2332 B i u) (δ) : aux_sym_6129 u ((B.aux_sym_8338 δ).h i) = 0 := by
  rw [(aux_lem_22008 _ i).aux_eq_lem_14407 (h δ).1, (h δ).2, neg_zero]
theorem AuxNs2332.box (h : AuxNs2332 B i u) (h' : AuxNs2332 B i v) : AuxNs2332 B i (u ⊞₂ v) := fun δ =>
  ⟨(aux_lem_22008 _ i).aux_lem_29127 (h δ).1 (h' δ).1, by
    rw [aux_sym_876, (aux_lem_22008 _ i).aux_eq_lem_12972 (h δ).1 (h' δ).1, aux_sym_876 _ u, aux_sym_876 _ v, (h δ).2, (h' δ).2, add_zero]⟩
theorem AuxNs2332.smul (h : AuxNs2332 B i u) (t : ℝ≥0) : AuxNs2332 B i (t • u) := fun δ =>
  ⟨(aux_lem_22008 _ i).aux_sym_5039 (h δ).1 t, by rw [aux_sym_1725, (h δ).2, mul_zero]⟩
theorem aux_lem_20862 (B : AuxNs6157 X) (γ) (h : j ≠ i) : AuxNs2332 B i ((B.aux_sym_8338 γ).f j) := fun δ =>
  ⟨aux_lem_31552 (B.aux_sym_258 γ δ) i j, aux_eq_zero_lem_397 (B.aux_sym_258 γ δ) h⟩
theorem aux_lem_1813 (B : AuxNs6157 X) (γ) (h : j ≠ i) : AuxNs2332 B i ((B.aux_sym_8338 γ).h j) := fun δ =>
  ⟨aux_lem_8974 (B.aux_sym_258 γ δ) i j, aux_eq_zero_lem_1203 (B.aux_sym_258 γ δ) h⟩
theorem aux_lem_25638 (B : AuxNs6157 X) (γ γ') (h : j ≠ i) : AuxNs2332 B i (B.aux_sym_5807 γ γ' j) :=
  (aux_lem_20862 B γ h).box (aux_lem_1813 B γ' h)
theorem AuxNs2332.aux_sym_5807 (h : AuxNs2332 B i u) (γ γ') :
    aux_sym_6440.AuxNs5301 (B.aux_sym_5807 γ γ' i) (B.aux_sym_5807 γ' γ i) u ∧ aux_sym_6129 u (B.aux_sym_5807 γ γ' i) = 0 := by
  have ge : ∀ δ δ', 0 ≤ aux_sym_6129 u (B.aux_sym_5807 δ δ' i) := fun δ δ' => by
    simpa only [(h δ).2, h.aux_eq_zero_lem_959 δ', add_zero, AuxNs6157.aux_sym_5807] using aux_lem_27896 u ((B.aux_sym_8338 δ).f i) ((B.aux_sym_8338 δ').h i)
  have le := (B.aux_lem_14124 γ γ' i).aux_le_lem_6218 u
  exact ⟨(B.aux_lem_14124 γ γ' i).aux_lem_31647 (add_nonneg (ge _ _) (ge _ _)), by linarith [ge γ γ', ge γ' γ]⟩
theorem aux_lem_14882 (B : AuxNs6157 X) (γ : aux_sym_4209 (p := p)) (i : ℕ) :
    (B.aux_sym_8338 γ.aux_sym_145).f i ⊞₂ (((p : ℝ≥0) + 1) / 2) • (B.aux_sym_8338 γ).h i = B.aux_sym_5807 γ.auxDef_13334 γ.primeDef_69 i := by
  have hs := (B.smul ((p + 1) / 2) γ (γ.smul ((p + 1) / 2)) fun _ => rfl).H (aux_lem_23404 i)
  rw [AuxNs112.h, ← eq_of_nnreal_lem_58, ← hs]
  refine aux_eq_lem_8723 (D := B.aux_sym_8338 (γ.aux_sym_145.aux_decl_180 γ.auxDef_13334)) (B.add _ _ _ fun μ => ?_) (B.add _ _ _ fun μ => ?_) i
  · exact (add_tsub_cancel_of_le (tsub_le_self : γ.auxDef_13334.1 μ ≤ γ.aux_sym_145.1 μ)).symm
  · change _ = _ - _ + (_ - (_ - _))
    rw [tsub_tsub_eq_min, min_comm, tsub_add_min]
theorem aux_lem_5775 (B : AuxNs6157 X) (γ γ') : a.aux_sym_4638 (primeDef_163 p 0 1) (B.aux_sym_5807 γ γ' 1) = B.aux_sym_5807 γ γ' 0 := by
  rw [AuxNs6157.aux_sym_5807, aux_lem_7942, fld_196 _ _ _ (aux_ne_zero_lem_5 1), fld_2958 _ _ _ (aux_lem_23404 1), aux_eq_lem_15887,
    show _ ∘ₗ _ = _ from aux_eq_lem_14229 0 1 1, Equiv.swap_apply_right, AuxNs6157.aux_sym_5807]

end aux_sym_4249.aux_sym_1256.AuxNs2598
