module

public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ Θ : Type}

theorem convex_measure_prop_of_bij_lem_18 [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) {f : Γ → Δ}
    (hf : Function.Bijective f) :
    MatrixLinearNs1134 (f ∘ E) :=
  h.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective f hf))
theorem convex_measure_exists_lem_434 (Z : towerBound → Γ) (f : Γ → Δ) : IsConvexMeasureEqPred184 (f ∘ Z) Z :=
  CombinatoricsGraphNs104.convex_measure_exists_lem_434 Z f
theorem convex_measure_eq_lem_7102 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 Z Z') :=
  CombinatoricsGraphNs104.convex_measure_eq_lem_7102 Z Z'
theorem inj_eq_lem_156 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z' (mvpoly_poly_eq_lem_28 Z Z') :=
  CombinatoricsGraphNs104.inj_eq_lem_156 Z Z'
theorem convex_measure_eq_of_inj_lem {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) :
    B.Is (f ∘ Z) := by
  rw [WittSubspaceNs122.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem convex_measure_eq_lem_584 {B : WittSubspaceNs122} {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : B.Is Z) (h' : IsConvexMeasureEqPred184 Z' Z) :
    B.IsConvexMeasureLePred136 Z' := by
  rw [WittSubspaceNs122.IsConvexMeasureLePred136, ← h]
  exact convex_measure_le_lem_230 h'
theorem convex_measure_eq_lem_4428 {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.Is Z) {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) : B.ArtinGaloisNs2186 y :=
  hy.on h.ge
structure GeneralPosition [Fintype Γ] (I : Finset CombinatoricsGraphNs16) (e : towerBound → Γ) : Prop where
  deriv_norm_eventually_lem : MatrixLinearNs1134 e
  is : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).Is e

namespace GeneralPosition
variable [Fintype Γ] [Fintype Δ] {I J : Finset CombinatoricsGraphNs16} {e : towerBound → Γ} {w : towerBound → Δ}
theorem matrix_linear_eq_of_finrank_lem (h : GeneralPosition I e) : DependsOn e (I : Set CombinatoricsGraphNs16) :=
  CombinatoricsGraphNs104.card_eq_lem_652 h.is
theorem mvpoly_poly_val_le_lem (h : GeneralPosition I e) (h' : GeneralPosition J w) (hd : Disjoint I J) : Indep e w :=
  convex_measure_prop_of_disjoint_lem_2 h.matrix_linear_eq_of_finrank_lem h'.matrix_linear_eq_of_finrank_lem hd
theorem mvpoly_poly_eq_lem_28 (h : GeneralPosition I e) (h' : GeneralPosition J w) (hd : Disjoint I J) : GeneralPosition (I ∪ J) (mvpoly_poly_eq_lem_28 e w) :=
  ⟨convex_measure_iff_lem_102.2 ⟨h.deriv_norm_eventually_lem, h'.deriv_norm_eventually_lem, h.mvpoly_poly_val_le_lem h' hd⟩, by
    rw [CombinatoricsGraphNs104.convex_measure_iff_lem_158, convex_measure_eq_lem_7580, CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 h.is,
      CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 h'.is, convex_measure_eq_lem_2564]⟩
theorem convex_measure_eq_of_bij_lem (h : GeneralPosition I e) {f : Γ → Δ} (hf : Function.Bijective f) : GeneralPosition I (f ∘ e) :=
  ⟨convex_measure_prop_of_bij_lem_18 h.deriv_norm_eventually_lem hf, convex_measure_eq_of_inj_lem h.is hf.injective⟩
theorem convex_measure_prop_lem_1182 (h : GeneralPosition I e) {y : W.M.F} (hy : ConvexMeasureConeNs2 e y) : ConvexMeasureConeNs26 I y :=
  hy.convex_measure_prop_lem_1182 h.matrix_linear_eq_of_finrank_lem
theorem convex_measure_eq_of_disjoint_lem_68 (h' : GeneralPosition J w) (hd : Disjoint I J) : convexMeasureDef_424 W I = IsMvpolyPolyIdealEqZeroPred12 W w ⊞₂ convexMeasureDef_424 W (I ∪ J) := by
  rw [PlacedTensorLiouville.MatrixLinearNs370.convex_measure_eq_of_disjoint_lem_68 hd]
  show W.F _ ⊞₂ _ = W.F _ ⊞₂ _
  rw [CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 h'.is]
  rfl
end GeneralPosition

private theorem convex_measure_prop_lem_918 {S : Finset CombinatoricsGraphNs16} {z : towerBound → Γ} (hz : (WittSubspaceNs122.core_arithmetic_le_lem_6 S).Is z) {g : convexMeasureDef_312}
    (hg : convex_measure_eq_lem_1760 g z = z) : (WittSubspaceNs122.mk g S).Is z := by
  show Setoid.ker z = ConvexMeasureNs106.move g.1 (coreArithmeticDef_826 S)
  rw [← CombinatoricsGraphNs104.convex_measure_iff_lem_158.1 hz, ← convex_measure_eq_lem_5010, hg]

private theorem convex_measure_eq_of_disjoint_lem_20 [Fintype Δ] {S₁ S₂ S : Finset CombinatoricsGraphNs16} (hd : Disjoint S₁ S₂)
    (hS : S₁ ∪ S₂ = S) {g : convexMeasureDef_312} (hg : Renaming g.1 S) {z : towerBound → Δ} (hz : GeneralPosition S₂ z) :
    (WittSubspaceNs122.mk g S₁).mvpoly_poly_eq_lem_14 W = IsMvpolyPolyIdealEqZeroPred12 W (convex_measure_eq_lem_1760 g z) ⊞₂ convexMeasureDef_424 W S := by
  have hn : g • convexMeasureDef_424 W S = convexMeasureDef_424 W S :=
    (WittSubspaceNs122.convex_measure_eq_lem_6070 (B := ⟨g, S⟩) (B' := WittSubspaceNs122.core_arithmetic_le_lem_6 S) hg.convex_measure_eq_lem_6970.2).trans (one_smul _ _)
  show g • convexMeasureDef_424 W S₁ = _
  rw [hz.convex_measure_eq_of_disjoint_lem_68 hd, hS, convex_measure_eq_lem_3814, convex_measure_eq_lem_5350 g hz.deriv_norm_eventually_lem.1, hn]

private theorem artin_galois_eq_lem_7100 [Fintype Δ] {S : Finset CombinatoricsGraphNs16} {Z : towerBound → Δ} (h : GeneralPosition S Z) (F : Δ ≃ Δ) :
    ∃ g : convexMeasureDef_312, Renaming g.1 S ∧ convex_measure_eq_lem_1760 g Z = F ∘ Z :=
  MatrixLinearNs370.conj h.matrix_linear_eq_of_finrank_lem (CombinatoricsGraphNs104.convex_measure_prop_lem_664 h.matrix_linear_eq_of_finrank_lem (CombinatoricsGraphNs104.convex_measure_exists_lem_434 Z F))
    (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 h.deriv_norm_eventually_lem (h.deriv_norm_eventually_lem.comp (convex_measure_eq_lem_4216 F)))

variable [W.IsDense]

theorem convex_measure_eq_lem_7378 {B : WittSubspaceNs122} {z : towerBound → Γ} {z' : towerBound → Δ} (h : Indep z z') (hz : B.IsConvexMeasureLePred136 z)
    (hz' : B.IsConvexMeasureLePred136 z') :
    IsMvpolyPolyIdealEqZeroPred12 W z ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W z' ⊞₂ B.mvpoly_poly_eq_lem_14 W) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 z z') ⊞₂ B.mvpoly_poly_eq_lem_14 W := by
  rw [(convex_measure_eq_zero_lem_1022 h).1, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_12 B) (convex_measure_eq_zero_lem_62 ((convex_measure_eq_lem_6708 h.1).on hz)).symm
    (convex_measure_eq_zero_lem_62 ((convex_measure_eq_lem_6708 h.2.1).on hz')).symm]
theorem convex_measure_eq_lem_928 {B : WittSubspaceNs122} {x y : W.M.F} (hx : B.ArtinGaloisNs2186 x) (hy : B.ArtinGaloisNs2186 y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.mvpoly_poly_eq_lem_14 W) = (x ⊞₂ θ • y) ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W := by
  rw [convex_measure_eq_lem_5054]
  exact (CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (CoreArithmeticNs3666.convex_measure_eq_zero_lem_706 (convex_measure_eq_zero_lem_12 B) θ) ((convex_measure_eq_zero_lem_62 hx).symm.abs_eq_lem_10 θ)
    (((convex_measure_eq_zero_lem_62 hy).symm.smul θ).abs_eq_lem_10 θ)).symm
variable [Fintype Γ] [AddCommGroup Γ]
structure ConvexMeasureNs862 (θ : ℝ≥0) (M P : (towerBound → Γ) → W.M.F) : Prop where
  zmod_le_lem_104 : ConvexMeasureStruct116 M
  IsPrimeCardLePred : ConvexMeasureStruct116 P
  sum : ∀ e, MatrixLinearNs1134 e → P e ⊞₂ M e = θ • IsMvpolyPolyIdealEqZeroPred12 W e
  le : Le M fun e => θ • IsMvpolyPolyIdealEqZeroPred12 W e
  neg : ∀ e, MatrixLinearNs1134 e → M (fun ω => -e ω) = M e

def IsDisjointExistsPred8 (W : ConvexMeasureNs210 K) (I : Finset CombinatoricsGraphNs16) (e w : towerBound → Γ) : W.M.F :=
  IsMvpolyPolyIdealEqZeroPred12 W (fun ω => e ω + w ω) ⊞₂ convexMeasureDef_424 W I

variable {θ : ℝ≥0} {M P : (towerBound → Γ) → W.M.F} {I J J' : Finset CombinatoricsGraphNs16} {e w w' : towerBound → Γ}

omit [W.IsDense] in
private theorem convex_measure_eq_of_disjoint_lem_14 (he : GeneralPosition I e) (hw : GeneralPosition J w) (hd : Disjoint I J) :
    ConvexMeasureConeNs26 (I ∪ J) (IsMvpolyPolyIdealEqZeroPred12 W fun ω => e ω + w ω) :=
  have f := CombinatoricsGraphNs104.convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 e w) fun p : Γ × Γ => p.1 + p.2
  (he.mvpoly_poly_eq_lem_28 hw hd).convex_measure_prop_lem_1182 ((convex_measure_eq_lem_6708 ((he.mvpoly_poly_eq_lem_28 hw hd).deriv_norm_eventually_lem.1.convex_measure_eq_lem_7476 f)).mono f)

private theorem convex_measure_eq_of_disjoint_lem_24 (he : GeneralPosition I e) (hw : GeneralPosition J w) (hw' : GeneralPosition J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (matrix_eq_zero_lem_168 : Disjoint J J') {g : convexMeasureDef_312} (hg : Renaming g.1 (J ∪ J' ∪ I))
    (ge : convex_measure_eq_lem_1760 g e = fun ω => e ω + w ω + w' ω) (h_step_hyp_29190 : convex_measure_eq_lem_1760 g w' = w') :
    (WittSubspaceNs122.mk g J).mvpoly_poly_eq_lem_14 W = IsDisjointExistsPred8 W (I ∪ J) e w := by
  have h₂ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', matrix_eq_zero_lem_168⟩
  rw [convex_measure_eq_of_disjoint_lem_20 (Finset.disjoint_union_right.2 ⟨hd.symm, matrix_eq_zero_lem_168⟩) (by ext; simp; tauto) hg
    (he.mvpoly_poly_eq_lem_28 hw' hd')]
  show IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_1760 g e) (convex_measure_eq_lem_1760 g w')) ⊞₂ _ = _
  rw [ge, h_step_hyp_29190, IsDisjointExistsPred8, GeneralPosition.convex_measure_eq_of_disjoint_lem_68 hw' h₂, show I ∪ J ∪ J' = J ∪ J' ∪ I by ext; simp; tauto,
    ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (abs_eq_lem_516 (disjoint_eq_lem_36 _))
      (convex_measure_eq_lem_526 (disjoint_eq_lem_36 _) ((convex_measure_eq_of_disjoint_lem_14 he hw hd).mono ?_).polynomial_rings_prop_lem_2038).symm
      (convex_measure_eq_lem_526 (disjoint_eq_lem_36 _) ((hw'.convex_measure_prop_lem_1182 (convex_measure_eq_lem_6708 hw'.deriv_norm_eventually_lem.1)).mono ?_).polynomial_rings_prop_lem_2038).symm,
    ← (convex_measure_eq_zero_lem_1022 (((he.mvpoly_poly_eq_lem_28 hw hd).mvpoly_poly_val_le_lem hw' h₂).mono
      (CombinatoricsGraphNs104.convex_measure_exists_lem_434 _ fun p : Γ × Γ => p.1 + p.2) (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17244 _))).1]
  · congr 1
    exact convex_measure_eq_lem_5488 (CombinatoricsGraphNs104.convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 _ w') fun p : Γ × Γ => (p.1 + p.2, p.2))
      fun x y h => by
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
        exact ⟨by simpa [h.2] using h.1, h.2⟩
  all_goals intro x hx; simp at hx ⊢; tauto

omit [W.IsDense] in
private theorem convex_measure_le_lem_1534 (he : GeneralPosition I e) (hw : GeneralPosition J w) (hd : Disjoint I J) :
    ∃ B : WittSubspaceNs122, B.Is e ∧ B.mvpoly_poly_eq_lem_14 W = IsDisjointExistsPred8 W (I ∪ J) e w := by
  obtain ⟨g, hg, h⟩ := artin_galois_eq_lem_7100 (he.mvpoly_poly_eq_lem_28 hw hd) (Equiv.prodShear (Equiv.refl Γ) Equiv.addLeft)
  exact ⟨_, convex_measure_prop_lem_918 he.is (congrArg (Prod.fst ∘ ·) h),
    (convex_measure_eq_of_disjoint_lem_20 hd rfl hg hw).trans
      (congrArg (IsMvpolyPolyIdealEqZeroPred12 W · ⊞₂ convexMeasureDef_424 W (I ∪ J)) (congrArg (Prod.snd ∘ ·) h))⟩

omit [W.IsDense] in
theorem convex_measure_eq_of_disjoint_lem (he : GeneralPosition I e) (hw : GeneralPosition J w) (hd : Disjoint I J) :
    (∃ B : WittSubspaceNs122, B.Is e ∧ B.mvpoly_poly_eq_lem_14 W = IsDisjointExistsPred8 W (I ∪ J) e w) ∧
      ∃ B : WittSubspaceNs122, B.Is w ∧ B.mvpoly_poly_eq_lem_14 W = IsDisjointExistsPred8 W (I ∪ J) e w := by
  refine ⟨convex_measure_le_lem_1534 he hw hd, ?_⟩
  simpa only [IsDisjointExistsPred8, add_comm (w _), Finset.union_comm J I] using convex_measure_le_lem_1534 (W := W) hw he hd.symm
omit [W.IsDense] in
theorem convex_measure_prop_of_disjoint_lem_10 (he : GeneralPosition I e) (hw : GeneralPosition J w) (hd : Disjoint I J) :
    ConvexMeasureConeNs26 (I ∪ J) (IsDisjointExistsPred8 W (I ∪ J) e w) :=
  (closed_disjoint_abs_exists_lem (I ∪ J)).1.box _ (convex_measure_eq_of_disjoint_lem_14 he hw hd) _ (convex_measure_exists_lem_350 (ConvexMeasureNs406.convex_measure_eq_lem_4354 le_top))
theorem ConvexMeasureNs862.swap (h : ConvexMeasureNs862 θ M P) (he : GeneralPosition I e) (hw : GeneralPosition J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J) e w = M w ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J) e w := by
  have k := h.le (fun ω => -e ω) (fun ω => e ω + w ω) ((he.mvpoly_poly_eq_lem_28 hw hd).deriv_norm_eventually_lem.comp
    (convex_measure_eq_lem_4216 (Equiv.prodShear (Equiv.neg Γ) Equiv.addLeft)))
  simp only [neg_add_cancel_left, h.neg e he.deriv_norm_eventually_lem] at k
  unfold IsDisjointExistsPred8
  rw [← disjoint_eq_lem_66, convex_measure_eq_lem_928
    (convex_measure_iff_lem_40.2 ((he.convex_measure_prop_lem_1182 (h.zmod_le_lem_104.eqv.polynomial_rings_exists_lem he.deriv_norm_eventually_lem)).mono Finset.subset_union_left))
    (convex_measure_iff_lem_40.2 (convex_measure_eq_of_disjoint_lem_14 he hw hd)), convex_measure_eq_lem_928
    (convex_measure_iff_lem_40.2 ((hw.convex_measure_prop_lem_1182 (h.zmod_le_lem_104.eqv.polynomial_rings_exists_lem hw.deriv_norm_eventually_lem)).mono Finset.subset_union_right))
    (convex_measure_iff_lem_40.2 (convex_measure_eq_of_disjoint_lem_14 he hw hd)), ← k]
theorem ConvexMeasureNs862.matrix_linear_eq_lem_3368 (h : ConvexMeasureNs862 θ M P) (hw : MatrixLinearNs1134 w) {B : WittSubspaceNs122} (hB : B.Is w) :
    (M w ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) ⊞₂ P w = 0 ∧ ConvexMeasureConeNs14 (M w ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) ∧ B.ArtinGaloisNs2186 (M w ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) := by
  have complex_analytic_eq_lem_858 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_706 (convex_measure_eq_zero_lem_12 (W := W) B) θ
  have matrix_linear_eq_of_matrix_lem_454 := (h.zmod_le_lem_104.eqv.polynomial_rings_exists_lem hw).on hB.ge
  have h₀ : (M w ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) ⊞₂ P w = 0 := by
    rw [convex_measure_eq_lem_5090 _ (P w), ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 complex_analytic_eq_lem_858
      ((convex_measure_eq_zero_lem_62 ((h.IsPrimeCardLePred.eqv.polynomial_rings_exists_lem hw).on hB.ge)).symm.abs_eq_lem_10 θ) ((convex_measure_eq_zero_lem_62 matrix_linear_eq_of_matrix_lem_454).symm.abs_eq_lem_10 θ),
      h.sum w hw, ← hB.top (W := W), convex_measure_eq_lem_5090, complex_analytic_eq_lem_858]
  refine ⟨h₀, fun p hp => ?_,
    (closed_abs_eq_lem_8 B).1.box _ matrix_linear_eq_of_matrix_lem_454 _ ((closed_abs_eq_lem_8 B).1.smul θ _ (WittSubspaceNs122.matrix_linear_eq_lem_3086 B).2)⟩
  simpa [h₀, convex_measure_eq_lem_500 p, (h.IsPrimeCardLePred.coreArithmeticDef_824 w hw).convex_measure_eq_zero_lem_634 ((h.IsPrimeCardLePred.eqv.polynomial_rings_exists_lem hw).convex_measure_eq_lem_4508 hw.1) hp] using
    convex_measure_le_lem_3684 p (M w ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) (P w)
theorem ConvexMeasureNs862.matrix_linear_eq_zero_lem_1342 (h : ConvexMeasureNs862 θ M P) (he : GeneralPosition I e) (hw : GeneralPosition J w) (hw' : GeneralPosition J' w')
    (hd : Disjoint I J) (hd' : Disjoint I J') (matrix_eq_zero_lem_168 : Disjoint J J') :
    tensorLiouvilleDef_126 (M e ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J') e w') (M e ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J) e w) = 0 ∧
      tensorLiouvilleDef_126 (M e ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J') e w') (P w) = 0 := by
  obtain ⟨g, hg, hc⟩ := artin_galois_eq_lem_7100 ((hw.mvpoly_poly_eq_lem_28 hw' matrix_eq_zero_lem_168).mvpoly_poly_eq_lem_28 he (Finset.disjoint_union_left.2
    ⟨hd.symm, hd'.symm⟩)) (Equiv.prodShear (Equiv.refl _) fun p : Γ × Γ =>
      (Equiv.addRight p.1).trans (Equiv.addRight p.2))
  have ge : convex_measure_eq_lem_1760 g e = fun ω => e ω + w ω + w' ω := congrArg (Prod.snd ∘ ·) hc
  have convexMeasureDef_860 : convex_measure_eq_lem_1760 g w = w := congrArg (Prod.fst ∘ Prod.fst ∘ ·) hc
  have h_step_hyp_29190 : convex_measure_eq_lem_1760 g w' = w' := congrArg (Prod.snd ∘ Prod.fst ∘ ·) hc
  rw [h.swap he hw hd, h.swap he hw' hd', ← convex_measure_eq_of_disjoint_lem_24 he hw hw' hd hd' matrix_eq_zero_lem_168 hg ge h_step_hyp_29190,
    ← convex_measure_eq_of_disjoint_lem_24 he hw' hw hd' hd matrix_eq_zero_lem_168.symm (Finset.union_comm J J' ▸ hg)
      (ge.trans (funext fun ω => add_right_comm _ _ _)) convexMeasureDef_860]
  have o := h.matrix_linear_eq_lem_3368 hw.deriv_norm_eventually_lem (convex_measure_prop_lem_918 hw.is convexMeasureDef_860)
  have o' := h.matrix_linear_eq_lem_3368 hw'.deriv_norm_eventually_lem (convex_measure_prop_lem_918 hw'.is h_step_hyp_29190)
  have sp := (convex_measure_prop_of_disjoint_lem_22 g matrix_eq_zero_lem_168).symm
  exact ⟨disjoint_eq_zero_lem_6 o'.2.1 o'.2.2 (sp.convex_measure_eq_lem_2674 o.2.2),
    disjoint_eq_zero_lem_6 o'.2.1 o'.2.2 (sp.convex_measure_eq_lem_2674 ((h.IsPrimeCardLePred.eqv.polynomial_rings_exists_lem hw.deriv_norm_eventually_lem).on (convex_measure_prop_lem_918 hw.is convexMeasureDef_860).ge))⟩
theorem ConvexMeasureNs862.IsPolynomialRingsExistsPred102 (h : ConvexMeasureNs862 θ M P) (he : GeneralPosition I e) {J : ℕ → Finset CombinatoricsGraphNs16} {w : ℕ → towerBound → Γ}
    (hw : ∀ i, GeneralPosition (J i) (w i)) (hd : ∀ i, Disjoint I (J i))
    (matrix_eq_zero_lem_168 : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : ConvexMeasureConeNs2 e ξ) (hip : θ * tensorLiouvilleDef_126 ξ (IsMvpolyPolyIdealEqZeroPred12 W e) ≤ tensorLiouvilleDef_126 ξ (M e)) (n : ℕ) :
    norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 (fun i => (ξ ⊞₂ M e) ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J i) e (w i)) n) ^ 2 ≤
            norm_integral_eq_of_measurable_lem ξ ^ 2 + norm_integral_eq_of_measurable_lem (P e) ^ 2 / (n + 1) ∧
      dist (IsPolynomialRingsExistsPred102 (fun i => (ξ ⊞₂ M e) ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤
        norm_integral_eq_of_measurable_lem (P e) ^ 2 / (n + 1) := by
  have h_eq_hyp_3362 : ∀ i, (M e ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, hn⟩ := (convex_measure_eq_of_disjoint_lem (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← hn]
    exact (h.matrix_linear_eq_lem_3368 (hw i).deriv_norm_eventually_lem hB).1
  have hP : ∀ i, tensorLiouvilleDef_126 ξ (P (w i)) = 0 := fun i => (convex_measure_eq_lem_500 _ _).trans (convex_measure_eq_zero_lem_192
    (he.mvpoly_poly_val_le_lem (hw i) (hd i)).symm (h.IsPrimeCardLePred.coreArithmeticDef_824 _ (hw i).deriv_norm_eventually_lem) (h.IsPrimeCardLePred.eqv.polynomial_rings_exists_lem (hw i).deriv_norm_eventually_lem) hξ)
  have hm : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J i) e (w i) =
      ξ ⊞₂ (M e ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J i) e (w i)) ∧
        0 ≤ tensorLiouvilleDef_126 ξ (M e ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J i) e (w i)) := fun i => by
    obtain ⟨B, hB, hn⟩ := (convex_measure_eq_of_disjoint_lem (W := W) he (hw i) (hd i)).1
    have complex_analytic_eq_lem_858 := CoreArithmeticNs3666.convex_measure_eq_zero_lem_706 (convex_measure_eq_zero_lem_12 (W := W) B) θ
    have h_eq_hyp_5334 := (convex_measure_eq_zero_lem_62 (hξ.on hB.ge)).symm.abs_eq_lem_10 θ
    have pM := (convex_measure_eq_zero_lem_62 ((h.zmod_le_lem_104.eqv.polynomial_rings_exists_lem he.deriv_norm_eventually_lem).on hB.ge)).symm.abs_eq_lem_10 θ
    have e₁ := h_eq_hyp_5334.symm
    rw [CoreArithmeticNs3666.ConvexMeasureNs1122, convex_measure_eq_lem_5064, hB.top] at e₁
    rw [← hn, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 complex_analytic_eq_lem_858 pM h_eq_hyp_5334]
    exact ⟨CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 complex_analytic_eq_lem_858 h_eq_hyp_5334 pM, by linarith⟩
  rw [funext fun i => (hm i).1]
  refine convex_measure_le_lem_3288 (P := fun i => P (w i)) h_eq_hyp_3362 (fun i => ⟨le_antisymm ?_ (hm i).2, hP i⟩)
    (fun i i' coeff_ne_zero_of_val_lem => h.matrix_linear_eq_zero_lem_1342 he (hw i) (hw i') (hd i) (hd i') (matrix_eq_zero_lem_168 i i' (Ne.symm coeff_ne_zero_of_val_lem)))
    (fun i => ?_) n
  · have h₁ := convex_measure_le_lem_3684 ξ (M e ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J i) e (w i)) (P (w i))
    rw [h_eq_hyp_3362 i, hP i, convex_measure_eq_zero_lem_128] at h₁
    linarith
  · obtain ⟨g, hg⟩ := conj' he.deriv_norm_eventually_lem.1 (hw i).deriv_norm_eventually_lem.1
      (CombinatoricsGraphNs104.core_arithmetic_eq_lem_17486 he.deriv_norm_eventually_lem (hw i).deriv_norm_eventually_lem)
    rw [← (CoreArithmeticNs3666.convex_measure_eq_lem_916 (h_eq_hyp_3362 i)).1, ← hg, ← h.IsPrimeCardLePred.eqv g e he.deriv_norm_eventually_lem, norm_integral_eq_of_measurable_lem, norm_integral_eq_of_measurable_lem,
      ← dist_smul g (P e) 0, convex_measure_eq_zero_lem_972]
end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
