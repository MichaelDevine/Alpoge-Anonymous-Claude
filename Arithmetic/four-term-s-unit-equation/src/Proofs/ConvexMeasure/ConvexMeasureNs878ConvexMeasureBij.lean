module

public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ Δ Θ : Type}

theorem convex_measure_prop_of_bij_lem_18 [Fintype Γ] [Fintype Δ] {E : towerBound → Γ} (h : MatrixLinearNs1134 E) {f : Γ → Δ} (hf : Function.Bijective f) :
    MatrixLinearNs1134 (f ∘ E) := h.comp (convex_measure_eq_lem_4216 (Equiv.ofBijective f hf))
theorem convex_measure_exists_lem_434 (Z : towerBound → Γ) (f : Γ → Δ) : IsConvexMeasureEqPred184 (f ∘ Z) Z := fun _ _ e => congrArg f e
theorem convex_measure_eq_lem_7102 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z (mvpoly_poly_eq_lem_28 Z Z') := fun _ _ e => congrArg Prod.fst e
theorem inj_eq_lem_156 (Z : towerBound → Γ) (Z' : towerBound → Δ) : IsConvexMeasureEqPred184 Z' (mvpoly_poly_eq_lem_28 Z Z') := fun _ _ e => congrArg Prod.snd e
theorem convex_measure_eq_of_inj_lem {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.Is Z) {f : Γ → Δ} (hf : Function.Injective f) : B.Is (f ∘ Z) := by
  rw [WittSubspaceNs122.Is, ← h]
  exact Setoid.ext fun _ _ => hf.eq_iff
theorem convex_measure_eq_lem_584 {B : WittSubspaceNs122} {Z : towerBound → Γ} {Z' : towerBound → Δ} (h : B.Is Z) (h' : IsConvexMeasureEqPred184 Z' Z) : B.IsConvexMeasureLePred136 Z' := by
  rw [WittSubspaceNs122.IsConvexMeasureLePred136, ← h]
  exact fun a b e => h' a b e
theorem convex_measure_eq_lem_4428 {B : WittSubspaceNs122} {Z : towerBound → Γ} (h : B.Is Z) {y : W.M.F} (hy : ConvexMeasureConeNs2 Z y) : B.ArtinGaloisNs2186 y :=
  hy.on (convex_measure_eq_lem_584 h fun _ _ e => e)

structure GeneralPosition [Fintype Γ] (I : Finset CombinatoricsGraphNs16) (e : towerBound → Γ) : Prop where
  deriv_norm_eventually_lem : MatrixLinearNs1134 e
  is : (WittSubspaceNs122.core_arithmetic_le_lem_6 I).Is e

namespace GeneralPosition
variable [Fintype Γ] [Fintype Δ] {I J : Finset CombinatoricsGraphNs16} {e : towerBound → Γ} {w : towerBound → Δ}
theorem matrix_linear_eq_of_finrank_lem (h : GeneralPosition I e) : DependsOn e (I : Set CombinatoricsGraphNs16) := convex_measure_iff_lem_274.2 h.is.ge
theorem mvpoly_poly_val_le_lem (h : GeneralPosition I e) (h' : GeneralPosition J w) (hd : Disjoint I J) : Indep e w := convex_measure_prop_of_disjoint_lem_2 h.matrix_linear_eq_of_finrank_lem h'.matrix_linear_eq_of_finrank_lem hd
theorem mvpoly_poly_eq_lem_28 (h : GeneralPosition I e) (h' : GeneralPosition J w) (hd : Disjoint I J) : GeneralPosition (I ∪ J) (mvpoly_poly_eq_lem_28 e w) :=
  ⟨convex_measure_iff_lem_102.2 ⟨h.deriv_norm_eventually_lem, h'.deriv_norm_eventually_lem, h.mvpoly_poly_val_le_lem h' hd⟩, by
    rw [WittSubspaceNs122.Is, convex_measure_eq_lem_7580, h.is, h'.is]; exact (convex_measure_eq_lem_2564 I J).symm⟩
theorem convex_measure_eq_of_bij_lem (h : GeneralPosition I e) {f : Γ → Δ} (hf : Function.Bijective f) : GeneralPosition I (f ∘ e) :=
  ⟨convex_measure_prop_of_bij_lem_18 h.deriv_norm_eventually_lem hf, convex_measure_eq_of_inj_lem h.is hf.1⟩
theorem convex_measure_prop_lem_1182 (h : GeneralPosition I e) {y : W.M.F} (hy : ConvexMeasureConeNs2 e y) : ConvexMeasureConeNs26 I y := hy.convex_measure_prop_lem_1182 h.matrix_linear_eq_of_finrank_lem
theorem convex_measure_eq_of_disjoint_lem_68 (h' : GeneralPosition J w) (hd : Disjoint I J) : convexMeasureDef_424 W I = IsMvpolyPolyIdealEqZeroPred12 W w ⊞₂ convexMeasureDef_424 W (I ∪ J) := by
  have := (convex_measure_prop_of_disjoint_lem_22 1 hd).coreArithmeticDef_324 (W := W) |>.2.2
  rwa [← WittSubspaceNs122.core_arithmetic_le_lem_6, ← WittSubspaceNs122.core_arithmetic_le_lem_6, ← WittSubspaceNs122.core_arithmetic_le_lem_6, disjoint_eq_lem_66, disjoint_eq_lem_66, h'.is.top] at this
end GeneralPosition

variable [W.IsDense]
theorem convex_measure_eq_lem_7378 {B : WittSubspaceNs122} {z : towerBound → Γ} {z' : towerBound → Δ} (h : Indep z z') (hz : B.IsConvexMeasureLePred136 z) (hz' : B.IsConvexMeasureLePred136 z') :
    IsMvpolyPolyIdealEqZeroPred12 W z ⊞₂ (IsMvpolyPolyIdealEqZeroPred12 W z' ⊞₂ B.mvpoly_poly_eq_lem_14 W) = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 z z') ⊞₂ B.mvpoly_poly_eq_lem_14 W := by
  rw [(convex_measure_eq_zero_lem_1022 h).1, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_12 B) (convex_measure_eq_zero_lem_62 ((convex_measure_eq_lem_6708 h.1).on hz)).symm
    (convex_measure_eq_zero_lem_62 ((convex_measure_eq_lem_6708 h.2.1).on hz')).symm]

theorem convex_measure_eq_lem_928 {B : WittSubspaceNs122} {x y : W.M.F} (hx : B.ArtinGaloisNs2186 x) (hy : B.ArtinGaloisNs2186 y) (θ : ℝ≥0) :
    x ⊞₂ θ • (y ⊞₂ B.mvpoly_poly_eq_lem_14 W) = (x ⊞₂ θ • y) ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W := by
  rw [convex_measure_eq_lem_5054, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 (convex_measure_eq_zero_lem_12 B) θ) ((convex_measure_eq_zero_lem_62 hx).symm.abs_eq_lem_10 θ)
    ((convex_measure_eq_zero_lem_62 ((closed_abs_eq_lem_8 B).1.smul θ _ hy)).symm.abs_eq_lem_10 θ)]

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
theorem convex_measure_eq_of_disjoint_lem (he : GeneralPosition I e) (hw : GeneralPosition J w) (hd : Disjoint I J) :
    (∃ B : WittSubspaceNs122, B.Is e ∧ B.mvpoly_poly_eq_lem_14 W = IsDisjointExistsPred8 W (I ∪ J) e w) ∧ ∃ B : WittSubspaceNs122, B.Is w ∧ B.mvpoly_poly_eq_lem_14 W = IsDisjointExistsPred8 W (I ∪ J) e w := by
  have g₁ := (he.mvpoly_poly_eq_lem_28 hw hd).convex_measure_eq_of_bij_lem (f := fun x => (x.1, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext h₁ (add_left_cancel (h₂.trans (congrArg (· + y.2) h₁.symm))))
  have g₂ := (he.mvpoly_poly_eq_lem_28 hw hd).convex_measure_eq_of_bij_lem (f := fun x => (x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁)
  obtain ⟨B₁, B₂, s, b₁, b₂⟩ := WittSubspaceNs122.supp_abs_exists_lem (E := e) (E' := fun ω => e ω + w ω) g₁.is g₁.deriv_norm_eventually_lem
  obtain ⟨B₃, B₄, s', b₃, b₄⟩ := WittSubspaceNs122.supp_abs_exists_lem (E := w) (E' := fun ω => e ω + w ω) g₂.is g₂.deriv_norm_eventually_lem
  exact ⟨⟨B₁, b₁, by rw [s.coreArithmeticDef_324.2.2, b₂.top, disjoint_eq_lem_66, IsDisjointExistsPred8]⟩, B₃, b₃, by
    rw [s'.coreArithmeticDef_324.2.2, b₄.top, disjoint_eq_lem_66, IsDisjointExistsPred8]⟩

omit [W.IsDense] in
theorem convex_measure_prop_of_disjoint_lem_10 (he : GeneralPosition I e) (hw : GeneralPosition J w) (hd : Disjoint I J) :
    ConvexMeasureConeNs26 (I ∪ J) (IsDisjointExistsPred8 W (I ∪ J) e w) := by
  have g := he.mvpoly_poly_eq_lem_28 hw hd
  have f : IsConvexMeasureEqPred184 (fun ω => e ω + w ω) (mvpoly_poly_eq_lem_28 e w) := convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 e w) fun x => x.1 + x.2
  refine (closed_disjoint_abs_exists_lem _).1.box _ (g.convex_measure_prop_lem_1182 ((convex_measure_eq_lem_6708 (g.deriv_norm_eventually_lem.1.convex_measure_eq_lem_7476 f)).mono f)) _ ?_
  rw [← disjoint_eq_lem_66]
  exact convex_measure_iff_lem_40.1 (WittSubspaceNs122.matrix_linear_eq_lem_3086 _).2

theorem ConvexMeasureNs862.swap (h : ConvexMeasureNs862 θ M P) (he : GeneralPosition I e) (hw : GeneralPosition J w) (hd : Disjoint I J) :
    M e ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J) e w = M w ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J) e w := by
  have g := he.mvpoly_poly_eq_lem_28 hw hd
  have f : IsConvexMeasureEqPred184 (fun ω => e ω + w ω) (mvpoly_poly_eq_lem_28 e w) := convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 e w) fun x => x.1 + x.2
  have u := convex_measure_iff_lem_102.1 (convex_measure_prop_of_bij_lem_18 g.deriv_norm_eventually_lem (f := fun x => (-x.2, x.1 + x.2))
    (Finite.injective_iff_bijective.1 fun x y h => by
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      have h₁ : x.2 = y.2 := neg_injective h₁
      exact Prod.ext (add_right_cancel (h₂.trans (congrArg _ h₁.symm))) h₁) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => -w ω) fun ω => e ω + w ω))
  have convexMeasureDef_126 := convex_measure_eq_lem_4232 h.zmod_le_lem_104.eqv h.le u.1 u.2.2 id
  have on := convex_measure_eq_lem_4428 g.is ((convex_measure_eq_lem_6708 (W := W) u.2.1.1).mono f)
  simp only [id, neg_add_cancel_comm_assoc] at convexMeasureDef_126
  rw [IsDisjointExistsPred8, ← disjoint_eq_lem_66, convex_measure_eq_lem_928 (convex_measure_eq_lem_4428 g.is ((h.zmod_le_lem_104.eqv.polynomial_rings_exists_lem he.deriv_norm_eventually_lem).mono (convex_measure_eq_lem_7102 e w))) on,
    convex_measure_eq_lem_928 (convex_measure_eq_lem_4428 g.is ((h.zmod_le_lem_104.eqv.polynomial_rings_exists_lem hw.deriv_norm_eventually_lem).mono (inj_eq_lem_156 e w))) on, ← h.neg w hw.deriv_norm_eventually_lem, ← convexMeasureDef_126]

theorem ConvexMeasureNs862.matrix_linear_eq_lem_3368 (h : ConvexMeasureNs862 θ M P) (hw : MatrixLinearNs1134 w) {B : WittSubspaceNs122} (hB : B.Is w) :
    (M w ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) ⊞₂ P w = 0 ∧ ConvexMeasureConeNs14 (M w ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) ∧ B.ArtinGaloisNs2186 (M w ⊞₂ θ • B.mvpoly_poly_eq_lem_14 W) := by
  have h_eq_hyp_5700 := convex_measure_eq_lem_4428 hB (h.zmod_le_lem_104.eqv.polynomial_rings_exists_lem hw)
  have h_step_hyp_18344 := convex_measure_eq_lem_4428 hB (h.IsPrimeCardLePred.eqv.polynomial_rings_exists_lem hw)
  refine ⟨?_, (convex_measure_prop_lem_938 B.matrix_linear_eq_lem_3368 ⟨B.coreArithmeticDef_824.1, B.matrix_linear_eq_lem_3086.1.convex_measure_eq_lem_4508⟩ ⟨B.coreArithmeticDef_824.2, B.matrix_linear_eq_lem_3086.2.convex_measure_eq_lem_4508⟩ (h.zmod_le_lem_104.coreArithmeticDef_824 w hw)
    (WittSubspaceNs122.convex_measure_eq_lem_4804 h_eq_hyp_5700) θ).2, (closed_abs_eq_lem_8 B).1.box _ h_eq_hyp_5700 _ ((closed_abs_eq_lem_8 B).1.smul θ _ B.matrix_linear_eq_lem_3086.2)⟩
  rw [convex_measure_eq_lem_5090, ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 (convex_measure_eq_zero_lem_12 B) θ) ((convex_measure_eq_zero_lem_62 h_step_hyp_18344).symm.abs_eq_lem_10 θ)
    ((convex_measure_eq_zero_lem_62 h_eq_hyp_5700).symm.abs_eq_lem_10 θ), h.sum w hw, ← hB.top]
  exact convex_measure_eq_zero_lem_706 B.matrix_linear_eq_lem_3368 θ

theorem ConvexMeasureNs862.matrix_linear_eq_zero_lem_1342 (h : ConvexMeasureNs862 θ M P) (he : GeneralPosition I e) (hw : GeneralPosition J w) (hw' : GeneralPosition J' w') (hd : Disjoint I J)
    (hd' : Disjoint I J') (matrix_eq_zero_lem_168 : Disjoint J J') :
    tensorLiouvilleDef_126 (M e ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J') e w') (M e ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J) e w) = 0 ∧
      tensorLiouvilleDef_126 (M e ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J') e w') (P w) = 0 := by
  have d₃ : Disjoint (I ∪ J) J' := Finset.disjoint_union_left.2 ⟨hd', matrix_eq_zero_lem_168⟩
  have h_disjoint_hyp_22 : Disjoint (I ∪ J') J := Finset.disjoint_union_left.2 ⟨hd, matrix_eq_zero_lem_168.symm⟩
  constructor
  · let x : towerBound → Γ := fun ω => e ω + w ω + w' ω
    have g : GeneralPosition (I ∪ J ∪ J') (mvpoly_poly_eq_lem_28 w (mvpoly_poly_eq_lem_28 w' x)) := ((he.mvpoly_poly_eq_lem_28 hw hd).mvpoly_poly_eq_lem_28 hw' d₃).convex_measure_eq_of_bij_lem
      (f := fun y => (y.1.2, y.2, y.1.1 + y.1.2 + y.2)) (Function.bijective_iff_has_inverse.2
        ⟨fun y => ((y.2.2 - y.2.1 - y.1, y.1), y.2.1), fun y => by simp, fun y => by simp⟩)
    obtain ⟨zmodZmodDef_172, artin_galois_eq_lem_1126, IsSumEqZeroPred24⟩ := convex_measure_iff_lem_102.1 g.deriv_norm_eventually_lem
    obtain ⟨B₁, B₂, s, b₁, b₂⟩ := WittSubspaceNs122.supp_abs_exists_lem g.is g.deriv_norm_eventually_lem
    obtain ⟨B₃, B₄, s', b₃, b₄⟩ := WittSubspaceNs122.supp_abs_exists_lem b₂ artin_galois_eq_lem_1126
    have IsProdLePred14 := convex_measure_eq_lem_7102 w (mvpoly_poly_eq_lem_28 w' x)
    have fw' : IsConvexMeasureEqPred184 w' (mvpoly_poly_eq_lem_28 w (mvpoly_poly_eq_lem_28 w' x)) := convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 w (mvpoly_poly_eq_lem_28 w' x)) fun y => y.2.1
    have fx : IsConvexMeasureEqPred184 x (mvpoly_poly_eq_lem_28 w (mvpoly_poly_eq_lem_28 w' x)) := convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 w (mvpoly_poly_eq_lem_28 w' x)) fun y => y.2.2
    have core_arithmetic_eq_of_matrix_lem_476 : ∀ {J J' : Finset CombinatoricsGraphNs16} {w w' : towerBound → Γ}, GeneralPosition J w → GeneralPosition J' w' → Disjoint I J → Disjoint (I ∪ J) J' →
        IsDisjointExistsPred8 W (I ∪ J) e w = IsMvpolyPolyIdealEqZeroPred12 W (mvpoly_poly_eq_lem_28 (fun ω => e ω + w ω + w' ω) w') ⊞₂ convexMeasureDef_424 W (I ∪ J ∪ J') := by
      intro J J' w w' hw hw' hd d₃
      have g := (he.mvpoly_poly_eq_lem_28 hw hd).mvpoly_poly_eq_lem_28 hw' d₃
      have f : IsConvexMeasureEqPred184 (fun ω => e ω + w ω) (mvpoly_poly_eq_lem_28 e w) := convex_measure_exists_lem_434 (mvpoly_poly_eq_lem_28 e w) fun x => x.1 + x.2
      rw [IsDisjointExistsPred8, hw'.convex_measure_eq_of_disjoint_lem_68 d₃, ← disjoint_eq_lem_66, convex_measure_eq_lem_7378 (((he.mvpoly_poly_eq_lem_28 hw hd).mvpoly_poly_val_le_lem hw' d₃).mono f fun _ _ e => e)
        (convex_measure_eq_lem_584 g.is fun a b e => f a b (convex_measure_eq_lem_7102 _ _ a b e)) (convex_measure_eq_lem_584 g.is (inj_eq_lem_156 _ _))]
      congr 1
      refine convex_measure_eq_lem_5488 (fun a b h => ?_) fun a b h => ?_ <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      · exact Prod.ext (add_right_cancel (h₁.trans (congrArg _ h₂.symm))) h₂
      · exact Prod.ext (congrArg₂ (· + ·) h₁ h₂) h₂
    have n₁ : B₁.mvpoly_poly_eq_lem_14 W = IsDisjointExistsPred8 W (I ∪ J) e w := by
      rw [s.coreArithmeticDef_324.2.2, b₂.top, disjoint_eq_lem_66, core_arithmetic_eq_of_matrix_lem_476 hw hw' hd d₃]
      congr 1
      exact convex_measure_eq_lem_5488 (convex_measure_exists_lem_434 _ Prod.swap) (convex_measure_exists_lem_434 _ Prod.swap)
    have n₃ : B₃.mvpoly_poly_eq_lem_14 W = IsDisjointExistsPred8 W (I ∪ J') e w' := by
      rw [s'.coreArithmeticDef_324.2.2, b₄.top, s.symm.coreArithmeticDef_324.2.2, b₁.top,
        convex_measure_eq_lem_7378 (IsSumEqZeroPred24.symm.mono (inj_eq_lem_156 w' x) fun _ _ e => e) (convex_measure_eq_lem_584 g.is fx) (convex_measure_eq_lem_584 g.is IsProdLePred14),
        core_arithmetic_eq_of_matrix_lem_476 hw' hw hd' h_disjoint_hyp_22, disjoint_eq_lem_66, Finset.union_right_comm]
      simp only [x, add_right_comm]
    rw [h.swap he hw hd, h.swap he hw' hd', ← n₁, ← n₃, convex_measure_eq_lem_500]
    exact disjoint_eq_zero_lem_6 (h.matrix_linear_eq_lem_3368 zmodZmodDef_172 b₁).2.1 (h.matrix_linear_eq_lem_3368 zmodZmodDef_172 b₁).2.2 (s.convex_measure_eq_lem_2674 (s'.on (h.matrix_linear_eq_lem_3368 hw'.deriv_norm_eventually_lem b₃).2.2))
  · rw [convex_measure_eq_lem_500]
    exact convex_measure_eq_zero_of_disjoint_lem_2 h_disjoint_hyp_22.symm (h.IsPrimeCardLePred.coreArithmeticDef_824 w hw.deriv_norm_eventually_lem) (hw.convex_measure_prop_lem_1182 (h.IsPrimeCardLePred.eqv.polynomial_rings_exists_lem hw.deriv_norm_eventually_lem))
      ((closed_disjoint_abs_exists_lem _).1.box _ ((he.convex_measure_prop_lem_1182 (h.zmod_le_lem_104.eqv.polynomial_rings_exists_lem he.deriv_norm_eventually_lem)).mono Finset.subset_union_left) _
        ((closed_disjoint_abs_exists_lem _).1.smul θ _ (convex_measure_prop_of_disjoint_lem_10 he hw' hd')))

theorem ConvexMeasureNs862.IsPolynomialRingsExistsPred102 (h : ConvexMeasureNs862 θ M P) (he : GeneralPosition I e) {J : ℕ → Finset CombinatoricsGraphNs16} {w : ℕ → towerBound → Γ}
    (hw : ∀ i, GeneralPosition (J i) (w i)) (hd : ∀ i, Disjoint I (J i)) (matrix_eq_zero_lem_168 : ∀ i i', i ≠ i' → Disjoint (J i) (J i'))
    {ξ : W.M.F} (hξ : ConvexMeasureConeNs2 e ξ) (hip : θ * tensorLiouvilleDef_126 ξ (IsMvpolyPolyIdealEqZeroPred12 W e) ≤ tensorLiouvilleDef_126 ξ (M e)) (n : ℕ) :
    norm_integral_eq_of_measurable_lem (IsPolynomialRingsExistsPred102 (fun i => (ξ ⊞₂ M e) ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J i) e (w i)) n) ^ 2 ≤ norm_integral_eq_of_measurable_lem ξ ^ 2 + norm_integral_eq_of_measurable_lem (P e) ^ 2 / (n + 1) ∧
      dist (IsPolynomialRingsExistsPred102 (fun i => (ξ ⊞₂ M e) ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J i) e (w i)) n) ξ ^ 2 ≤ norm_integral_eq_of_measurable_lem (P e) ^ 2 / (n + 1) := by
  have par : ∀ i {y : W.M.F}, ConvexMeasureConeNs2 e y → CoreArithmeticNs3666.ConvexMeasureNs1122 (IsDisjointExistsPred8 W (I ∪ J i) e (w i)) (IsMvpolyPolyIdealEqZeroPred12 W e) y ∧
      IsDisjointExistsPred8 W (I ∪ J i) e (w i) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 W e = 0 := fun i y hy => by
    obtain ⟨B, hB, n⟩ := (convex_measure_eq_of_disjoint_lem (W := W) he (hw i) (hd i)).1
    rw [← n, ← hB.top]
    exact ⟨(convex_measure_eq_zero_lem_62 (convex_measure_eq_lem_4428 hB hy)).symm, convex_measure_eq_zero_lem_12 B⟩
  have matrix_linear_eq_lem_3368 : ∀ i, (M e ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J i) e (w i)) ⊞₂ P (w i) = 0 := fun i => by
    obtain ⟨B, hB, n⟩ := (convex_measure_eq_of_disjoint_lem (W := W) he (hw i) (hd i)).2
    rw [h.swap he (hw i) (hd i), ← n]
    exact (h.matrix_linear_eq_lem_3368 (hw i).deriv_norm_eventually_lem hB).1
  have assoc : ∀ i, (ξ ⊞₂ M e) ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J i) e (w i) = ξ ⊞₂ (M e ⊞₂ θ • IsDisjointExistsPred8 W (I ∪ J i) e (w i)) :=
    fun i => CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 (par i hξ).2 θ) ((par i hξ).1.abs_eq_lem_10 θ)
      ((par i (h.zmod_le_lem_104.eqv.polynomial_rings_exists_lem he.deriv_norm_eventually_lem)).1.abs_eq_lem_10 θ)
  simp only [assoc]
  refine convex_measure_le_lem_3288 matrix_linear_eq_lem_3368 (fun i => ?_) (fun i i' hi => h.matrix_linear_eq_zero_lem_1342 he (hw i) (hw i') (hd i) (hd i') (matrix_eq_zero_lem_168 i i' hi.symm))
    (fun i => ?_) n
  · have h₁ : tensorLiouvilleDef_126 ξ (P (w i)) = 0 := by
      rw [convex_measure_eq_lem_500]
      exact convex_measure_eq_zero_lem_192 ((hw i).mvpoly_poly_val_le_lem he (hd i).symm) (h.IsPrimeCardLePred.coreArithmeticDef_824 _ (hw i).deriv_norm_eventually_lem) (h.IsPrimeCardLePred.eqv.polynomial_rings_exists_lem (hw i).deriv_norm_eventually_lem) hξ
    have h₂ := convex_measure_le_lem_3018 (matrix_linear_eq_lem_3368 i) ξ
    have h₃ := convex_measure_le_lem_3684 ξ (M e) (θ • IsDisjointExistsPred8 W (I ∪ J i) e (w i))
    have h₄ : _ + _ = _ := (par i hξ).1
    rw [convex_measure_eq_lem_5064] at h₃
    exact ⟨le_antisymm (by linarith) (by nlinarith), h₁⟩
  · obtain ⟨g, hg⟩ := conj' he.deriv_norm_eventually_lem.1 (hw i).deriv_norm_eventually_lem.1 fun c => (he.deriv_norm_eventually_lem.2 c).trans ((hw i).deriv_norm_eventually_lem.2 c).symm
    rw [← (convex_measure_eq_lem_916 (matrix_linear_eq_lem_3368 i)).1, ← hg, ← h.IsPrimeCardLePred.eqv g e he.deriv_norm_eventually_lem, ← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_3466, convex_measure_eq_zero_lem_266]

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
