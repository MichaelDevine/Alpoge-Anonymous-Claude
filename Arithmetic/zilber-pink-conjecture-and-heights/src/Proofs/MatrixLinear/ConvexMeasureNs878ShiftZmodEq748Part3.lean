module

public import Proofs.MatrixLinear.WittSubspaceNs122FramesWittSubspace454
public import Proofs.ConvexMeasure.MatrixLinearNs370ZmodNe10
public import Proofs.ConvexMeasure.ConvexMeasureConeNs2ConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878 (convex_measure_eq_lem_6586 convex_measure_eq_lem_5956 convex_measure_eq_lem_3854)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (MatrixLinearGradingNs sum_eq_zero_lem_204 convex_measure_eq_lem_4232)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370 _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {η l : ℝ}

theorem zmod_eq_lem_748 (c : ZMod p) : zmodZmodDef_58 p 0 ((c.val : ℕ) : ZMod (p ^ (j + 1))) = c := by
  have hc : c.val < p ^ (j + 1) :=
    (ZMod.val_lt c).trans_le (Nat.le_self_pow (Nat.succ_ne_zero j) p)
  rw [zmodZmodDef_58, ZMod.val_cast_of_lt hc, pow_zero, Nat.div_one, ZMod.natCast_zmod_val]
theorem zmod_eq_lem_246 : zmodZmodDef_58 p 0 (1 : ZMod (p ^ (j + 1))) = 1 := by
  have e : (((1 : ZMod p).val : ℕ) : ZMod (p ^ (j + 1))) = 1 := by rw [ZMod.val_one, Nat.cast_one]
  rw [← e, zmod_eq_lem_748]
theorem zmod_eq_lem_568 (a b : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (a + b) = zmodZmodDef_66 a + zmodZmodDef_66 b := by
  exact Finsupp.ext fun l => zmod_eq_lem_190 (a l) (b l)
theorem matrix_linear_exists_of_zmod_lem_8 (c : ZMod (p ^ (j + 1))) (a : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (c • a) = zmodZmodDef_58 p 0 c • zmodZmodDef_66 a := by
  exact Finsupp.ext fun l => zmod_le_lem_16 c (a l)
theorem lin_indep_zmod_eq_lem_8 (g : MatrixLinearNs806 p j) {a b : ℕ} (h : a ≠ b) :
    LinearIndependent (ZMod p) ![zmodZmodDef_66 (matrix_linear_exists_lem g a), zmodZmodDef_66 (matrix_linear_exists_lem g b)] := by
  obtain ⟨abs_lt_lem_418, -, hb, -⟩ := surj_zmod_exists_lem (p := p) (n := j)
  have := (lin_indep_zmod_prop_lem_8 (p := p) h).map' (abs_lt_lem_418 g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, zmod_eq_lem_800]
theorem matrix_linear_ne_zero_lem_426 (g : MatrixLinearNs806 p j) (a : ℕ) : zmodZmodDef_66 (matrix_linear_exists_lem g a) ≠ 0 := by
  simpa using (lin_indep_zmod_eq_lem_8 g (a := a) (b := a + 1) (by omega)).ne_zero 0
omit [Fact p.Prime] in
theorem matrix_linear_prop_lem_2020 {g : MatrixLinearNs806 p j} {a b : ℕ} {x : IsSubmoduleIffPred42 p j} (h : x ∈ IsMultiplicativeSpectrumPoint g {a, b}) :
    IsConvexMeasureEqPred184 (artinGaloisDef_1418 x) (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) (artinGaloisDef_1418 (matrix_linear_exists_lem g b))) := by
  simp only [IsMultiplicativeSpectrumPoint, Finset.coe_pair, Set.image_pair] at h
  obtain ⟨c, d, rfl⟩ := Submodule.mem_span_pair.1 h
  intro ω ω' e
  have e₁ : artinGaloisDef_1418 (matrix_linear_exists_lem g a) ω = artinGaloisDef_1418 (matrix_linear_exists_lem g a) ω' := congrArg Prod.fst e
  have e₂ : artinGaloisDef_1418 (matrix_linear_exists_lem g b) ω = artinGaloisDef_1418 (matrix_linear_exists_lem g b) ω' := congrArg Prod.snd e
  simp only [artinGaloisDef_1418, zmod_eq_lem_1160, norm_eq_lem_112] at e₁ e₂ ⊢
  rw [e₁, e₂]
abbrev IsNormLePred22 (j : ℕ) (s : ZMod p) : ZMod (p ^ (j + 1)) := (s.val : ℕ)
def matrixZmodPrimeDef_2 (p j : ℕ) [Fact p.Prime] : Matrix (Fin 2) (Fin 2) (ZMod (p ^ (j + 1))) :=
  !![1, IsNormLePred22 j (6 : ZMod p); 1, IsNormLePred22 j (2 : ZMod p)]
theorem zmod_eq_lem_82 (h : ConvexMeasureNs1122 p η l) : IsUnit (IsNormLePred22 j (6 : ZMod p) - IsNormLePred22 j (2 : ZMod p)) := by
  rw [prime_zmod_iff_lem_2]
  intro z
  have e := zmod_eq_lem_190 (p := p) (IsNormLePred22 j (6 : ZMod p) - IsNormLePred22 j (2 : ZMod p)) (IsNormLePred22 j (2 : ZMod p))
  rw [sub_add_cancel, z, zero_add, zmod_eq_lem_748, zmod_eq_lem_748] at e
  exact zmod_ne_zero_lem_140 h (by linear_combination e)
theorem matrix_det_eq_lem_96 (h : ConvexMeasureNs1122 p η l) : IsUnit (matrixZmodPrimeDef_2 p j) := by
  rw [Matrix.isUnit_iff_isUnit_det, matrixZmodPrimeDef_2, Matrix.det_fin_two_of]
  convert (zmod_eq_lem_82 (j := j) h).neg using 1
  ring
structure Base (g : MatrixLinearNs806 p j) : Prop where
  complex_analytic_ne_zero_lem_6 : matrix_linear_exists_lem g 0 + IsNormLePred22 j (6 : ZMod p) • matrix_linear_exists_lem g 1 = convexMeasureDef_40 0
  two : matrix_linear_exists_lem g 0 + IsNormLePred22 j (2 : ZMod p) • matrix_linear_exists_lem g 1 = convexMeasureDef_40 1
  sp : IsMultiplicativeSpectrumPoint g {0, 1} = IsMultiplicativeSpectrumPoint 1 {0, 1}

theorem polynomial_rings_exists_lem_776 (h : ConvexMeasureNs1122 p η l) : ∃ g : MatrixLinearNs806 p j, Base g := by
  obtain ⟨u, hu⟩ := zmod_eq_lem_82 (j := j) h
  set polynomial_rings_prop_lem_1164 := IsNormLePred22 j (6 : ZMod p)
  set c2 := IsNormLePred22 j (2 : ZMod p)
  obtain ⟨Y, h_tot_deg_le_hyp_96⟩ : ∃ Y : IsSubmoduleIffPred42 p j, Y = (↑u⁻¹ : ZMod (p ^ (j + 1))) • (convexMeasureDef_40 0 - convexMeasureDef_40 1) := ⟨_, rfl⟩
  have hY : (polynomial_rings_prop_lem_1164 - c2) • Y = convexMeasureDef_40 0 - convexMeasureDef_40 1 := by rw [h_tot_deg_le_hyp_96, smul_smul, ← hu, Units.mul_inv, one_smul]
  have core_arithmetic_eq_lem_18972 := sub_add_cancel (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j) (polynomial_rings_prop_lem_1164 • Y)
  have e2 : convexMeasureDef_40 0 - polynomial_rings_prop_lem_1164 • Y + c2 • Y = convexMeasureDef_40 1 := by linear_combination (norm := module) -hY
  have w : LinearIndependent (ZMod p)
      ![zmodZmodDef_66 (convexMeasureDef_40 0 - polynomial_rings_prop_lem_1164 • Y + polynomial_rings_prop_lem_1164 • Y), zmodZmodDef_66 (convexMeasureDef_40 0 - polynomial_rings_prop_lem_1164 • Y + c2 • Y)] := by
    rw [core_arithmetic_eq_lem_18972, e2, zmod_eq_lem_800, zmod_eq_lem_800]; exact lin_indep_zmod_prop_lem_8 zero_ne_one
  rw [zmod_eq_lem_568, zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8, matrix_linear_exists_of_zmod_lem_8, zmod_eq_lem_748, zmod_eq_lem_748] at w
  obtain ⟨g, matrixLinearDef_936, g1⟩ := MatrixLinearNs1332.matrix_linear_eq_of_lin_indep_zmod_lem_16 (a := convexMeasureDef_40 0 - polynomial_rings_prop_lem_1164 • Y) (b := Y)
    ((LinearIndependent.pair_add_smul_add_smul_iff (a := (1 : ZMod p)) (b := 6) (c := 1)
      (d := 2)).1
      (by simpa using w)).1
  have e0 : convexMeasureDef_40 0 ∈ IsMultiplicativeSpectrumPoint (1 : MatrixLinearNs806 p j) {0, 1} := supp_iff_lem_4 1 (by simp)
  have e1 : convexMeasureDef_40 1 ∈ IsMultiplicativeSpectrumPoint (1 : MatrixLinearNs806 p j) {0, 1} := supp_iff_lem_4 1 (by simp)
  have h_log_le_hyp_598 : Y ∈ IsMultiplicativeSpectrumPoint (1 : MatrixLinearNs806 p j) {0, 1} := h_tot_deg_le_hyp_96 ▸ Submodule.smul_mem _ _ (sub_mem e0 e1)
  have core_arithmetic_eq_lem_5898 : matrix_linear_exists_lem g 0 + polynomial_rings_prop_lem_1164 • matrix_linear_exists_lem g 1 = convexMeasureDef_40 0 := by rw [matrixLinearDef_936, g1]; exact core_arithmetic_eq_lem_18972
  have s2 : matrix_linear_exists_lem g 0 + c2 • matrix_linear_exists_lem g 1 = convexMeasureDef_40 1 := by rw [matrixLinearDef_936, g1]; exact e2
  have m : ∀ c, matrix_linear_exists_lem g 0 + c • matrix_linear_exists_lem g 1 ∈ IsMultiplicativeSpectrumPoint g {0, 1} := fun c =>
    add_mem (supp_iff_lem_4 g (by simp)) (Submodule.smul_mem _ c (supp_iff_lem_4 g (by simp)))
  refine ⟨g, core_arithmetic_eq_lem_5898, s2, matrix_linear_eq_lem_6746 ?_ ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
  · exact ⟨matrixLinearDef_936 ▸ sub_mem e0 (Submodule.smul_mem _ _ h_log_le_hyp_598), g1 ▸ h_log_le_hyp_598⟩
  · exact ⟨by show convexMeasureDef_40 0 ∈ IsMultiplicativeSpectrumPoint g {0, 1}; rw [← core_arithmetic_eq_lem_5898]; exact m _,
      by show convexMeasureDef_40 1 ∈ IsMultiplicativeSpectrumPoint g {0, 1}; rw [← s2]; exact m _⟩
namespace Base
variable {g : MatrixLinearNs806 p j} (hg : Base g)
include hg
theorem zmod_eq_lem_146 : zmodDef_278 p j 0 = fun ω => artinGaloisDef_1418 (matrix_linear_exists_lem g 0) ω + IsNormLePred22 j (6 : ZMod p) * artinGaloisDef_1418 (matrix_linear_exists_lem g 1) ω := by
  funext ω
  show artinGaloisDef_1418 (convexMeasureDef_40 0) ω = _
  rw [← hg.complex_analytic_ne_zero_lem_6]
  simp only [artinGaloisDef_1418, zmod_eq_lem_1160, norm_eq_lem_112]
theorem zmod_eq_lem_1090 : zmodDef_278 p j 1 = fun ω => artinGaloisDef_1418 (matrix_linear_exists_lem g 0) ω + IsNormLePred22 j (2 : ZMod p) * artinGaloisDef_1418 (matrix_linear_exists_lem g 1) ω := by
  funext ω
  show artinGaloisDef_1418 (convexMeasureDef_40 1) ω = _
  rw [← hg.two]
  simp only [artinGaloisDef_1418, zmod_eq_lem_1160, norm_eq_lem_112]
theorem schemes_curves_eq_zero_of_submodule_lem : matrix_linear_prop_of_mvpoly_poly_lem_16 (matrixZmodPrimeDef_2 p j 0) ![artinGaloisDef_1418 (matrix_linear_exists_lem g 0), artinGaloisDef_1418 (matrix_linear_exists_lem g 1)] = zmodDef_278 p j 0 := by
  rw [hg.zmod_eq_lem_146]
  funext ω
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, matrixZmodPrimeDef_2, Fin.sum_univ_two]
theorem polynomial_rings_eq_lem_2424 : matrix_linear_prop_of_mvpoly_poly_lem_16 (matrixZmodPrimeDef_2 p j 1) ![artinGaloisDef_1418 (matrix_linear_exists_lem g 0), artinGaloisDef_1418 (matrix_linear_exists_lem g 1)] = zmodDef_278 p j 1 := by
  rw [hg.zmod_eq_lem_1090]
  funext ω
  simp [matrix_linear_prop_of_mvpoly_poly_lem_16, matrixZmodPrimeDef_2, Fin.sum_univ_two]
theorem convex_measure_eq_lem_7476 : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) (coreArithmeticDef_2466 p j 0 1) := by
  have m : ∀ l ∈ ({0, 1} : Finset ℕ), matrix_linear_exists_lem g l ∈ IsMultiplicativeSpectrumPoint (1 : MatrixLinearNs806 p j) {0, 1} := fun l hl =>
    hg.sp ▸ supp_iff_lem_4 g hl
  intro ω ω' e
  exact Prod.ext (matrix_linear_prop_lem_2020 (m 0 (by simp)) ω ω' e) (matrix_linear_prop_lem_2020 (m 1 (by simp)) ω ω' e)
theorem zmod_eq_lem_452 : absZmodDef_44 p (zmodZmodDef_66 (matrix_linear_exists_lem g 0)) (zmodZmodDef_66 (matrix_linear_exists_lem g 1)) (6 : ZMod p) = Finsupp.single 0 1 := by
  have e := congrArg zmodZmodDef_66 hg.complex_analytic_ne_zero_lem_6
  have d : zmodZmodDef_58 p 0 (IsNormLePred22 j (6 : ZMod p)) = 6 := zmod_eq_lem_748 _
  rw [zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8, d, zmod_eq_lem_800] at e
  exact e
theorem zmod_eq_lem_1008 : absZmodDef_44 p (zmodZmodDef_66 (matrix_linear_exists_lem g 0)) (zmodZmodDef_66 (matrix_linear_exists_lem g 1)) (2 : ZMod p) = Finsupp.single 1 1 := by
  have e := congrArg zmodZmodDef_66 hg.two
  have d : zmodZmodDef_58 p 0 (IsNormLePred22 j (2 : ZMod p)) = 2 := zmod_eq_lem_748 _
  rw [zmod_eq_lem_568, matrix_linear_exists_of_zmod_lem_8, d, zmod_eq_lem_800] at e
  exact e
end Base

section Shift
variable {Γ Δ Θ : Type} [Fintype Γ] [Fintype Δ] [Fintype Θ]
theorem matrix_linear_eq_lem_2584 {a : towerBound → Γ} {b : towerBound → Δ} {c : towerBound → Θ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 a b) c)) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 b (mvpoly_poly_eq_lem_28 a c)) := by
  exact convex_measure_prop_of_bij_lem_18 h (((Equiv.prodComm Γ Δ).prodCongr (Equiv.refl Θ)).trans
    (Equiv.prodAssoc Δ Γ Θ)).bijective
theorem matrix_linear_eq_lem_2750 [W.IsDense] [AddCommGroup Γ] {x : (towerBound → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (hle : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) {L A : towerBound → Γ} {Y : towerBound → Δ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 L Y) A))
    {y : W.M.F}
    (hN : ConvexMeasureConeNs14 y) (hy : ConvexMeasureConeNs2 Y y) :
    (y ⊞₂ x fun ω => L ω + A ω) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W A = (y ⊞₂ x L) ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W A := by
  obtain ⟨h_step_hyp_38306, core_arithmetic_mem_lem_1174, i⟩ := convex_measure_iff_lem_102.1 h
  have hL := (convex_measure_iff_lem_102.1 h_step_hyp_38306).1
  have h_step_hyp_2010 : Indep L A := i.mono (convex_measure_eq_lem_7102 L Y) fun _ _ e => e
  have iY := (convex_measure_iff_lem_102.1 (matrix_linear_eq_lem_2584 h)).2.2
  have coreArithmeticDef_1330 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 L A) (ϱ • IsMvpolyPolyIdealEqZeroPred12 W A) :=
    ((closed_abs_eq_lem_2 A).1.smul ϱ _ (convex_measure_eq_lem_6708 core_arithmetic_mem_lem_1174.1)).mono (inj_eq_lem_156 L A)
  rw [← (convex_measure_eq_lem_3186 iY hN hy ((hx.polynomial_rings_exists_lem (convex_measure_iff_lem_102.1 (convex_measure_eq_lem_792 (convex_measure_iff_lem_102.2
      ⟨hL, core_arithmetic_mem_lem_1174, h_step_hyp_2010⟩))).1).mono fun _ _ e => congrArg (fun z : Γ × Γ => z.1 + z.2) e) coreArithmeticDef_1330).2,
    ← (convex_measure_eq_lem_3186 iY hN hy ((hx.polynomial_rings_exists_lem hL).mono (convex_measure_eq_lem_7102 L A)) coreArithmeticDef_1330).2,
    (convex_measure_eq_lem_4232 hx hle hL h_step_hyp_2010 fun a => a : x (fun ω => L ω + A ω) ⊞₂ _ = _)]

private theorem matrix_linear_eq_of_zmod_lem_152 [W.IsDense] {x y : (towerBound → ZMod (p ^ (j + 1))) → W.M.F} {ϱ : ℝ≥0}
    (hx : ConvexMeasureStruct116 x) (hy : ConvexMeasureStruct116 y) (lx : Le x fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E) (ly : Le y fun E => ϱ • IsMvpolyPolyIdealEqZeroPred12 W E)
    {E₁ E₂ A : towerBound → ZMod (p ^ (j + 1))} (hE : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 E₁ E₂) A)) {τ : convexMeasureDef_312}
    (t₁ : convex_measure_eq_lem_1760 τ E₁ = fun ω => E₁ ω + A ω) (t₂ : convex_measure_eq_lem_1760 τ E₂ = E₂) (artinGaloisDef_970 : convex_measure_eq_lem_1760 τ A = A)
    (v : OnePoint (ZMod p)) :
    τ • (convexMeasureDef_462 x y E₁ E₂ v ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W A) = convexMeasureDef_462 x y E₁ E₂ v ⊞₂ ϱ • IsMvpolyPolyIdealEqZeroPred12 W A := by
  obtain ⟨u, core_arithmetic_mem_lem_1174, i⟩ := convex_measure_iff_lem_102.1 hE
  obtain ⟨l, c, -⟩ := matrix_linear_prop_of_zmod_lem_22 (p := p) u v
  obtain ⟨h_step_hyp_62058, coreArithmeticDef_854, -⟩ := convex_measure_iff_lem_102.1 l
  rw [convex_measure_eq_lem_3814, smul_comm τ ϱ, convex_measure_eq_lem_5350 τ core_arithmetic_mem_lem_1174.1, artinGaloisDef_970, convexMeasureDef_462, convex_measure_eq_lem_3814, hx.eqv τ _ h_step_hyp_62058, hy.eqv τ _ coreArithmeticDef_854]
  cases v with
  | infty =>
    erw [t₁, t₂]
    exact matrix_linear_eq_lem_2750 hy.eqv ly hE (hx.coreArithmeticDef_824 _ h_step_hyp_62058) (hx.eqv.polynomial_rings_exists_lem h_step_hyp_62058)
  | coe s =>
    have t : convex_measure_eq_lem_1760 τ (absZmodDef_14 (p := p) E₁ E₂ s) = fun ω => absZmodDef_14 (p := p) E₁ E₂ s ω + A ω :=
      funext fun ω => by
        have a : E₁ (τ.1.symm ω) = E₁ ω + A ω := congrFun t₁ ω
        have b : E₂ (τ.1.symm ω) = E₂ ω := congrFun t₂ ω
        show E₁ (τ.1.symm ω) + _ * E₂ (τ.1.symm ω) = E₁ ω + _ * E₂ ω + A ω
        rw [a, b]
        ring
    rw [t, show convex_measure_eq_lem_1760 τ (absZmodDef_26 (p := p) E₁ E₂ s) = _ from t₂, convex_measure_eq_lem_5090 (x _), convex_measure_eq_lem_5090 (x _)]
    exact matrix_linear_eq_lem_2750 hx.eqv lx (convex_measure_iff_lem_102.2 ⟨l, core_arithmetic_mem_lem_1174, i.mono c fun _ _ e => e⟩)
      (hy.coreArithmeticDef_824 _ coreArithmeticDef_854) (hy.eqv.polynomial_rings_exists_lem coreArithmeticDef_854)
end Shift

variable {D : ConvexMeasureNs90 W} {G : ConvexMeasureNs1340 W j}
structure CoreArithmeticNs2430 (O : ConvexMeasureNs1798 D η l G) (c : ℝ≥0) (a a' : ℝ → ℝ≥0) (u : W.M.F) : Prop where
  fix : ConvexMeasureConeNs2 (coreArithmeticDef_2466 p j 0 1) u
  integral_eq_lem_192 : MatrixLinearNs606 G 1 (sumDef_346 {0, 1} c) u
  matrixLinearDef_1292 : O.matrixLinearDef_1292 u = c • (O.G' (convexMeasureDef_40 0) ⊞₂ O.G' (convexMeasureDef_40 1)) ⊞₂
    (O.Z.F a (Finsupp.single 0 1) ⊞₂ O.Z.F a' (Finsupp.single 1 1))
  sum_ne_zero_of_abs_lem : MatrixLinearExpansionNs (convexMeasureDef_122 W j) u (matrix_linear_le_lem_12 D η l j c a (zmodDef_278 p j 0) ⊞₂ matrix_linear_le_lem_12 D η l j c a' (zmodDef_278 p j 1))
  shift : ∃ τ : convexMeasureDef_312, convex_measure_eq_lem_1760 τ (zmodDef_278 p j 0) = (fun ω => zmodDef_278 p j 0 ω + zmodDef_278 p j 2 ω) ∧
    convex_measure_eq_lem_1760 τ (zmodDef_278 p j 1) = (fun ω => zmodDef_278 p j 1 ω + zmodDef_278 p j 2 ω) ∧ convex_measure_eq_lem_1760 τ (zmodDef_278 p j 2) = zmodDef_278 p j 2 ∧
    τ • (c • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j 2) ⊞₂ u) = c • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j 2) ⊞₂ u

theorem matrix_linear_ne_lem_4 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (coreArithmeticDef_2466 p j 0 1) (zmodDef_278 p j 2)) := by
  exact ((prime_disjoint_ne_lem_2 (p := p) (j := j) zero_ne_one).mvpoly_poly_eq_lem_28 (convex_measure_eq_lem_2302 2)
    (by simp [IsPrimeIffPred4, prime_iff_lem_12])).deriv_norm_eventually_lem
variable [W.IsDense] (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G)
include h hG
theorem measurable_eq_lem_178 (g : MatrixLinearNs806 p j) {a b : ℕ} (hab : a ≠ b) :
    O.G' (matrix_linear_exists_lem g a) ⊞₂ O.G' (matrix_linear_exists_lem g b) = O.matrixLinearDef_1292 (convexMeasureDef_164 G g {a, b}) := by
  rw [convexMeasureDef_164, convex_measure_eq_lem_6586 hab,
    O.convex_measure_eq_lem_3826 h hG (ConvexMeasureNs1798.convex_measure_eq_lem_5916 h hG g a).convex_measure_mem_lem_12 (ConvexMeasureNs1798.convex_measure_eq_lem_5916 h hG g b).convex_measure_mem_lem_12]
variable {O}
theorem polynomial_rings_mem_of_has_deriv_deriv_lem {h_step_hyp_14298 h_step_hyp_30060 : ℝ → ℝ≥0} (hb : ConvexMeasureNs684 p η l h_step_hyp_14298 h_step_hyp_30060) {S : Set ℝ} (hS : MeasurableSet S)
    {x : ConvexMeasureNs1340 W (j + 1)}
    (hx : O.Lift l.toNNReal (S.indicator fun _ => l.toNNReal) x) {g : MatrixLinearNs806 p j} (hg : Base g) :
    CoreArithmeticNs2430 O (primeCardDef p l) (S.indicator h_step_hyp_14298) (S.indicator h_step_hyp_30060) (zmodDef_6 p (zmodDef_28 p)
      (convexMeasureDef_462 x (fun E => l.toNNReal • G.up (j + 1) E) (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) (6 : ZMod p)) := by
  have hE := matrix_linear_eq_lem_14012 g zero_ne_one
  have hy := O.matrix_linear_le_lem_282 h hG l.toNNReal
  obtain ⟨h_le_hyp_10246, IsMvpolyPolyMatrixExistsPred80, h_step_hyp_11840⟩ := convex_measure_iff_lem_102.1 (matrix_linear_ne_lem_4 (p := p) (j := j))
  have ind := h_step_hyp_11840.mono hg.convex_measure_eq_lem_7476 fun _ _ e => e
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  ·
    refine ConvexMeasureConeNs2.mono (fun σ hσ => ?_) hg.convex_measure_eq_lem_7476
    rw [abs_mem_of_zmod_lem_2]
    exact congrArg (zmodDef_6 p (zmodDef_28 p) · _) (funext fun v =>
      (convex_measure_prop_lem_528 hx.convex_measure_eq_lem_1910.eqv hy.convex_measure_eq_lem_1910.eqv (matrix_linear_prop_of_zmod_lem_22 hE v).1).mono (matrix_linear_prop_of_zmod_lem_22 hE v).2.1 σ hσ)
  ·
    have fib := MatrixLinearNs606.convex_measure_eq_lem_120 h hG (g := g) (zmodDef_28 p)
      (fun v _ => (hx.convex_measure_eq_lem_2030 h hG g v).1) (6 : ZMod p)
    refine matrix_linear_mem_lem_2004 h hG hg.sp ?_
    convert fib using 1
    rw [matrix_linear_eq_lem_12558 zero_ne_one, Finset.sum_const, primeCardDef, card_zmod_ne_lem_8 h]
    ext i
    simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.single_apply, NNReal.coe_mul,
      NNReal.coe_natCast, nsmul_eq_mul]
    split_ifs <;> push_cast <;> ring
  ·
    rw [hx.card_eq_of_zmod_lem_22 h hG g (zmodDef_28 p) (6 : ZMod p),
      hb.polynomial_rings_mem_of_has_deriv_deriv_lem _ O.Z _ _ (lin_indep_zmod_eq_lem_8 g zero_ne_one) S hS, hg.zmod_eq_lem_452, hg.zmod_eq_lem_1008,
      measurable_eq_lem_178 O h hG g zero_ne_one, matrix_linear_eq_of_submodule_zmod_lem h hG g 1 {0, 1} {0, 1} hg.sp,
      ← measurable_eq_lem_178 O h hG 1 zero_ne_one]
    rfl
  ·
    have n₁ := (hx.convex_measure_eq_of_card_lem_6 h hG hE (zmodDef_28 p) (card_zmod_ne_lem_8 h).ge (zmod_ne_zero_lem_44 h)).1
    rw [hb.zmod_eq_of_measurable_lem D h hS _ hE, zmodDef_30, convex_measure_eq_lem_4176] at n₁
    have n₂ := schemes_curves_eq_lem_1104 D (le_trans (by norm_num) h.val_fld_5902) hE (matrix_det_eq_lem_96 (j := j) h)
      (γ := IsConvexMeasureEqZeroPred18 η l j (primeCardDef p l) (S.indicator h_step_hyp_14298))
      (γ' := IsConvexMeasureEqZeroPred18 η l j (primeCardDef p l) (S.indicator h_step_hyp_30060))
      (fun i => convex_measure_eq_lem_7244 (hb.hp.convex_measure_prop_of_measurable_lem_4 hS) i)
      (fun i => convex_measure_eq_lem_7244 (hb.hm.convex_measure_prop_of_measurable_lem_4 hS) i)
    rw [hg.schemes_curves_eq_zero_of_submodule_lem, hg.polynomial_rings_eq_lem_2424] at n₂
    simp only [matrixZmodPrimeDef_2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      zmod_eq_lem_246, zmod_eq_lem_748] at n₂
    have h_step_hyp_38152 : convexMeasureDef_122 W j = matrixDerivDef_4 W (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) ⊞₂ matrixDerivDef_4 W (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) := by
      have e := (convex_measure_eq_of_matrix_zmod_lem_4 (W := W) (convex_measure_eq_lem_430 hE) (matrixZmodPrimeDef_2 p j) (matrix_det_eq_lem_96 (j := j) h)).1
      have row : (fun α => matrix_linear_prop_of_mvpoly_poly_lem_16 (matrixZmodPrimeDef_2 p j α) ![artinGaloisDef_1418 (matrix_linear_exists_lem g 0), artinGaloisDef_1418 (matrix_linear_exists_lem g 1)]) =
          ![zmodDef_278 p j 0, zmodDef_278 p j 1] := by
        funext α
        fin_cases α
        exacts [hg.schemes_curves_eq_zero_of_submodule_lem, hg.polynomial_rings_eq_lem_2424]
      rw [row, zmodDef_30, zmodDef_30, convex_measure_eq_lem_4176, convex_measure_eq_lem_4176] at e
      exact e
    rw [h_step_hyp_38152]
    exact convex_measure_eq_lem_3854 n₁ (convex_measure_eq_lem_5956 n₂)
  ·
    let τ : convexMeasureDef_312 := rho _ convexMeasureDef_470 (wittSubspaceDef_454 p j (a := 0) (b := 2) (c := 1) (d := 2) (by omega))
    have act : ∀ a : IsSubmoduleIffPred42 p j, convex_measure_eq_lem_1760 τ (artinGaloisDef_1418 a) = fun ω => artinGaloisDef_1418 a ω + (a 0 + a 1) * zmodDef_278 p j 2 ω :=
      fun a => by
        rw [matrix_linear_eq_lem_8320, matrix_linear_eq_lem_2866]
        funext ω
        simp only [zmodDef_278, artinGaloisDef_1418, zmod_eq_lem_1160, norm_eq_lem_112]
        ring
    have h_eq_hyp_370 := zmod_eq_lem_82 (j := j) h
    have h_step_hyp_1334 := congrArg (fun v : IsSubmoduleIffPred42 p j => v 0 + v 1) hg.complex_analytic_ne_zero_lem_6
    have k₂ := congrArg (fun v : IsSubmoduleIffPred42 p j => v 0 + v 1) hg.two
    generalize IsNormLePred22 j (6 : ZMod p) = polynomial_rings_prop_lem_1164 at h_step_hyp_1334 h_eq_hyp_370
    generalize IsNormLePred22 j (2 : ZMod p) = c2 at k₂ h_eq_hyp_370
    simp at h_step_hyp_1334 k₂
    have S1 : matrix_linear_exists_lem g 1 0 + matrix_linear_exists_lem g 1 1 = 0 := h_eq_hyp_370.mul_right_eq_zero.1 (by linear_combination h_step_hyp_1334 - k₂)
    have S0 : matrix_linear_exists_lem g 0 0 + matrix_linear_exists_lem g 0 1 = 1 := by linear_combination k₂ - c2 * S1
    have t₂ : convex_measure_eq_lem_1760 τ (zmodDef_278 p j 2) = zmodDef_278 p j 2 := by rw [act]; funext; simp
    refine ⟨τ, by rw [act]; funext; simp, by rw [act]; funext; simp, t₂, ?_⟩
    have K : zmodDef_6 p (zmodDef_28 p) (fun _ => l.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j 2)) (6 : ZMod p) =
        primeCardDef p l • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j 2) := by
      let B := convexMeasureDef_594 convexMeasureDef_470 (1 : MatrixLinearNs806 p j) 2
      have top : B.top W = IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j 2) := (matrix_linear_ne_zero_lem_40 1 2).top
      have := sum_mem_lem_820 p ((zmodDef_28 p).map (linear_recurrence_le_lem p)) (fun _ => (0 : W.M.F))
        (linear_recurrence_le_lem p ((6 : ZMod p) : OnePoint (ZMod p))) B.matrix_linear_eq_lem_3368 (fun _ _ => (abs_prop_lem_42 B.matrix_linear_eq_lem_3368).zero)
        (fun _ => l.toNNReal)
      rw [sum_eq_zero_lem_204, convex_measure_eq_lem_2438, Finset.sum_const, Finset.card_map, nsmul_eq_mul, top] at this
      simp only [convex_measure_eq_lem_2438] at this
      exact this
    have box := hx.convex_measure_eq_of_zmod_lem_328 h hG hE (zmodDef_28 p) ind (fun _ => l.toNNReal • IsMvpolyPolyIdealEqZeroPred12 W (zmodDef_278 p j 2))
      (fun _ _ => (closed_abs_eq_lem_2 _).1.smul _ _ (convex_measure_eq_lem_6708 IsMvpolyPolyMatrixExistsPred80.1)) (6 : ZMod p)
    rw [K] at box
    rw [convex_measure_eq_lem_5090 (primeCardDef p l • _), ← box, abs_mem_of_zmod_lem_2]
    exact congrArg (zmodDef_6 p (zmodDef_28 p) · _) (funext (matrix_linear_eq_of_zmod_lem_152 hx.convex_measure_eq_lem_1910 hy.convex_measure_eq_lem_1910 hx.le hy.le
      (convex_measure_iff_lem_102.2 ⟨hE, IsMvpolyPolyMatrixExistsPred80, ind⟩) (by rw [act, S0]; funext; simp)
      (by rw [act, S1]; funext; simp) t₂))
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs878
