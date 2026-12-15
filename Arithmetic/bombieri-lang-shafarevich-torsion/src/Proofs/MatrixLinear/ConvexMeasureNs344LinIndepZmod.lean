module

public import Proofs.ConvexMeasure.ConvexMeasureNs344SeqConvexMeasureSeq
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart17

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime]

section ConvexMeasureNs198
theorem lin_indep_zmod_prop_lem_6 {d d' : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := LinearIndependent.pair_iff.2 fun s t e => by
  have ht : t = 0 := by simpa [h, h'] using congrArg φ e
  exact ⟨by simpa [ht, hd] using e, ht⟩
theorem matrix_linear_eventually_lem_150 (a : ℕ) : MatrixLinearNs2146 p (Finsupp.lapply a) :=
  ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single a 1),
    (eventually_ne_atTop a).mono fun n hn => by simp [e, hn.symm]⟩

variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
  {d d' : ArtinGaloisStruct14 p} {φ φ' : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hφ' : MatrixLinearNs2146 p φ')
include hγ hγ' hφ hφ'
theorem IsMvpolyPolyEqPred34 (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.ConvexMeasureNs1268 k)
    (hk' : B.ConvexMeasureNs1268 k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by simp [e])
  have o₁ := B.matrix_linear_eq_lem_3368 hγ hφ h₁
  have o₂ := B.matrix_linear_eq_lem_3368 hγ' hφ' h₂
  have p₁ : ∀ k, B.ConvexMeasureNs1268 k → CoreArithmeticNs3666.ConvexMeasureNs1122 (B.F γ d) (B.H γ φ) k := fun k hk =>
    (o₁.polynomial_rings_iff_lem_330 k).1 ((hk.convex_measure_ne_zero_lem_166 hγ).2.2 d φ hφ h₁)
  have p₂ : ∀ k, B.ConvexMeasureNs1268 k → CoreArithmeticNs3666.ConvexMeasureNs1122 (B.F γ' d') (B.H γ' φ') k := fun k hk =>
    (o₂.polynomial_rings_iff_lem_330 k).1 ((hk.convex_measure_ne_zero_lem_166 hγ').2.2 d' φ' hφ' h₂)
  have p₃ : CoreArithmeticNs3666.ConvexMeasureNs1122 (B.F γ' d') (B.H γ' φ') (B.F γ d) := by
    rw [CoreArithmeticNs3666.ConvexMeasureNs1122, B.integral_ne_zero_of_lin_indep_zmod_lem hγ hγ' (lin_indep_zmod_prop_lem_6 hd h₃ h₂), B.integral_eq_zero_lem_22 hγ hγ' hφ' hd h₃, add_zero]
  rw [← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 o₂ (CoreArithmeticNs3666.ConvexMeasureNs1122.box o₂ (p₂ k hk) p₃) (p₂ k' hk'), convex_measure_eq_lem_5090 _ k',
    ← CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 o₁ (p₁ k' hk') (p₁ k hk), convex_measure_eq_lem_5090 k' k,
    CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 o₂ (p₂ _ (B.abs_ne_zero_lem_122.cone.box _ hk _ hk')) p₃]
theorem integral_le_lem_2 (hδ : ConvexMeasureNs1140 p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0) (h₃ : φ' d = 0)
    (h₄ : φ' d' = 1) : ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ tensorLiouvilleDef_126 (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have hd' : d' ≠ 0 := fun e => by simp [e] at h₄
  have hs : d + d' ≠ 0 := fun e => by simpa [h₁, h₂] using congrArg φ e
  have li := lin_indep_zmod_prop_lem_6 hd h₃ (h₄.trans_ne one_ne_zero)
  have h_eq_hyp_3382 := lin_indep_zmod_prop_lem_6 (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : MatrixLinearNs2146 p (φ' - φ) := ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d',
    (hφ.2.and hφ'.2).mono fun n hn => by simp [hn.1, hn.2]⟩
  obtain ⟨𝒦, flat, mem, -⟩ := B.convex_measure_mem_lem_68 ![d', d + d'] ![φ' - φ, φ] (Fin.forall_fin_two.2 ⟨hψ, hφ⟩)
    (by simp [Fin.forall_fin_two, h₁, h₂, h₃, h₄])
  have h_eq_hyp_904 := hγ.core_arithmetic_prop_lem_12 hδ.1
  have h_eq_hyp_9680 := hγ'.core_arithmetic_prop_lem_12 hδ.1
  have split : B.F γ d' ⊞₂ B.F γ' (d + d') =
      (B.F δ d ⊞₂ B.F δ d') ⊞₂ (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d')) := by
    rw [← B.convex_measure_eq_of_lin_indep_zmod_lem_2 hδ li, convex_measure_eq_lem_5090 _ (B.F δ d')]
    conv_lhs => rw [← add_tsub_cancel_of_le le, ← add_tsub_cancel_of_le le', B.convex_measure_eq_lem_6122 hδ h_eq_hyp_904 hd', B.convex_measure_eq_lem_6122 hδ h_eq_hyp_9680 hs]
    exact convex_measure_eq_lem_4540 flat (mem _ 0 hδ).1 (mem _ 0 h_eq_hyp_904).1 (mem _ 1 hδ).1 (mem _ 1 h_eq_hyp_9680).1
  have i₁ := convex_measure_le_lem_3684 (B.F δ d) (B.F δ d ⊞₂ B.F δ d') (B.F (γ - δ) d' ⊞₂ B.F (γ' - δ) (d + d'))
  have i₂ := convex_measure_le_lem_3684 (B.F δ d) (B.F δ d) (B.F δ d')
  have i₃ := convex_measure_le_lem_3684 (B.F δ d) (B.F (γ - δ) d') (B.F (γ' - δ) (d + d'))
  rw [B.lin_indep_integral_zmod_eq_zero_lem_2 hδ hδ hd, B.integral_ne_zero_of_lin_indep_zmod_lem hδ hδ li] at i₂
  rw [B.integral_ne_zero_of_lin_indep_zmod_lem hδ h_eq_hyp_904 li, B.integral_ne_zero_of_lin_indep_zmod_lem hδ h_eq_hyp_9680 h_eq_hyp_3382] at i₃
  rw [split]
  linarith
end ConvexMeasureNs198

variable {W : primeZmodDef_40 p} {j : ℕ}
theorem zmod_eq_lem_800 (m : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 m : IsSubmoduleIffPred42 p j) = Finsupp.single m 1 := by
  rw [zmodZmodDef_66, Finsupp.mapRange_single, zmod_lt_lem_44]
theorem zmod_eq_lem_568 (a b : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (a + b) = zmodZmodDef_66 a + zmodZmodDef_66 b := Finsupp.mapRange_add zmod_eq_lem_190 a b
theorem matrix_linear_ne_zero_lem_162 (m : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 m : IsSubmoduleIffPred42 p j) ≠ 0 := by simp [zmod_eq_lem_800]
theorem matrix_linear_exists_lem_640 : ConvexMeasureSeqNs fun m => artinGaloisDef_1418 (convexMeasureDef_40 m : IsSubmoduleIffPred42 p j) := fun _ _ _ i => matrix_linear_eq_lem_5946 1 i
theorem matrix_linear_eq_lem_9650 {m : ℕ} (hm : m ≠ 0) : ∃ g : MatrixLinearNs806 p j, matrix_linear_exists_lem g 0 = convexMeasureDef_40 0 + convexMeasureDef_40 m ∧ matrix_linear_exists_lem g m = convexMeasureDef_40 m := by
  obtain ⟨g, hg⟩ := zmod_eq_of_lin_indep_lem_2 (p := p) (n := j) ![convexMeasureDef_40 m, convexMeasureDef_40 0 + convexMeasureDef_40 m] (by
    convert lin_indep_zmod_prop_lem_6 (p := p) (d := Finsupp.single m (1 : ZMod p))
      (d' := Finsupp.single 0 (1 : ZMod p) + Finsupp.single m (1 : ZMod p)) (φ := Finsupp.lapply 0)
      (by simp) (by simp [hm.symm]) (by simp [hm.symm]) using 1
    funext i
    fin_cases i <;> simp [zmod_eq_lem_568, zmod_eq_lem_800]) ⟨![m, 0], by
      intro a b
      fin_cases a <;> fin_cases b <;> simp [hm, hm.symm]⟩
  exact ⟨g, hg 1, hg 0⟩
theorem matrix_linear_eq_lem_6540 (g : MatrixLinearNs806 p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g b)) := by
  have level : ∀ (n n' : W.M.F) (c : ℝ≥0), core_arithmetic_eq_of_matrix_lem_476 n n' c = c • n := fun n n' c => by
    simp [core_arithmetic_eq_of_matrix_lem_476, Real.toNNReal_of_nonpos (neg_nonpos.2 c.coe_nonneg)]
  have supp : (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)).support = {a, b} := by
    ext i
    by_cases h : i = a <;> by_cases h' : i = b <;> simp_all [Finsupp.single_apply, eq_comm]
  rw [ConvexMeasureNs86, supp, convex_measure_eq_lem_6586 hab, (matrix_linear_ne_zero_lem_40 g a).top, (matrix_linear_ne_zero_lem_40 g b).top]
  simp [hab, hab.symm, level]

variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j} {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l)
  (hG : CoreArithmeticNs3170 D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : ConvexMeasureNs1340 W (j + 1)} (hx : O.Lift ϱ β x) {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem zmod_eq_lem_58 (c : ℝ≥0) : Eqv fun E : towerBound → ZMod (p ^ (j + 1)) => c • IsMvpolyPolyIdealEqZeroPred12 W E := fun g E hE => by
  rw [smul_comm, convex_measure_eq_lem_5350 g hE.1]
include h hG
theorem convex_measure_eq_lem_5828 (g : MatrixLinearNs806 p j) (i : ℕ) (c : ℝ≥0) : MatrixLinearNs606 G g (Finsupp.single i c) (c • IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) :=
  matrix_linear_prop_lem_2054 h hG g i (zmod_eq_lem_58 c) (convex_measure_eq_lem_2336.smul c) fun L hL => by
    rw [convex_measure_eq_lem_1146, (hG.zmod_lt_lem_36 h j.le_succ).2.2.2.2.1 L hL]
include hx hm
theorem matrix_linear_prop_lem_2122 (hc : c ≠ 0) (le : c ≤ ϱ) :
    MatrixLinearNs606 G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ)) (convexMeasureDef_140 c x (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 m))) := by
  obtain ⟨g, g₀, g₁⟩ := matrix_linear_eq_lem_9650 (p := p) (j := j) hm
  have h_lt_hyp_82 : ϱ ≠ 0 := (pos_iff_ne_zero.2 hc |>.trans_le le).ne'
  have := MatrixLinearNs606.box h hG (hx.integral_eq_lem_192 h hG g m) (convex_measure_eq_lem_5828 h hG g 0 c)
  rw [g₀, g₁, artinGaloisDef_1418, artinGaloisDef_1418, zmod_eq_lem_1160] at this
  refine MatrixLinearNs606.congr h hG this ?_
  rw [matrix_linear_eq_lem_6540 g hm h_lt_hyp_82 hc, matrix_linear_eq_lem_6540 1 hm h_lt_hyp_82 hc, g₀, g₁, artinGaloisDef_1418, artinGaloisDef_1418, zmod_eq_lem_1160, convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (ϱ • _)]
  exact Le.convex_measure_eq_lem_996 (zmod_eq_lem_58 c) (convex_measure_eq_lem_2336.smul c) le _ _ (matrix_linear_exists_lem_640.mvpoly_poly_eq_lem_28 hm.symm)

theorem matrix_linear_eq_lem_3678 (le : c ≤ ϱ) : O.matrixLinearDef_1292 (convexMeasureDef_140 c x (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 m))) =
    ((ϱ • O.G' (convexMeasureDef_40 m) ⊞₂ c • O.G' (convexMeasureDef_40 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.matrixLinearDef_1292 (c • LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m))) := by
  obtain ⟨g, g₀, g₁⟩ := matrix_linear_eq_lem_9650 (p := p) (j := j) hm
  have pair := matrix_linear_exists_lem_640 (p := p) (j := j).mvpoly_poly_eq_lem_28 hm.symm
  have exp_norm_eq_lem_16 : MatrixLinearNs1134 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (convexMeasureDef_40 m : IsSubmoduleIffPred42 p j)) (artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m : IsSubmoduleIffPred42 p j))) := by
    rw [artinGaloisDef_1418, artinGaloisDef_1418, zmod_eq_lem_1160]
    exact convex_measure_eq_lem_2390 pair
  have hS := convex_measure_eq_lem_7358 exp_norm_eq_lem_16
  have IsPolynomialRingsExistsPred102 : zmodZmodDef_66 (convexMeasureDef_40 0 + convexMeasureDef_40 m : IsSubmoduleIffPred42 p j) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [zmod_eq_lem_568, zmod_eq_lem_800, zmod_eq_lem_800]
  have h_step_hyp_1676 : zmodZmodDef_66 (convexMeasureDef_40 0 + convexMeasureDef_40 m : IsSubmoduleIffPred42 p j) ≠ 0 := fun e => by simpa [IsPolynomialRingsExistsPred102, hm.symm] using DFunLike.congr_fun e 0
  have mvpoly_poly_le_of_submodule_lem := (O.convex_measure_prop_lem_18 h hG).smul h hG c
  have prop_fld_1360 := fun c => (O.convex_measure_prop_lem_1486 h hG).smul h hG c
  simp only [mul_one] at mvpoly_poly_le_of_submodule_lem prop_fld_1360
  have split : convexMeasureDef_140 c x (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 m)) = (x (artinGaloisDef_1418 (convexMeasureDef_40 m)) ⊞₂ c • convexMeasureDef_394 G (artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m))) ⊞₂
      c • LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m)) := by
    rw [← (convex_measure_eq_lem_3186 (convex_measure_eq_lem_6820 exp_norm_eq_lem_16) (hx.convex_measure_eq_lem_1910.coreArithmeticDef_824 _ (convex_measure_eq_lem_6298 exp_norm_eq_lem_16)) (hx.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_6298 exp_norm_eq_lem_16))
      (mvpoly_poly_le_of_submodule_lem.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem hS) ((closed_abs_eq_lem_2 _).1.smul c _ ((hG.convex_measure_eq_lem_7404 h).eqv.polynomial_rings_exists_lem hS))).2, ← convex_measure_eq_lem_5054, hG.convex_measure_eq_lem_3322 h hS,
      artinGaloisDef_1418, artinGaloisDef_1418, artinGaloisDef_1418, zmod_eq_lem_1160]
    rfl
  have u₁ := hx.integral_eq_lem_192 h hG g m
  have tensorLiouvilleDef_56 := mvpoly_poly_le_of_submodule_lem.integral_eq_lem_192 h hG g 0
  have u₃ := convex_measure_eq_lem_5828 h hG g 0 c
  have v₁ := (prop_fld_1360 ϱ).integral_eq_lem_192 h hG g m
  have v₂ := (prop_fld_1360 c).integral_eq_lem_192 h hG g 0
  have w₁ := (prop_fld_1360 ϱ).integral_eq_lem_192 h hG 1 m
  have w₂ := (prop_fld_1360 c).integral_eq_lem_192 h hG 1 0
  have C0 := (matrix_linear_eventually_lem_82 h hG g 0).2
  rw [g₀] at tensorLiouvilleDef_56 u₃ v₂ C0
  rw [g₁] at u₁ v₁
  have add : ∀ᶠ d in atTop, tensorLiouvilleDef_126 (convexMeasureDef_100 G d) ((x (artinGaloisDef_1418 (convexMeasureDef_40 m)) ⊞₂ c • convexMeasureDef_394 G (artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m))) ⊞₂
      c • LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m))) = tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (x (artinGaloisDef_1418 (convexMeasureDef_40 m)) ⊞₂ c • convexMeasureDef_394 G (artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m))) +
        tensorLiouvilleDef_126 (convexMeasureDef_100 G d) (c • LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m))) := by
    filter_upwards [MatrixLinearNs606.box h hG u₁ tensorLiouvilleDef_56, MatrixLinearNs606.box h hG u₁ u₃, C0] with d e₁ e₂ e₃
    have e₃ := (e₃ ⊥ bot_le).1
    rw [matrix_linear_le_lem_1788 h hG] at e₃
    rw [← split, e₁.2, convex_measure_eq_lem_5064, e₃, mul_zero, add_zero, ← e₂.2, artinGaloisDef_1418, artinGaloisDef_1418, artinGaloisDef_1418, zmod_eq_lem_1160]
    rfl
  have h_step_hyp_33050 : ϱ • O.G' (convexMeasureDef_40 m) ⊞₂ c • O.G' (convexMeasureDef_40 0 + convexMeasureDef_40 m) = ϱ • O.G' (convexMeasureDef_40 m) ⊞₂ c • O.G' (convexMeasureDef_40 0) := by
    have e := (prop_fld_1360 c).mono h hG (prop_fld_1360 ϱ) le (fun _ _ => by simp) _ _ pair
    rw [← zmod_eq_lem_1160, convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 (c • _)] at e
    simp only [← O.T.convex_measure_mem_lem_444]
    rw [← (matrix_linear_eq_lem_7658 h hG O.T (subset_closure ⟨_, v₁⟩) (subset_closure ⟨_, v₂⟩)).2.1, e]
    exact (matrix_linear_eq_lem_7658 h hG O.T (subset_closure ⟨_, w₁⟩) (subset_closure ⟨_, w₂⟩)).2.1
  have abs_le_lem_984 : ∀ (c : ℝ≥0) (a : IsSubmoduleIffPred42 p j), zmodZmodDef_66 a ≠ 0 → O.Z.ConvexMeasureNs1268 (c • O.G' a) := fun c a ha =>
    O.Z.abs_ne_zero_lem_122.cone.smul c _ (O.matrix_linear_eq_lem_3346 h hG ha)
  have const : c • (1 : ℝ → ℝ≥0) = fun _ => c := funext fun _ => mul_one c
  rw [split, ConvexMeasureNs1798.matrixLinearDef_1292, (O.T.tensor_liouville_eq_lem_688 add).2, (matrix_linear_eq_lem_7658 h hG O.T (subset_closure ⟨_, u₁⟩) (subset_closure ⟨_, tensorLiouvilleDef_56⟩)).2.1,
    ← ConvexMeasureNs1798.matrixLinearDef_1292, ← ConvexMeasureNs1798.matrixLinearDef_1292, hx.convex_measure_eq_lem_4662 h hG (matrix_linear_ne_zero_lem_162 m), mvpoly_poly_le_of_submodule_lem.convex_measure_eq_lem_4662 h hG h_step_hyp_1676, IsPolynomialRingsExistsPred102, zmod_eq_lem_800, const,
    IsMvpolyPolyEqPred34 O.Z hx.convex_measure_ne_zero_lem_166 (ConvexMeasureNs1140.const c) (matrix_linear_eventually_lem_150 m) (matrix_linear_eventually_lem_150 0) (by simp) (by simp [hm.symm])
      (by simp [hm.symm]) (abs_le_lem_984 _ _ (matrix_linear_ne_zero_lem_162 m)) (abs_le_lem_984 _ _ h_step_hyp_1676), h_step_hyp_33050]

omit hx hm in
theorem integral_le_lem_94 (m : ℕ) : norm_integral_eq_of_measurable_lem (O.G' (convexMeasureDef_40 m)) ^ 2 = j * absDef_16 η := by
  rw [ConvexMeasureNs1798.G', ConvexMeasureNs1798.matrixLinearDef_1292, ConvexMeasureNs826.ConvexMeasureNs2184.convexMeasureDef_370, (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ _ 0).2]
  exact hG.finrank_abs_zmod_eq_lem h ((submodule_zmod_eq_lem_20 (matrix_linear_ne_zero_lem_162 m)).comp (inj_zmod_eq_lem_18 j.le_succ))

theorem sum_le_lem_4 (le : c ≤ ϱ) : c * c * (j * absDef_16 η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
    tensorLiouvilleDef_126 (O.matrixLinearDef_1292 (convexMeasureDef_140 c x (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 m))))
      (c • O.G' (convexMeasureDef_40 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ : ConvexMeasureNs1140 p ((fun _ => c) ⊓ β) := (ConvexMeasureNs1140.const c).min hx.convex_measure_ne_zero_lem_166.1
  have pair := matrix_linear_exists_lem_640 (p := p) (j := j).mvpoly_poly_eq_lem_28 hm.symm
  have exp_norm_eq_lem_16 : MatrixLinearNs1134 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j)) (artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m : IsSubmoduleIffPred42 p j))) := by
    rw [artinGaloisDef_1418, artinGaloisDef_1418, zmod_eq_lem_1160]
    exact convex_measure_eq_lem_792 pair
  have h_le_hyp_672 := (O.convex_measure_prop_lem_1486 h hG).convex_measure_eq_lem_1910
  have complex_analytic_mem_lem_166 : ConvexMeasureConeNs2 (artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m : IsSubmoduleIffPred42 p j)) (c • LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m))) :=
    (closed_abs_eq_lem_2 _).1.smul c _ ((hG.convex_measure_eq_lem_7404 h).eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_7358 exp_norm_eq_lem_16))
  have k₀ := O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_162 0)
  have k₁ := O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_162 m)
  have cone := O.Z.abs_ne_zero_lem_122.cone
  have ne : ∀ m, (Finsupp.single m 1 : ArtinGaloisStruct14 p) ≠ 0 := fun m => by simp
  have ne' : (Finsupp.single 0 1 + Finsupp.single m 1 : ArtinGaloisStruct14 p) ≠ 0 := fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0
  have a₁ : 0 ≤ tensorLiouvilleDef_126 (O.G' (convexMeasureDef_40 0)) (O.G' (convexMeasureDef_40 m)) :=
    (convex_measure_eq_zero_lem_192 (convex_measure_eq_lem_6820 pair) (h_le_hyp_672.coreArithmeticDef_824 _ (convex_measure_eq_lem_6298 pair)) (h_le_hyp_672.eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_6298 pair))
      (h_le_hyp_672.eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_7358 pair))).ge.trans (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ _ _).1
  have a₂ : 0 ≤ tensorLiouvilleDef_126 (O.G' (convexMeasureDef_40 0)) (O.matrixLinearDef_1292 (c • LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m)))) :=
    (convex_measure_eq_zero_lem_192 (convex_measure_eq_lem_6820 exp_norm_eq_lem_16) (h_le_hyp_672.coreArithmeticDef_824 _ (convex_measure_eq_lem_6298 exp_norm_eq_lem_16)) (h_le_hyp_672.eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_6298 exp_norm_eq_lem_16)) complex_analytic_mem_lem_166).ge.trans
      (FilteredRingGrading.convex_measure_le_lem_168 _ _ _ _ _).1
  have a₃ := convex_measure_le_lem_3684 (O.G' (convexMeasureDef_40 0)) (ϱ • O.G' (convexMeasureDef_40 m)) (c • O.G' (convexMeasureDef_40 0))
  have a₄ := convex_measure_le_lem_3684 (O.G' (convexMeasureDef_40 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, integral_le_lem_94 h hG] at a₃
  rw [(k₀.convex_measure_ne_zero_lem_166 hx.convex_measure_ne_zero_lem_166).1 _ (ne m), (k₀.convex_measure_ne_zero_lem_166 (ConvexMeasureNs1140.const c)).1 _ ne'] at a₄
  have b₁ := (ConvexMeasureNs198.ConvexMeasureNs1268.convex_measure_ne_zero_lem_166 (cone.box _ (cone.smul ϱ _ k₁) _ (cone.smul c _ k₀)) hδ).1 _ (ne 0)
  have b₂ := integral_le_lem_2 O.Z hx.convex_measure_ne_zero_lem_166 (ConvexMeasureNs1140.const c) (matrix_linear_eventually_lem_150 0) (matrix_linear_eventually_lem_150 m) hδ inf_le_right inf_le_left
    (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp) (by simp [hm.symm]) (by simp [hm]) (by simp)
  have b₃ := O.nat_deg_exists_lem_2 h hG hδ (complex_analytic_mem_lem_166.mono (Z' := IsPrimeLePred116 (IsZmodLePred12 _ convexMeasureDef_470 _)) fun _ _ e =>
    matrix_linear_prop_of_supp_zmod_lem_2 convexMeasureDef_470 (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩) (ne 0)
  have three : ∀ z k b w : O.T.N.F, tensorLiouvilleDef_126 z k + tensorLiouvilleDef_126 z b + tensorLiouvilleDef_126 z w ≤ tensorLiouvilleDef_126 z ((k ⊞₂ b) ⊞₂ w) := fun z k b w =>
    (add_le_add (convex_measure_le_lem_3684 z k b) le_rfl).trans (convex_measure_le_lem_3684 z _ w)
  rw [matrix_linear_eq_lem_3678 h hG hx hm le]
  refine le_trans ?_ (convex_measure_le_lem_3684 _ _ _)
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500 _ (O.G' _), convex_measure_eq_lem_500 _ (O.Z.F _ _)]
  refine add_le_add ?_ (le_trans ?_ (three _ _ _ _))
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ (three _ _ _ _)) c.2
    linarith [mul_nonneg ϱ.coe_nonneg a₁]
  · rw [convex_measure_eq_lem_500] at b₁
    linarith

end PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
