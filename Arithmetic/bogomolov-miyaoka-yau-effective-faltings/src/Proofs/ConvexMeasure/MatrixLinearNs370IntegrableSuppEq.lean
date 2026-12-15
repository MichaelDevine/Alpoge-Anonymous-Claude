module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart23
public import Proofs.MatrixLinear.MatrixLinearNs370Conj

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs580 MatrixLinearNs1332
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

section h_step_hyp_25340
variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)
include hm
omit [Fact p.Prime] in
theorem ConvexMeasureNs1140.integrable_supp_eq_lem (hγ : ConvexMeasureNs1140 p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  refine Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C ?_
  filter_upwards [mem_ae_iff.2 hm] with μ hμ
  simpa using hC ⟨μ, hμ, rfl⟩
theorem ConvexMeasureNs1140.integral_eq_lem_212 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') : ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have int : ∀ {a b : ℝ → ℝ≥0}, ConvexMeasureNs1140 p a → ConvexMeasureNs1140 p b → Integrable (fun μ => (a μ * b μ : ℝ)) m :=
    fun ha hb => (ha.mul hb).integrable_supp_eq_lem hm
  rw [← integral_const_mul, ← integral_add (int hγ hγ) (int hγ' hγ')]
  refine .trans (integral_congr_ae (.of_forall fun μ => ?_))
    (integral_sub ((int hγ hγ).add (int hγ' hγ')) ((int hγ hγ').const_mul 2))
  simp only
  ring
end h_step_hyp_25340

namespace ConvexMeasureNs198
variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
theorem integral_ne_zero_lem_4 {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa using B.convex_measure_eq_lem_2454 (ConvexMeasureNs1140.const 0) 0 hd
include hγ hγ'
theorem lin_indep_integral_zmod_ne_zero_lem {d} (hd : d ≠ 0) : dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [hγ.integral_eq_lem_212 B.convex_measure_eq_zero_lem_168 hγ', abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, B.lin_indep_integral_zmod_eq_zero_lem_2 hγ hγ hd, B.lin_indep_integral_zmod_eq_zero_lem_2 hγ' hγ' hd,
    B.lin_indep_integral_zmod_eq_zero_lem_2 hγ hγ' hd]
private theorem convex_measure_eq_of_lin_indep_zmod_lem_6 {d d' : ArtinGaloisStruct14 p} (hd : LinearIndependent (ZMod p) ![d, d']) {φ} (hφ : MatrixLinearNs2146 p φ)
    (h₀ : φ d = 0) (h₁ : φ d' ≠ 0) : B.F γ d ⊞₂ B.F (γ + γ') d' = (B.F γ d ⊞₂ B.F γ d') ⊞₂ B.F γ' d' := by
  have ne : d ≠ 0 := hd.ne_zero 0
  have ne' : d' ≠ 0 := hd.ne_zero 1
  rw [B.convex_measure_eq_lem_6122 hγ hγ' ne']
  refine (CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_18 (B.matrix_linear_eq_lem_3368 hγ' hφ h₁) ?_ ?_).symm
  · rw [CoreArithmeticNs3666.ConvexMeasureNs1122, B.integral_ne_zero_of_lin_indep_zmod_lem hγ hγ' hd, B.integral_eq_zero_lem_22 hγ hγ' hφ ne h₀, add_zero]
  · rw [CoreArithmeticNs3666.ConvexMeasureNs1122, B.lin_indep_integral_zmod_eq_zero_lem_2 hγ hγ' ne', B.integral_eq_lem_466 hγ hγ' hφ h₁, add_neg_cancel]
end ConvexMeasureNs198

theorem MatrixLinearNs1332.lin_indep_zmod_prop_lem_14 (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : ArtinGaloisStruct14 p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have h₀ := DFunLike.congr_fun e 0
  have h₁ := DFunLike.congr_fun e 1
  simp at h₀ h₁
  simpa [h₀] using h₁

theorem ConvexMeasureNs198.convex_measure_eq_lem_1926 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ')
    (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  have hδ := hγ'.core_arithmetic_prop_lem_12 hγ.1
  have i₀ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : ArtinGaloisStruct14 p), Finsupp.single 1 1] := lin_indep_zmod_prop_lem_8 zero_ne_one
  have i₁ : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 + Finsupp.single 1 1 : ArtinGaloisStruct14 p), Finsupp.single 1 1] := by
    simpa using lin_indep_zmod_prop_lem_14 (1 : ZMod p)
  have split : γ' =ᵐ[B.m] γ + (γ' - γ) := by
    filter_upwards [mem_ae_iff.2 B.convex_measure_eq_zero_lem_168] with μ hμ using (add_tsub_cancel_of_le (le μ hμ)).symm
  have fin : ∀ c : ZMod p, MatrixLinearNs2146 p (Finsupp.lapply 1 - c • Finsupp.lapply 0) := fun c =>
    ⟨fun e => by simpa using LinearMap.congr_fun e (Finsupp.single 1 1),
      (eventually_ge_atTop 2).mono fun n hn => by
        simp [e, Finsupp.single_eq_of_ne (show 1 ≠ n by omega), Finsupp.single_eq_of_ne (show 0 ≠ n by omega)]⟩
  rw [B.convex_measure_eq_zero_lem_586 hγ' (hγ.add hδ) split (by simp), B.convex_measure_eq_of_lin_indep_zmod_lem_6 hγ hδ i₁ (fin 1) (by simp) (by simp),
    B.convex_measure_eq_of_lin_indep_zmod_lem_6 hγ hδ i₀ (fin 0) (by simp) (by simp), B.convex_measure_eq_of_lin_indep_zmod_lem_2 hγ i₀]

namespace ConvexMeasureNs1798
variable [W.IsDense] (O : ConvexMeasureNs1798 D η l G) (h : ConvexMeasureNs1122 p η l) (hG : CoreArithmeticNs3170 D η l j G) {g : MatrixLinearNs806 p j}
def ConvexMeasureNs724 (g : MatrixLinearNs806 p j) (y : O.T.N.F) : Prop :=
  ∀ i, CoreArithmeticNs3666.ConvexMeasureNs1122 (O.G' (matrix_linear_exists_lem g i)) (O.matrixLinearDef_336 g i) y ∧ tensorLiouvilleDef_126 (O.G' (matrix_linear_exists_lem g i)) y = 0
omit [W.IsDense] in
theorem convex_measure_mem_lem_444 (c : ℝ≥0) (u : W.M.F) : O.matrixLinearDef_1292 (c • u) = c • O.matrixLinearDef_1292 u := O.T.convex_measure_mem_lem_444 c u
include h hG
section IsAbsExistsPred384
variable {u u' : W.M.F} (hu : u ∈ IsAbsExistsPred384 G g) (hu' : u' ∈ IsAbsExistsPred384 G g)
include hu hu'
theorem convex_measure_eq_lem_3826 : O.matrixLinearDef_1292 (u ⊞₂ u') = O.matrixLinearDef_1292 u ⊞₂ O.matrixLinearDef_1292 u' := (matrix_linear_eq_lem_7658 h hG O.T hu hu').2.1
theorem convex_measure_eq_lem_7314 : tensorLiouvilleDef_126 (O.matrixLinearDef_1292 u) (O.matrixLinearDef_1292 u') = tensorLiouvilleDef_126 u u' := (matrix_linear_eq_lem_7658 h hG O.T hu hu').2.2
theorem convex_measure_eq_lem_1738 : dist (O.matrixLinearDef_1292 u) (O.matrixLinearDef_1292 u') = dist u u' := (matrix_linear_eq_lem_7658 h hG O.T hu hu').1
theorem zmod_eq_lem_280 (e : O.matrixLinearDef_1292 u = O.matrixLinearDef_1292 u') : u = u' := by
  rw [← dist_eq_zero, ← O.convex_measure_eq_lem_1738 h hG hu hu', e, dist_self]
end IsAbsExistsPred384

omit O in
theorem convex_measure_eq_of_zmod_lem_604 {L : towerBound → ZMod (p ^ (j + 1))} (hL : MatrixLinearNs1134 L) :
    tensorLiouvilleDef_126 (G.up (j + 1) L) (G.up (j + 1) L) = j * absDef_16 η := by
  rw [convex_measure_eq_zero_lem_266, hG.finrank_abs_zmod_eq_lem h (hL.comp (inj_zmod_eq_lem_18 j.le_succ))]
omit O in
theorem convex_measure_eq_lem_5916 (g : MatrixLinearNs806 p j) (i : ℕ) : MatrixLinearNs606 G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) :=
  have up := hG.zmod_lt_lem_36 h j.le_succ
  matrix_linear_prop_lem_2054 h hG g i up.1.eqv (by simpa using up.2.2.1) fun L hL => by simpa using convex_measure_eq_of_zmod_lem_604 h hG hL
omit O in
theorem convex_measure_eq_lem_5828 (g : MatrixLinearNs806 p j) (i : ℕ) : MatrixLinearNs606 G g (Finsupp.single i (1 : ℝ≥0)) (IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) :=
  matrix_linear_prop_lem_2054 h hG g i convex_measure_eq_zero_lem_496 (by simpa using convex_measure_eq_lem_2336) fun L hL => by
    simpa using (hG.zmod_lt_lem_36 h j.le_succ).2.2.2.2.1 L hL
theorem convex_measure_ne_zero_lem_34 (g : MatrixLinearNs806 p j) (i : ℕ) : tensorLiouvilleDef_126 (O.G' (matrix_linear_exists_lem g i)) (O.G' (matrix_linear_exists_lem g i)) = j * absDef_16 η := by
  rw [O.convex_measure_eq_lem_7314 h hG (convex_measure_eq_lem_5916 h hG g i).convex_measure_mem_lem_12 (convex_measure_eq_lem_5916 h hG g i).convex_measure_mem_lem_12, convex_measure_eq_of_zmod_lem_604 h hG (matrix_linear_eq_lem_12158 g i)]

theorem abs_eq_lem_1128 (g : MatrixLinearNs806 p j) {γ} (hγ : ConvexMeasureNs1140 p γ) {d} (hd : d ≠ 0) : O.ConvexMeasureNs724 g (O.Z.F γ d) := fun i =>
  ⟨((O.matrix_linear_eq_zero_lem_436 h hG g i).1.polynomial_rings_iff_lem_330 _).1 (O.matrix_linear_eq_zero_lem_1682 h hG hγ g i hd).1,
    ((O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_426 g i)).convex_measure_ne_zero_lem_166 hγ).1 d hd⟩
theorem abs_prop_lem_60 (g : MatrixLinearNs806 p j) : ConvexMeasureConeNs22 {y | O.ConvexMeasureNs724 g y} where
  zero i := ⟨convex_measure_eq_zero_lem_1000 _ _, convex_measure_eq_zero_lem_128 _⟩
  smul c y hy i := ⟨(hy i).1.smul c, by rw [convex_measure_eq_lem_5064, (hy i).2, mul_zero]⟩
  box x hx y hy i := ⟨CoreArithmeticNs3666.ConvexMeasureNs1122.box (O.matrix_linear_eq_zero_lem_436 h hG g i).1 (hx i).1 (hy i).1, by
    rw [CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_eq_lem_5946 (O.matrix_linear_eq_zero_lem_436 h hG g i).1 (hx i).1 (hy i).1, (hx i).2, (hy i).2, add_zero]⟩
theorem convex_measure_prop_lem_998 {y y' : O.T.N.F} (hy : O.ConvexMeasureNs724 g y) (hy' : O.ConvexMeasureNs724 g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (matrix_linear_exists_lem g 0) ⊞₂ b • O.G' (matrix_linear_exists_lem g 1)
    let x' := a' • O.G' (matrix_linear_exists_lem g 0) ⊞₂ b' • O.G' (matrix_linear_exists_lem g 1)
    tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 y y' ∧ (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  refine (convex_measure_eq_lem_2002 (abs_exists_lem_396 _ _).abs_mem_lem_326 (O.abs_prop_lem_60 h hG g) ?_ ⟨a, b, rfl⟩ ⟨a', b', rfl⟩ hy hy').2
  rintro _ ⟨a, b, rfl⟩ y hy
  obtain ⟨matrix_linear_eq_lem_3368, off⟩ := O.matrix_linear_eq_zero_lem_436 h hG g 1
  have abs_le_lem_984 := (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 (off _ ((hG.zmod_lt_lem_36 h j.le_succ).1.eqv.matrix_linear_prop_lem_1586 g one_ne_zero)).1
  rw [convex_measure_eq_lem_500, CoreArithmeticNs3666.ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 matrix_linear_eq_lem_3368 b) ((CoreArithmeticNs3666.ConvexMeasureNs1122.smul abs_le_lem_984 a).abs_eq_lem_10 b) ((hy 1).1.abs_eq_lem_10 b),
    convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_lem_500 y, convex_measure_eq_lem_500 y, (hy 0).2, (hy 1).2]
  simp
theorem convex_measure_eq_lem_7658 {y y' : O.T.N.F} (hy : O.ConvexMeasureNs724 g y) (hy' : O.ConvexMeasureNs724 g y') (a a' : ℝ≥0) :
    tensorLiouvilleDef_126 (a • O.G' (matrix_linear_exists_lem g 0) ⊞₂ y) (a' • O.G' (matrix_linear_exists_lem g 0) ⊞₂ y') = a * a' * (j * absDef_16 η) + tensorLiouvilleDef_126 y y' ∧
    (a • O.G' (matrix_linear_exists_lem g 0) ⊞₂ y) ⊞₂ (a' • O.G' (matrix_linear_exists_lem g 0) ⊞₂ y') = (a + a') • O.G' (matrix_linear_exists_lem g 0) ⊞₂ (y ⊞₂ y') := by
  simpa [convex_measure_le_lem_1476, O.convex_measure_ne_zero_lem_34 h hG, convex_measure_mem_lem_142] using O.convex_measure_prop_lem_998 h hG hy hy' a 0 a' 0
theorem convex_measure_eq_lem_3252 {y y' : O.T.N.F} (hy : O.ConvexMeasureNs724 g y) (hy' : O.ConvexMeasureNs724 g y') (a b : ℝ≥0) :
    (a • O.G' (matrix_linear_exists_lem g 0) ⊞₂ y) ⊞₂ (b • O.G' (matrix_linear_exists_lem g 1) ⊞₂ y') =
      (a • O.G' (matrix_linear_exists_lem g 0) ⊞₂ b • O.G' (matrix_linear_exists_lem g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa using (O.convex_measure_prop_lem_998 h hG hy hy' a 0 0 b).2
end ConvexMeasureNs1798

end PlacedTensorLiouville.MatrixLinearNs370
