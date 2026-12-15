module

public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart57

public import Proofs.MatrixLinear.MatrixLinearNs370ConjPart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198
export _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198 (X matrix_linear_eq_lem_3368)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_mem_lem_64 convex_measure_eq_lem_5268)
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory

open scoped NNReal BigOperators

noncomputable section

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370

open CoreArithmeticNs3666 CoreArithmeticNs176 MatrixLinearNs580 MatrixLinearNs1332

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j}

section h_step_hyp_25340

variable {γ γ' : ℝ → ℝ≥0} {m : Measure ℝ} [IsFiniteMeasure m] (hm : m (Set.Ico 1 (p : ℝ))ᶜ = 0)

include hm

omit [Fact p.Prime] in
theorem ConvexMeasureNs1140.integrable_supp_eq_lem (hγ : ConvexMeasureNs1140 p γ) : Integrable (fun μ => (γ μ : ℝ)) m := by
  obtain ⟨C, hC⟩ := hγ.2
  exact Integrable.of_bound hγ.1.coe_nnreal_real.aestronglyMeasurable C
    ((show ∀ᵐ μ ∂m, μ ∈ Set.Ico 1 (p : ℝ) from hm).mono fun μ hμ => by simpa using hC ⟨μ, hμ, rfl⟩)

theorem ConvexMeasureNs1140.integral_eq_lem_212 (hγ : ConvexMeasureNs1140 p γ) (hγ' : ConvexMeasureNs1140 p γ') :
    ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂m =
    ∫ μ, (γ μ * γ μ : ℝ) ∂m + ∫ μ, (γ' μ * γ' μ : ℝ) ∂m - 2 * ∫ μ, (γ μ * γ' μ : ℝ) ∂m := by
  have i : ∀ {δ δ' : ℝ → ℝ≥0}, ConvexMeasureNs1140 p δ → ConvexMeasureNs1140 p δ' →
      Integrable (fun μ => (δ μ : ℝ) * δ' μ) m := fun h h' => by
    simpa using ConvexMeasureNs1140.integrable_supp_eq_lem hm (h.mul h')
  rw [← integral_add (i hγ hγ) (i hγ' hγ'), ← integral_const_mul, ← integral_sub]
  · congr 1 with μ; ring
  · exact (i hγ hγ).add (i hγ' hγ')
  · exact (i hγ hγ').const_mul 2

end h_step_hyp_25340

namespace ConvexMeasureNs198
open _root_.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs198

variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)
  (hγ' : ConvexMeasureNs1140 p γ')

theorem integral_ne_zero_lem_4 {d} (hd : d ≠ 0) : B.F 0 d = 0 := by
  simpa [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] using B.convex_measure_eq_lem_2454 (ConvexMeasureNs1140.const 1) 0 hd

include hγ hγ'

theorem lin_indep_integral_zmod_ne_zero_lem {d} (hd : d ≠ 0) :
    dist (B.F γ d) (B.F γ' d) ^ 2 = ∫ μ, ((γ μ : ℝ) - γ' μ) ^ 2 ∂B.m := by
  rw [abs_le_lem_16, ← convex_measure_eq_zero_lem_266, ← convex_measure_eq_zero_lem_266, B.lin_indep_integral_zmod_eq_zero_lem_2 hγ hγ hd, B.lin_indep_integral_zmod_eq_zero_lem_2 hγ' hγ' hd, B.lin_indep_integral_zmod_eq_zero_lem_2 hγ hγ' hd,
    ConvexMeasureNs1140.integral_eq_lem_212 B.convex_measure_eq_zero_lem_168 hγ hγ']

end ConvexMeasureNs198

theorem MatrixLinearNs1332.lin_indep_zmod_prop_lem_14 (c : ZMod p) : LinearIndependent (ZMod p)
    ![(Finsupp.single 0 1 + c • Finsupp.single 1 1 : ArtinGaloisStruct14 p), Finsupp.single 1 1] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have h0 := congrArg (fun f => f 0) hst; have h1 := congrArg (fun f => f 1) hst
  simp at h0 h1
  exact ⟨h0, by simpa [h0] using h1⟩

theorem ConvexMeasureNs198.convex_measure_eq_lem_1926 {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) {γ γ' : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)
    (hγ' : ConvexMeasureNs1140 p γ') (le : ∀ μ ∈ Set.Ico (1 : ℝ) p, γ μ ≤ γ' μ) :
    B.F γ (Finsupp.single 0 1 + Finsupp.single 1 1) ⊞₂ B.F γ' (Finsupp.single 1 1) =
      B.F γ (Finsupp.single 0 1) ⊞₂ B.F γ' (Finsupp.single 1 1) := by
  set a : ArtinGaloisStruct14 p := Finsupp.single 0 1
  set b : ArtinGaloisStruct14 p := Finsupp.single 1 1
  have e1 : b ≠ 0 := by simp [b]
  have hδ := hγ'.core_arithmetic_prop_lem_12 hγ.1
  have eq : B.F γ' b = B.F γ b ⊞₂ B.F (γ' - γ) b := by
    rw [← B.convex_measure_eq_lem_6122 hγ hδ e1]
    exact B.convex_measure_eq_zero_lem_586 hγ' (hγ.add hδ) ((show ∀ᵐ μ ∂B.m, μ ∈ Set.Ico 1 (p : ℝ) from B.convex_measure_eq_zero_lem_168).mono
      fun μ hμ => by simp [add_tsub_cancel_of_le (le μ hμ)]) e1
  have fin : MatrixLinearNs2146 p (IsZmodEventuallyPred p 1 - IsZmodEventuallyPred p 0) :=
    ⟨fun h0 => by simpa [e, IsZmodEventuallyPred] using LinearMap.congr_fun h0 (e p 1),
      (eventually_gt_atTop 1).mono fun m hm => by simp [show 1 ≠ m by omega, show 0 ≠ m by omega]⟩
  obtain ⟨K, f, k, -⟩ := B.convex_measure_mem_lem_68 ![a + b, b]
    ![IsZmodEventuallyPred p 0, IsZmodEventuallyPred p 1 - IsZmodEventuallyPred p 0] (fun α => by fin_cases α <;> simp [convex_measure_eq_lem_5268, fin])
    fun α β => by fin_cases α <;> fin_cases β <;> simp [IsZmodEventuallyPred, a, b]
  obtain ⟨K', f', k', -⟩ := B.convex_measure_mem_lem_68 ![a, b]
    ![IsZmodEventuallyPred p 0, IsZmodEventuallyPred p 1] (fun α => by fin_cases α <;> simp [convex_measure_eq_lem_5268])
    fun α β => by fin_cases α <;> fin_cases β <;> simp [IsZmodEventuallyPred, a, b]
  rw [eq, ← f.convex_measure_eq_lem_18 (show B.F γ (a + b) ∈ K from (k γ 0 hγ).1)
    (show B.F γ b ∈ K from (k γ 1 hγ).1)
    (show B.F (γ' - γ) b ∈ K from (k _ 1 hδ).1),
    B.convex_measure_eq_of_lin_indep_zmod_lem_2 hγ (by simpa [a, b] using lin_indep_zmod_prop_lem_14 (p := p) 1),
    f'.convex_measure_eq_lem_18 (show B.F γ a ∈ K' from (k' γ 0 hγ).1)
      (show B.F γ b ∈ K' from (k' γ 1 hγ).1)
      (show B.F (γ' - γ) b ∈ K' from (k' _ 1 hδ).1)]

private theorem poly_eq_lem_2 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' x) (hy : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' y) (hx0 : tensorLiouvilleDef_126 n x = 0)
    (hy0 : tensorLiouvilleDef_126 n y = 0) (a b : ℝ≥0) :
    tensorLiouvilleDef_126 (a • n ⊞₂ x) (b • n ⊞₂ y) = a * b * tensorLiouvilleDef_126 n n + tensorLiouvilleDef_126 x y ∧
      (a • n ⊞₂ x) ⊞₂ (b • n ⊞₂ y) = (a + b) • n ⊞₂ (x ⊞₂ y) := by
  have hn := convex_measure_eq_lem_1828 h
  have matrix_linear_eq_lem_13512 := ((hn.smul a).box h hx).abs_eq_lem_10 b
  refine ⟨?_, ?_⟩
  · rw [convex_measure_eq_lem_5090 (b • n), ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 h b) (hy.abs_eq_lem_10 b) matrix_linear_eq_lem_13512, convex_measure_eq_lem_500 _ y,
      convex_measure_eq_lem_500 _ (b • n), convex_measure_eq_lem_5090 (a • n),
      ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 h a) (hx.abs_eq_lem_10 a) (hy.abs_eq_lem_10 a),
      ConvexMeasureNs1122.convex_measure_le_lem_3684 (convex_measure_eq_zero_lem_706 h a) (hx.abs_eq_lem_10 a) ((hn.smul b).abs_eq_lem_10 a)]
    simp only [convex_measure_eq_lem_1146, convex_measure_eq_lem_5064]
    rw [convex_measure_eq_lem_500 y n, hy0, hx0, convex_measure_eq_lem_500 y x]
    ring
  · rw [convex_measure_eq_lem_5090 (b • n) y, ← ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 h b) matrix_linear_eq_lem_13512 (hy.abs_eq_lem_10 b), convex_measure_eq_lem_5090 (a • n) x,
      convex_measure_eq_lem_5090 (x ⊞₂ a • n) y, ← ConvexMeasureNs1122.convex_measure_eq_lem_18 (convex_measure_eq_zero_lem_706 h a) (hy.abs_eq_lem_10 a) (hx.abs_eq_lem_10 a),
      (ConvexMeasureNs1122.convex_measure_eq_lem_7110 h (hy.box h hx) a b).1, convex_measure_eq_lem_5090 (y ⊞₂ x), convex_measure_eq_lem_5090 y x]

private theorem convex_measure_eq_lem_3836 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {n n' x y : X}
    (h : n ⊞₂ n' = 0) (hx : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' x) (hy : CoreArithmeticNs3666.ConvexMeasureNs1122 n n' y) (hx0 : tensorLiouvilleDef_126 n x = 0)
    (hy0 : tensorLiouvilleDef_126 n y = 0) (a : ℝ≥0) : (a • n ⊞₂ x) ⊞₂ y = a • n ⊞₂ (x ⊞₂ y) := by
  simpa [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] using (poly_eq_lem_2 h hx hy hx0 hy0 a 0).2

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
  rw [convex_measure_eq_zero_lem_266, ConvexMeasureNs1340.up, hG.finrank_abs_zmod_eq_lem h (hL.comp (inj_zmod_eq_lem_18 j.le_succ))]

omit O in
theorem convex_measure_eq_lem_5916 (g : MatrixLinearNs806 p j) (i : ℕ) :
    MatrixLinearNs606 G g (Finsupp.single i (1 : ℝ≥0)) (G.up (j + 1) (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) := by
  simpa using (convex_measure_prop_lem_168 h hG g i 1).2

omit O in
theorem convex_measure_eq_lem_5828 (g : MatrixLinearNs806 p j) (i : ℕ) :
    MatrixLinearNs606 G g (Finsupp.single i (1 : ℝ≥0)) (IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) := by
  simpa [ConvexMeasureNs86, convex_measure_mem_lem_64, (matrix_linear_ne_zero_lem_40 g i).top, core_arithmetic_eq_of_matrix_lem_476, Real.toNNReal_of_nonpos, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    using matrix_linear_eq_lem_7606 h hG g (Finsupp.single i 1)

theorem convex_measure_ne_zero_lem_34 (g : MatrixLinearNs806 p j) (i : ℕ) : tensorLiouvilleDef_126 (O.G' (matrix_linear_exists_lem g i)) (O.G' (matrix_linear_exists_lem g i)) = j * absDef_16 η := by
  rw [convex_measure_eq_zero_lem_266, O.convex_measure_eq_lem_6682, ← convex_measure_eq_zero_lem_266, convex_measure_eq_of_zmod_lem_604 h hG (matrix_linear_eq_lem_12158 g i)]

private theorem convex_measure_eq_zero_lem_1034 {g : MatrixLinearNs806 p j} {k i : ℕ} (hk : k ≠ i) :
    CoreArithmeticNs3666.ConvexMeasureNs1122 (O.G' (matrix_linear_exists_lem g i)) (O.matrixLinearDef_336 g i) (O.G' (matrix_linear_exists_lem g k)) ∧
      tensorLiouvilleDef_126 (O.G' (matrix_linear_exists_lem g i)) (O.G' (matrix_linear_exists_lem g k)) = 0 := by
  obtain ⟨matrix_linear_eq_lem_3368, off⟩ := O.matrix_linear_eq_zero_lem_436 h hG g i
  obtain ⟨abs_ne_zero_lem_140, e⟩ := off _ ((hG.zmod_lt_lem_36 h j.le_succ).1.eqv.matrix_linear_prop_lem_1586 g hk.symm)
  exact ⟨(matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 abs_ne_zero_lem_140, e⟩

theorem abs_eq_lem_1128 (g : MatrixLinearNs806 p j) {γ} (hγ : ConvexMeasureNs1140 p γ) {d} (hd : d ≠ 0) : O.ConvexMeasureNs724 g (O.Z.F γ d) := by
  intro i
  obtain ⟨matrix_linear_eq_lem_3368, -⟩ := O.matrix_linear_eq_zero_lem_436 h hG g i
  obtain ⟨k, e⟩ := O.matrix_linear_eq_zero_lem_1682 h hG hγ g i hd
  have par : CoreArithmeticNs3666.ConvexMeasureNs1122 _ _ _ := (matrix_linear_eq_lem_3368.polynomial_rings_iff_lem_330 _).1 k
  exact ⟨par, by rw [CoreArithmeticNs3666.ConvexMeasureNs1122, convex_measure_eq_lem_500 _ (O.matrixLinearDef_336 g i), e, add_zero] at par; rwa [convex_measure_eq_lem_500]⟩

theorem abs_prop_lem_60 (g : MatrixLinearNs806 p j) : ConvexMeasureConeNs22 {y | O.ConvexMeasureNs724 g y} := by
  have matrix_linear_eq_lem_3368 := O.matrix_linear_eq_lem_804 h hG g
  exact ⟨fun i => ⟨convex_measure_eq_zero_lem_1000 _ _, convex_measure_eq_zero_lem_128 _⟩,
    fun c y hy i => ⟨(hy i).1.smul c, by rw [convex_measure_eq_lem_5064, (hy i).2, mul_zero]⟩,
    fun y hy y' hy' i => ⟨(hy i).1.box (matrix_linear_eq_lem_3368 i) (hy' i).1, by
      rw [ConvexMeasureNs1122.convex_measure_eq_lem_5946 (matrix_linear_eq_lem_3368 i) (hy i).1 (hy' i).1, (hy i).2, (hy' i).2, add_zero]⟩⟩

theorem convex_measure_prop_lem_998 {y y' : O.T.N.F} (hy : O.ConvexMeasureNs724 g y) (hy' : O.ConvexMeasureNs724 g y') (a b a' b' : ℝ≥0) :
    let x := a • O.G' (matrix_linear_exists_lem g 0) ⊞₂ b • O.G' (matrix_linear_exists_lem g 1)
    let x' := a' • O.G' (matrix_linear_exists_lem g 0) ⊞₂ b' • O.G' (matrix_linear_exists_lem g 1)
    tensorLiouvilleDef_126 (x ⊞₂ y) (x' ⊞₂ y') = tensorLiouvilleDef_126 x x' + tensorLiouvilleDef_126 y y' ∧
      (x ⊞₂ y) ⊞₂ (x' ⊞₂ y') = (x ⊞₂ x') ⊞₂ (y ⊞₂ y') := by
  dsimp only
  have h_eq_hyp_7248 : O.G' (matrix_linear_exists_lem g 0) ⊞₂ O.matrixLinearDef_336 g 0 = 0 := O.matrix_linear_eq_lem_804 h hG g 0
  have q := O.convex_measure_eq_zero_lem_1034 h hG (g := g) one_ne_zero
  have z : ∀ c : ℝ≥0, tensorLiouvilleDef_126 (O.G' (matrix_linear_exists_lem g 0)) (c • O.G' (matrix_linear_exists_lem g 1)) = 0 := fun c => by
    rw [convex_measure_eq_lem_5064, q.2, mul_zero]
  have P : ∀ c {w}, CoreArithmeticNs3666.ConvexMeasureNs1122 (O.G' (matrix_linear_exists_lem g 0)) (O.matrixLinearDef_336 g 0) w → tensorLiouvilleDef_126 (O.G' (matrix_linear_exists_lem g 0)) w = 0 →
      CoreArithmeticNs3666.ConvexMeasureNs1122 (O.G' (matrix_linear_exists_lem g 0)) (O.matrixLinearDef_336 g 0) (c • O.G' (matrix_linear_exists_lem g 1) ⊞₂ w) ∧
        tensorLiouvilleDef_126 (O.G' (matrix_linear_exists_lem g 0)) (c • O.G' (matrix_linear_exists_lem g 1) ⊞₂ w) = 0 := fun c w hw hw0 =>
    ⟨(q.1.smul c).box h_eq_hyp_7248 hw, by rw [ConvexMeasureNs1122.convex_measure_eq_lem_5946 h_eq_hyp_7248 (q.1.smul c) hw, z, hw0, add_zero]⟩
  have Y := P b (hy 0).1 (hy 0).2
  have Y' := P b' (hy' 0).1 (hy' 0).2
  have l₀ := poly_eq_lem_2 h_eq_hyp_7248 Y.1 Y'.1 Y.2 Y'.2 a a'
  have l₁ := poly_eq_lem_2 (O.matrix_linear_eq_lem_804 h hG g 1) (hy 1).1 (hy' 1).1 (hy 1).2 (hy' 1).2 b b'
  have lx := poly_eq_lem_2 h_eq_hyp_7248 (q.1.smul b) (q.1.smul b') (z b) (z b') a a'
  rw [convex_measure_eq_lem_3836 h_eq_hyp_7248 (q.1.smul b) (hy 0).1 (z b) (hy 0).2,
    convex_measure_eq_lem_3836 h_eq_hyp_7248 (q.1.smul b') (hy' 0).1 (z b') (hy' 0).2]
  refine ⟨by rw [l₀.1, l₁.1, lx.1, convex_measure_eq_lem_1146, convex_measure_eq_lem_5064]; ring, ?_⟩
  rw [l₀.2, l₁.2, lx.2, convex_measure_mem_lem_142, convex_measure_eq_lem_3836 h_eq_hyp_7248 (q.1.smul _) ((hy 0).1.box h_eq_hyp_7248 (hy' 0).1) (z _)
    (by rw [ConvexMeasureNs1122.convex_measure_eq_lem_5946 h_eq_hyp_7248 (hy 0).1 (hy' 0).1, (hy 0).2, (hy' 0).2, add_zero])]

theorem convex_measure_eq_lem_7658 {y y' : O.T.N.F} (hy : O.ConvexMeasureNs724 g y) (hy' : O.ConvexMeasureNs724 g y') (a a' : ℝ≥0) :
    tensorLiouvilleDef_126 (a • O.G' (matrix_linear_exists_lem g 0) ⊞₂ y) (a' • O.G' (matrix_linear_exists_lem g 0) ⊞₂ y') = a * a' * (j * absDef_16 η) + tensorLiouvilleDef_126 y y' ∧
    (a • O.G' (matrix_linear_exists_lem g 0) ⊞₂ y) ⊞₂ (a' • O.G' (matrix_linear_exists_lem g 0) ⊞₂ y') =
      (a + a') • O.G' (matrix_linear_exists_lem g 0) ⊞₂ (y ⊞₂ y') := by
  obtain ⟨e₁, e₂⟩ := O.convex_measure_prop_lem_998 h hG hy hy' a 0 a' 0
  simp only [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22, convex_measure_eq_lem_2852, convex_measure_eq_lem_1146, convex_measure_eq_lem_5064, convex_measure_mem_lem_142,
    O.convex_measure_ne_zero_lem_34 h hG] at e₁ e₂
  exact ⟨by rw [e₁]; ring, e₂⟩

theorem convex_measure_eq_lem_3252 {y y' : O.T.N.F} (hy : O.ConvexMeasureNs724 g y) (hy' : O.ConvexMeasureNs724 g y') (a b : ℝ≥0) :
    (a • O.G' (matrix_linear_exists_lem g 0) ⊞₂ y) ⊞₂ (b • O.G' (matrix_linear_exists_lem g 1) ⊞₂ y') =
      (a • O.G' (matrix_linear_exists_lem g 0) ⊞₂ b • O.G' (matrix_linear_exists_lem g 1)) ⊞₂ (y ⊞₂ y') := by
  simpa [CoreArithmeticNs3666.convex_measure_eq_zero_lem_22] using (O.convex_measure_prop_lem_998 h hG hy hy' a 0 0 b).2

end ConvexMeasureNs1798

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
