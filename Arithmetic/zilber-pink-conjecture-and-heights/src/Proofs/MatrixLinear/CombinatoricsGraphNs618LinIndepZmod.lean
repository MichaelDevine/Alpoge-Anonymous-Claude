module

public import Proofs.MatrixLinear.MatrixLinearNs370SeqConvexMeasureSeq
public import Proofs.ConvexMeasure.ConvexMeasureConeNs2ConvexMeasureEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
open _root_.PlacedTensorLiouville _root_.PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime]

section ConvexMeasureNs198
theorem lin_indep_zmod_prop_lem_6 {d d' : ArtinGaloisStruct14 p} {φ : PolynomialRingsNs232 p} (hd : d ≠ 0) (h : φ d = 0) (h' : φ d' ≠ 0) :
    LinearIndependent (ZMod p) ![d, d'] := by
  refine LinearIndependent.pair_iff.2 fun s t e => ?_
  have e' := congrArg φ e
  simp [h, h'] at e'
  subst e'
  simp_all
theorem matrix_linear_eventually_lem_150 (a : ℕ) : MatrixLinearNs2146 p (Finsupp.lapply a) := MatrixLinearNs580.matrix_linear_eventually_lem_150 a
variable {M : ConvexMeasureNs826.{0} (AlgClosureLoc6 p)} (B : ConvexMeasureNs198 p M) {γ γ' δ : ℝ → ℝ≥0} (hγ : ConvexMeasureNs1140 p γ)
  (hγ' : ConvexMeasureNs1140 p γ') {d d' : ArtinGaloisStruct14 p} {φ φ' : PolynomialRingsNs232 p} (hφ : MatrixLinearNs2146 p φ) (hφ' : MatrixLinearNs2146 p φ')
include hγ hγ' hφ hφ'
theorem IsMvpolyPolyEqPred34 (h₁ : φ d ≠ 0) (h₂ : φ' d' ≠ 0) (h₃ : φ' d = 0) {k k' : M.F} (hk : B.ConvexMeasureNs1268 k)
    (hk' : B.ConvexMeasureNs1268 k') :
    (k ⊞₂ B.F γ d) ⊞₂ (k' ⊞₂ B.F γ' d') = (k ⊞₂ k') ⊞₂ (B.F γ d ⊞₂ B.F γ' d') := by
  have hd : d ≠ 0 := fun e => h₁ (by rw [e, map_zero])
  have o := B.matrix_linear_eq_lem_3368 hγ' hφ' h₂
  have K := (abs_prop_lem B.sum_mem_lem_2074 o).cone
  have h_lt_hyp_1158 : FilteredRingGrading.WittSubspacePointsNs4 (B.F γ' d') (B.H γ' φ') (B.F γ d) := (o.polynomial_rings_iff_lem_330 _).2 (by
    rw [B.integral_ne_zero_of_lin_indep_zmod_lem hγ hγ' (lin_indep_zmod_prop_lem_6 hd h₃ h₂), B.integral_eq_zero_lem_22 hγ hγ' hφ' hd h₃, add_zero])
  have IsCoreArithmeticLePred110 := (hk.convex_measure_ne_zero_lem_166 hγ').2.2 d' φ' hφ' h₂
  have h_le_hyp_7074 := (hk'.convex_measure_ne_zero_lem_166 hγ').2.2 d' φ' hφ' h₂
  rw [← o.convex_measure_eq_lem_1594 (K.box _ IsCoreArithmeticLePred110 _ h_lt_hyp_1158) h_le_hyp_7074, convex_measure_eq_lem_5090 (k ⊞₂ _) k', ← (B.matrix_linear_eq_lem_3368 hγ hφ h₁).convex_measure_eq_lem_1594
    ((hk'.convex_measure_ne_zero_lem_166 hγ).2.2 d φ hφ h₁) ((hk.convex_measure_ne_zero_lem_166 hγ).2.2 d φ hφ h₁), convex_measure_eq_lem_5090 k' k,
    o.convex_measure_eq_lem_1594 (K.box _ IsCoreArithmeticLePred110 _ h_le_hyp_7074) h_lt_hyp_1158]
theorem integral_le_lem_2 (hδ : ConvexMeasureNs1140 p δ) (le : δ ≤ γ) (le' : δ ≤ γ') (h₁ : φ d = 1) (h₂ : φ d' = 0)
    (h₃ : φ' d = 0) (h₄ : φ' d' = 1) :
    ∫ μ, (δ μ * δ μ : ℝ) ∂B.m ≤ tensorLiouvilleDef_126 (B.F δ d) (B.F γ d' ⊞₂ B.F γ' (d + d')) := by
  have ha := hγ.core_arithmetic_prop_lem_12 hδ.1
  have hb := hγ'.core_arithmetic_prop_lem_12 hδ.1
  have hd : d ≠ 0 := fun e => by simp [e] at h₁
  have li := lin_indep_zmod_prop_lem_6 hd h₃ (show φ' d' ≠ 0 by simp [h₄])
  have h_eq_hyp_3382 := lin_indep_zmod_prop_lem_6 (d' := d + d') hd h₃ (by simp [h₃, h₄])
  have hψ : ∀ α, MatrixLinearNs2146 p (![φ, φ' - φ] α) := fun α => by
    fin_cases α
    · exact hφ
    · refine ⟨fun e => by simpa [h₂, h₄] using LinearMap.congr_fun e d', ?_⟩
      filter_upwards [hφ.2, hφ'.2] with n e e'
      simp [e, e']
  obtain ⟨𝒦, flat, mem, -⟩ := B.convex_measure_mem_lem_68 ![d + d', d'] ![φ, φ' - φ] hψ fun α β => by
    fin_cases α <;> fin_cases β <;> simp [h₁, h₂, h₃, h₄]
  have m₀ : ∀ ε, ConvexMeasureNs1140 p ε → B.F ε (d + d') ∈ 𝒦 := fun ε hε => (mem ε 0 hε).1
  have m₁ : ∀ ε, ConvexMeasureNs1140 p ε → B.F ε d' ∈ 𝒦 := fun ε hε => (mem ε 1 hε).1
  have s : ∀ ε, δ ≤ ε → ε = δ + (ε - δ) := fun ε le => (add_tsub_cancel_of_le le).symm
  rw [s γ le, s γ' le']
  rw [B.convex_measure_eq_lem_6122 hδ ha (show d' ≠ 0 from li.ne_zero 1),
    B.convex_measure_eq_lem_6122 hδ hb (show d + d' ≠ 0 from h_eq_hyp_3382.ne_zero 1),
    ConvexMeasureNs344.convex_measure_eq_lem_4540 flat (m₁ δ hδ) (m₁ _ ha) (m₀ δ hδ) (m₀ _ hb), convex_measure_eq_lem_5090 (B.F δ d'),
    B.convex_measure_eq_of_lin_indep_zmod_lem_2 hδ li]
  refine le_trans ?_ ((add_le_add (convex_measure_le_lem_3684 _ _ _) (convex_measure_le_lem_3684 _ _ _)).trans (convex_measure_le_lem_3684 _ _ _))
  rw [B.lin_indep_integral_zmod_eq_zero_lem_2 hδ hδ hd, B.integral_ne_zero_of_lin_indep_zmod_lem hδ hδ li, B.integral_ne_zero_of_lin_indep_zmod_lem hδ ha li, B.integral_ne_zero_of_lin_indep_zmod_lem hδ hb h_eq_hyp_3382]
  simp
end ConvexMeasureNs198

variable {W : primeZmodDef_40 p} {j : ℕ}
theorem zmod_eq_lem_800 (m : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 m : IsSubmoduleIffPred42 p j) = Finsupp.single m 1 := MatrixLinearNs580.zmod_eq_lem_800 m
theorem zmod_eq_lem_568 (a b : IsSubmoduleIffPred42 p j) : zmodZmodDef_66 (a + b) = zmodZmodDef_66 a + zmodZmodDef_66 b := MatrixLinearNs580.zmod_eq_lem_568 a b
theorem matrix_linear_ne_zero_lem_162 (m : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 m : IsSubmoduleIffPred42 p j) ≠ 0 := MatrixLinearNs1332.matrix_linear_ne_zero_lem_162 m
theorem matrix_linear_exists_lem_640 : ConvexMeasureSeqNs fun m => artinGaloisDef_1418 (convexMeasureDef_40 m : IsSubmoduleIffPred42 p j) := fun _ _ _ i => matrix_linear_eq_lem_5946 1 i
theorem matrix_linear_eq_lem_9650 {m : ℕ} (hm : m ≠ 0) :
    ∃ g : MatrixLinearNs806 p j, matrix_linear_exists_lem g 0 = convexMeasureDef_40 0 + convexMeasureDef_40 m ∧ matrix_linear_exists_lem g m = convexMeasureDef_40 m := by
  have e : (fun i => zmodZmodDef_66 (![convexMeasureDef_40 0 + convexMeasureDef_40 m, convexMeasureDef_40 m] i : IsSubmoduleIffPred42 p j)) =
      ![Finsupp.single 0 1 + Finsupp.single m 1, Finsupp.single m 1] := by
    funext i
    fin_cases i <;> simp [zmod_eq_lem_568, zmod_eq_lem_800]
  obtain ⟨g, hg⟩ := zmod_eq_of_lin_indep_lem_2 ![convexMeasureDef_40 0 + convexMeasureDef_40 m, convexMeasureDef_40 m]
    (e ▸ lin_indep_zmod_prop_lem_6 (φ := Finsupp.lapply m - Finsupp.lapply 0)
      (fun h => by simpa [hm, hm.symm] using DFunLike.congr_fun h 0) (by simp [hm, hm.symm])
      (by simp [hm, hm.symm]))
    ⟨![0, m], fun a b e => by fin_cases a <;> fin_cases b <;> simp_all [eq_comm]⟩
  exact ⟨g, hg 0, hg 1⟩
private theorem submodule_zmod_eq_lem_12 (g : MatrixLinearNs806 p j) {m : ℕ} (g₀ : matrix_linear_exists_lem g 0 = convexMeasureDef_40 0 + convexMeasureDef_40 m) (artinGaloisDef_1108 : matrix_linear_exists_lem g m = convexMeasureDef_40 m) :
    Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem g '' ({0, m} : Finset ℕ)) =
      Submodule.span (ZMod (p ^ (j + 1))) (matrix_linear_exists_lem 1 '' ({0, m} : Finset ℕ)) := by
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.image_insert_eq, Set.image_singleton, g₀,
    artinGaloisDef_1108, MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
  refine Submodule.span_eq_span ?_ ?_ <;> rintro v (rfl | rfl) <;>
    rw [SetLike.mem_coe, Submodule.mem_span_pair]
  exacts [⟨1, 1, by simp⟩, ⟨0, 1, by simp⟩, ⟨1, -1, by simp⟩, ⟨0, 1, by simp⟩]
theorem matrix_linear_eq_lem_6540 (g : MatrixLinearNs806 p j) {a b : ℕ} (hab : a ≠ b) {s t : ℝ≥0} (hs : s ≠ 0) (ht : t ≠ 0) :
    ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single a (s : ℝ) + Finsupp.single b (t : ℝ)) =
      s • IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g a)) ⊞₂ t • IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g b)) := by
  rw [ConvexMeasureNs86, MatrixLinearNs1332.matrix_linear_eq_lem_3992 hab, (matrix_linear_ne_zero_lem_40 g a).top, (matrix_linear_ne_zero_lem_40 g b).top]
  · simp [MatrixLinearNs1332.matrix_linear_eq_lem_2684, Finsupp.single_apply, hab, hab.symm]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (MatrixLinearNs1332.matrix_linear_eq_lem_2684 _ _ 0).trans (CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 _)
private theorem matrix_linear_eq_lem_2136 {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {w a b : M.F} {c ϱ : ℝ≥0}
    (le : c ≤ ϱ) (e : c • w ⊞₂ c • a = c • w ⊞₂ c • b) : ϱ • w ⊞₂ c • a = ϱ • w ⊞₂ c • b := by
  obtain ⟨δ, rfl⟩ := exists_add_of_le le
  have k : ∀ v, (c + δ) • w ⊞₂ c • v = (c • w ⊞₂ c • v) ⊞₂ δ • w := fun v => by
    rw [convex_measure_eq_lem_5090 ((c + δ) • w), ← MatrixLinearNs370.convex_measure_eq_zero_lem_602, convex_measure_eq_lem_5090 (c • v)]
  rw [k, k, e]
variable [W.IsDense] {D : ConvexMeasureNs90 W} {η l : ℝ} {G : ConvexMeasureNs1340 W j} {O : ConvexMeasureNs1798 D η l G} (h : ConvexMeasureNs1122 p η l)
  (hG : CoreArithmeticNs3170 D η l j G) {c ϱ : ℝ≥0} {β : ℝ → ℝ≥0} {x : ConvexMeasureNs1340 W (j + 1)} (hx : O.Lift ϱ β x)
  {m : ℕ} (hm : m ≠ 0)
omit [W.IsDense] in
theorem zmod_eq_lem_58 (c : ℝ≥0) : Eqv fun E : towerBound → ZMod (p ^ (j + 1)) => c • IsMvpolyPolyIdealEqZeroPred12 W E :=
  convex_measure_eq_zero_lem_496.smul c
include h hG
theorem convex_measure_eq_lem_5828 (g : MatrixLinearNs806 p j) (i : ℕ) (c : ℝ≥0) :
    MatrixLinearNs606 G g (Finsupp.single i c) (c • IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g i))) :=
  ((ConvexMeasureNs1798.convex_measure_eq_lem_5828 h hG g i).smul h hG c).congr h hG (congrArg _ (by simp))
include hx hm
theorem matrix_linear_prop_lem_2122 (hc : c ≠ 0) (le : c ≤ ϱ) :
    MatrixLinearNs606 G 1 (Finsupp.single m (ϱ : ℝ) + Finsupp.single 0 (c : ℝ))
      (convexMeasureDef_140 c x (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 m))) := by
  obtain ⟨g, g₀, artinGaloisDef_1108⟩ := matrix_linear_eq_lem_9650 (p := p) (j := j) hm
  have hu := (hx.integral_eq_lem_192 h hG g m).box h hG (convex_measure_eq_lem_5828 h hG g 0 c)
  rw [artinGaloisDef_1108, g₀, show artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m : IsSubmoduleIffPred42 p j) = _ from zmod_eq_lem_1160 convexMeasureDef_470 _ _] at hu
  refine hu.congr h hG ?_
  have hb : ∀ i, (Finsupp.single 0 (c : ℝ) + Finsupp.single m (c : ℝ) : ℕ →₀ ℝ) i =
      if i ∈ ({0, m} : Finset ℕ) then (c : ℝ) else 0 := fun i => by
    by_cases h₀ : i = 0 <;> by_cases h₁ : i = m <;> simp_all [Finsupp.single_apply, eq_comm]
  have h_lt_hyp_82 : ϱ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.2 hc) le).ne'
  have key := matrix_linear_eq_of_submodule_zmod_lem_4 h hG g 1 _ _ (submodule_zmod_eq_lem_12 g g₀ artinGaloisDef_1108) c _ _ hb hb
  rw [matrix_linear_eq_lem_6540 g (Ne.symm hm) hc hc, matrix_linear_eq_lem_6540 1 (Ne.symm hm) hc hc, g₀, artinGaloisDef_1108, MatrixLinearNs580.matrix_linear_ne_zero_lem_858,
    MatrixLinearNs580.matrix_linear_ne_zero_lem_858] at key
  rw [matrix_linear_eq_lem_6540 g hm h_lt_hyp_82 hc, matrix_linear_eq_lem_6540 1 hm h_lt_hyp_82 hc, g₀, artinGaloisDef_1108, MatrixLinearNs580.matrix_linear_ne_zero_lem_858, MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
  exact matrix_linear_eq_lem_2136 le ((convex_measure_eq_lem_5090 _ _).trans (key.trans (convex_measure_eq_lem_5090 _ _)))
theorem matrix_linear_eq_lem_3678 (le : c ≤ ϱ) : O.matrixLinearDef_1292 (convexMeasureDef_140 c x (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 m))) =
    ((ϱ • O.G' (convexMeasureDef_40 m) ⊞₂ c • O.G' (convexMeasureDef_40 0)) ⊞₂ (O.Z.F β (Finsupp.single m 1) ⊞₂
      O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))) ⊞₂
        O.matrixLinearDef_1292 (c • LinearRecurrenceNatNs8 D η l j (artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m))) := by
  obtain ⟨g, g₀, artinGaloisDef_1108⟩ := matrix_linear_eq_lem_9650 (p := p) (j := j) hm
  have b₀ : zmodZmodDef_66 (matrix_linear_exists_lem g 0) = Finsupp.single 0 1 + Finsupp.single m 1 := by
    rw [g₀, zmod_eq_lem_568, zmod_eq_lem_800, zmod_eq_lem_800]
  rw [← g₀, show convexMeasureDef_140 c x (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 m)) = x (artinGaloisDef_1418 (convexMeasureDef_40 m)) ⊞₂ c • IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) by
    rw [convexMeasureDef_140, g₀, show artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m : IsSubmoduleIffPred42 p j) = _ from zmod_eq_lem_1160 convexMeasureDef_470 _ _]]
  have hp := (show ConvexMeasureSeqNs fun l => artinGaloisDef_1418 (matrix_linear_exists_lem g l) from fun _ _ _ i => matrix_linear_eq_lem_5946 g i).mvpoly_poly_eq_lem_28
    (a := 0) (b := m) hm.symm
  simp only [artinGaloisDef_1108] at hp
  have h_step_hyp_19230 : MatrixLinearNs1134 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) := convex_measure_eq_lem_6298 hp
  have n₀ := MatrixLinearNs580.matrix_linear_ne_zero_lem_426 g 0
  have fix := (closed_abs_eq_lem_2 (X := W.M.F) (artinGaloisDef_1418 (matrix_linear_exists_lem g 0))).1
  have IsPolynomialRingsLtPred158 := hx.integral_eq_lem_192 h hG g m
  have i₁ := ConvexMeasureNs1798.convex_measure_eq_lem_5916 h hG g m
  rw [artinGaloisDef_1108] at IsPolynomialRingsLtPred158 i₁
  have h_step_hyp_48996 : MatrixLinearNs606 G g (Finsupp.single 0 (c : ℝ)) (c • convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g 0))) :=
    (((O.convex_measure_prop_lem_18 h hG).integral_eq_lem_192 h hG g 0).smul h hG c).congr h hG (congrArg _ (by simp))
  have A := (convex_measure_eq_lem_7626 (convex_measure_eq_lem_6820 hp) (((hG.convex_measure_eq_lem_4822 h).coreArithmeticDef_824 _ h_step_hyp_19230).smul c)
    (((hG.convex_measure_eq_lem_7404 h).coreArithmeticDef_824 _ h_step_hyp_19230).smul c)
    (by rw [← convex_measure_eq_lem_5054, hG.convex_measure_eq_lem_3322 h h_step_hyp_19230]; exact (convex_measure_eq_lem_3042 h_step_hyp_19230.1).smul c)
    (fix.smul c _ ((hG.convex_measure_eq_lem_4822 h).eqv.polynomial_rings_exists_lem h_step_hyp_19230)) (fix.smul c _ ((hG.convex_measure_eq_lem_7404 h).eqv.polynomial_rings_exists_lem h_step_hyp_19230))
    (hx.convex_measure_eq_lem_1910.eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_7358 hp)) (closed_abs_eq_lem_2 (X := W.M.F) _).1.zero).2.2
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2852, ← convex_measure_eq_lem_5054, hG.convex_measure_eq_lem_3322 h h_step_hyp_19230, convex_measure_eq_lem_5090 (c • convexMeasureDef_394 G (artinGaloisDef_1418 (matrix_linear_exists_lem g 0))),
    convex_measure_eq_lem_5090 (c • IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)))] at A
  have hV := matrix_linear_eq_of_submodule_zmod_lem h hG g 1 {0, m} {0, m} (submodule_zmod_eq_lem_12 g g₀ artinGaloisDef_1108)
  simp only [convexMeasureDef_164, ConvexMeasureNs344.convex_measure_eq_lem_6586 (Ne.symm hm), artinGaloisDef_1108, MatrixLinearNs580.matrix_linear_ne_zero_lem_858] at hV
  have h_eq_hyp_8176 := (O.convex_measure_eq_lem_3826 h hG IsPolynomialRingsLtPred158.convex_measure_mem_lem_12 h_step_hyp_48996.convex_measure_mem_lem_12).trans (by
    rw [hx.convex_measure_eq_lem_4662 h hG (matrix_linear_ne_zero_lem_162 m), zmod_eq_lem_800,
      ((O.convex_measure_prop_lem_18 h hG).smul h hG c).convex_measure_eq_lem_4662 h hG n₀, mul_one,
      show c • (1 : ℝ → ℝ≥0) = fun _ => c from funext fun _ => by simp, b₀])
  have cone := O.Z.abs_ne_zero_lem_122.cone
  refine (congrArg O.matrixLinearDef_1292 A.symm).trans ((O.T.tensor_liouville_eq_lem_688 ?_).2.trans ?_)
  · filter_upwards [IsPolynomialRingsLtPred158.box h hG (convex_measure_eq_lem_5828 h hG g 0 c), IsPolynomialRingsLtPred158.box h hG h_step_hyp_48996, MatrixLinearNs580.convex_measure_eventually_lem_74 h hG g 0]
      with n e₁ e₂ e₃
    rw [A, e₁.2, ← e₂.2, convex_measure_eq_lem_5064, e₃, mul_zero, add_zero]
  show O.matrixLinearDef_1292 _ ⊞₂ O.matrixLinearDef_1292 _ = _
  exact congrArg (· ⊞₂ _) (h_eq_hyp_8176.trans ((IsMvpolyPolyEqPred34 O.Z hx.convex_measure_ne_zero_lem_166 (ConvexMeasureNs1140.const c) (matrix_linear_eventually_lem_150 m)
    (matrix_linear_eventually_lem_150 0) (d := Finsupp.single m 1) (d' := Finsupp.single 0 1 + Finsupp.single m 1)
    (by simp) (by simp [hm]) (by simp [hm]) (cone.smul ϱ _ (O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_162 m)))
    (cone.smul c _ (O.matrix_linear_eq_lem_3346 h hG n₀))).trans (congrArg (· ⊞₂ _)
    (matrix_linear_eq_lem_2136 (w := O.G' (convexMeasureDef_40 m)) (a := O.G' (matrix_linear_exists_lem g 0)) (b := O.G' (convexMeasureDef_40 0))
      le ((convex_measure_eq_lem_5054 c _ _).symm.trans ((congrArg (c • ·)
      ((O.convex_measure_eq_lem_3826 h hG i₁.convex_measure_mem_lem_12 (ConvexMeasureNs1798.convex_measure_eq_lem_5916 h hG g 0).convex_measure_mem_lem_12).symm.trans ((congrArg O.matrixLinearDef_1292
        ((convex_measure_eq_lem_5090 _ _).trans (hV.trans (convex_measure_eq_lem_5090 _ _)))).trans
        (O.convex_measure_eq_lem_3826 h hG (ConvexMeasureNs1798.convex_measure_eq_lem_5916 h hG 1 m).convex_measure_mem_lem_12 (ConvexMeasureNs1798.convex_measure_eq_lem_5916 h hG 1 0).convex_measure_mem_lem_12)))).trans
      (convex_measure_eq_lem_5054 c _ _)))))))
omit hx hm in
theorem integral_le_lem_94 (m : ℕ) : norm_integral_eq_of_measurable_lem (O.G' (convexMeasureDef_40 m)) ^ 2 = j * absDef_16 η := by
  rw [← convex_measure_eq_zero_lem_266]
  exact O.convex_measure_ne_zero_lem_34 h hG 1 m
theorem sum_le_lem_4 (le : c ≤ ϱ) :
    c * c * (j * absDef_16 η) + ∫ μ, (((fun _ => c) ⊓ β) μ * ((fun _ => c) ⊓ β) μ : ℝ) ∂O.Z.m ≤
      tensorLiouvilleDef_126 (O.matrixLinearDef_1292 (convexMeasureDef_140 c x (artinGaloisDef_1418 (convexMeasureDef_40 0)) (artinGaloisDef_1418 (convexMeasureDef_40 m))))
        (c • O.G' (convexMeasureDef_40 0) ⊞₂ O.Z.F ((fun _ => c) ⊓ β) (Finsupp.single 0 1)) := by
  have hδ := (ConvexMeasureNs1140.const (p := p) c).min hx.convex_measure_ne_zero_lem_166.1
  have coreArithmeticDef_2040 := (matrix_linear_exists_lem_640 (p := p) (j := j)).mvpoly_poly_eq_lem_28 hm.symm
  have h_finrank_le_hyp_28 : MatrixLinearNs1134 (MatrixLinearNs370.mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (convexMeasureDef_40 0 : IsSubmoduleIffPred42 p j)) (artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m : IsSubmoduleIffPred42 p j))) := by
    rw [show artinGaloisDef_1418 (convexMeasureDef_40 0 + convexMeasureDef_40 m : IsSubmoduleIffPred42 p j) = _ from zmod_eq_lem_1160 convexMeasureDef_470 _ _]
    exact convex_measure_eq_lem_792 coreArithmeticDef_2040
  have h_le_hyp_672 := (O.convex_measure_prop_lem_1486 h hG).convex_measure_eq_lem_1910
  have polynomial_rings_eq_lem_3538 := (closed_abs_eq_lem_2 (X := W.M.F) _).1.smul c _ ((hG.convex_measure_eq_lem_7404 h).eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_7358 h_finrank_le_hyp_28))
  have k₀ := O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_162 0)
  have cone := O.Z.abs_ne_zero_lem_122.cone
  have h_step_hyp_49058 := convex_measure_le_lem_3684 (O.G' (convexMeasureDef_40 0)) (ϱ • O.G' (convexMeasureDef_40 m)) (c • O.G' (convexMeasureDef_40 0))
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_5064, convex_measure_eq_zero_lem_266, integral_le_lem_94 h hG] at h_step_hyp_49058
  have artinGaloisDef_372 := convex_measure_le_lem_3684 (O.G' (convexMeasureDef_40 0)) (O.Z.F β (Finsupp.single m 1))
    (O.Z.F (fun _ => c) (Finsupp.single 0 1 + Finsupp.single m 1))
  rw [(k₀.convex_measure_ne_zero_lem_166 hx.convex_measure_ne_zero_lem_166).1 _ (by simp), (k₀.convex_measure_ne_zero_lem_166 (ConvexMeasureNs1140.const c)).1 _ fun e => by
    simpa [hm.symm] using DFunLike.congr_fun e 0] at artinGaloisDef_372
  have IsConvexMeasureExistsPred54 := mul_nonneg ϱ.coe_nonneg ((convex_measure_eq_zero_lem_192 (convex_measure_eq_lem_6820 coreArithmeticDef_2040) (h_le_hyp_672.coreArithmeticDef_824 _ (convex_measure_eq_lem_6298 coreArithmeticDef_2040))
    (h_le_hyp_672.eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_6298 coreArithmeticDef_2040)) (h_le_hyp_672.eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_7358 coreArithmeticDef_2040))).ge.trans (O.convex_measure_le_lem_2178 _ _))
  have polynomialRingsDef_228 := (convex_measure_eq_zero_lem_192 (convex_measure_eq_lem_6820 h_finrank_le_hyp_28) (h_le_hyp_672.coreArithmeticDef_824 _ (convex_measure_eq_lem_6298 h_finrank_le_hyp_28)) (h_le_hyp_672.eqv.polynomial_rings_exists_lem (convex_measure_eq_lem_6298 h_finrank_le_hyp_28))
    polynomial_rings_eq_lem_3538).ge.trans (O.convex_measure_le_lem_2178 _ _)
  have h_step_hyp_10892 := ((cone.box _ (cone.smul ϱ _ (O.matrix_linear_eq_lem_3346 h hG (matrix_linear_ne_zero_lem_162 m))) _
    (cone.smul c _ k₀)).convex_measure_ne_zero_lem_166 hδ).1 (Finsupp.single 0 1) (by simp)
  rw [convex_measure_eq_lem_500] at h_step_hyp_10892
  have abelianHeightsDef_106 := integral_le_lem_2 O.Z hx.convex_measure_ne_zero_lem_166 (ConvexMeasureNs1140.const c) (matrix_linear_eventually_lem_150 0) (matrix_linear_eventually_lem_150 m) hδ
    inf_le_right inf_le_left (d := Finsupp.single 0 1) (d' := Finsupp.single m 1) (by simp)
    (by simp [hm.symm]) (by simp [hm]) (by simp)
  have coreArithmeticDef_2886 := O.nat_deg_exists_lem_2 h hG hδ (polynomial_rings_eq_lem_3538.mono (Z' := IsPrimeLePred116 (IsZmodLePred12 _ convexMeasureDef_470 _)) fun _ _ e =>
    matrix_linear_prop_of_supp_zmod_lem_2 convexMeasureDef_470 (Finset.subset_range_sup_succ _) fun n hn => congrFun e ⟨n, hn⟩)
    (by simp : (Finsupp.single 0 1 : ArtinGaloisStruct14 p) ≠ 0)
  rw [matrix_linear_eq_lem_3678 h hG hx hm le]
  refine le_trans ?_ (convex_measure_le_lem_3684 _ _ _)
  rw [convex_measure_eq_lem_5064, convex_measure_eq_lem_500 _ (O.G' _), convex_measure_eq_lem_500 _ (O.Z.F _ _), mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ c.2) ?_ <;>
    refine le_trans ?_ ((add_le_add (convex_measure_le_lem_3684 _ _ _) le_rfl).trans (convex_measure_le_lem_3684 _ _ _)) <;> linarith
end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370.ConvexMeasureNs344
