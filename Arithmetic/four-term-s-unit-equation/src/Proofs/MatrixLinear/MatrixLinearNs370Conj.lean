module

public import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLe
public import Proofs.CoreArithmetic.MatrixLinearNs370ConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs3666 CoreArithmeticNs176
variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ} 

section MatrixLinearNs1134
variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : towerBound → Γ} {E' h_step_hyp_24462 : towerBound → Δ}
theorem MatrixLinearNs1134.conj (h₀ : MatrixLinearNs1134 E₀) (h : MatrixLinearNs1134 E) : ∃ g : convexMeasureDef_312, MatrixLinearNs370.convex_measure_eq_lem_1760 g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm
theorem MatrixLinearNs1134.combinatorics_graph_eq_lem_380 (h₀ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₀ h_step_hyp_24462)) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    ∃ g : convexMeasureDef_312, MatrixLinearNs370.convex_measure_eq_lem_1760 g E₀ = E ∧ MatrixLinearNs370.convex_measure_eq_lem_1760 g h_step_hyp_24462 = E' :=
  let ⟨g, hg⟩ := h₀.conj h
  ⟨g, funext fun ω => congrArg Prod.fst (congrFun hg ω), funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩
theorem MatrixLinearNs1134.computable_eq_lem_10 (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 E := (convex_measure_iff_lem_102.1 h).1
theorem MatrixLinearNs1134.snd (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 E' := (convex_measure_iff_lem_102.1 h).2.1
theorem MatrixLinearNs1134.mvpoly_poly_val_le_lem (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : Indep E E' := (convex_measure_iff_lem_102.1 h).2.2
theorem MatrixLinearNs1134.swap (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E' E) := h.comp (convex_measure_eq_lem_4216 (Equiv.prodComm Γ Δ))
theorem MatrixLinearNs1134.wittSubspaceDef_454 (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) (e : Δ → Γ ≃ Γ) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => e (E' ω) (E ω)) E') :=
  h.comp (convex_measure_eq_lem_4216 (Equiv.prodCongrLeft e))
theorem MatrixLinearNs1134.matrix_linear_eq_lem_2346 [AddCommGroup Γ] (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) (κ : Δ → Γ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + κ (E' ω)) E') := h.wittSubspaceDef_454 fun c => Equiv.addRight (κ c)
theorem MatrixLinearNs1134.matrix_linear_exists_lem_356 {E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 fun ω α => ![E, E'] α ω := by
  convert h.comp (convex_measure_eq_lem_4216 (finTwoArrowEquiv Γ).symm) using 1
  ext ω α
  fin_cases α <;> rfl
theorem MatrixLinearNs1134.matrix_linear_eq_lem_10900 (h : MatrixLinearNs1134 E) : ∃ B : WittSubspaceNs122, B.Is E := by
  obtain ⟨Z, -, ind⟩ := sum_eq_zero_of_submodule_card_lem Unit h.1
  exact (h.core_arithmetic_ne_zero_lem_424 ind.symm).imp fun _ hB => hB.1

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {x y : (towerBound → Γ) → W.M.F}
theorem Eqv.integral_eq_lem_164 (hx : Eqv x) (hy : Eqv y) (h₀ : MatrixLinearNs1134 E₀) (h : MatrixLinearNs1134 E) : tensorLiouvilleDef_126 (x E) (y E) = tensorLiouvilleDef_126 (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, convex_measure_eq_lem_3466]
theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  rw [smul_comm, hx g E hE]
theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [convex_measure_eq_lem_3814, hx g E hE, hy g E hE]
theorem Le.matrix_linear_eq_lem_26 [AddCommGroup Γ] (hx : Le x x) {ϱ h_step_hyp_29182 : ℝ≥0} (h_lt_hyp_82 : ϱ ≤ h_step_hyp_29182) :
    Le (fun E => ϱ • x E) fun E => h_step_hyp_29182 • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le h_lt_hyp_82
  rw [← convex_measure_eq_zero_lem_602, ← convex_measure_eq_zero_lem_602, hx.smul ϱ E E' hE]
end MatrixLinearNs1134

open MatrixLinearNs580
namespace MatrixLinearNs1332
theorem bij_zmod_eq_lem_6 (x : ZMod (p ^ (j + 1))) :
    zmodZmodDef_58 p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  simp [zmodZmodDef_58, ZMod.natCast_val]
theorem matrix_linear_ne_zero_lem_162 (i : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p j) ≠ 0 := by simp [zmod_eq_lem_800]
theorem matrix_linear_eq_lem_12158 (g : MatrixLinearNs806 p j) (i : ℕ) : MatrixLinearNs1134 (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) := submodule_zmod_eq_lem_20 (matrix_linear_ne_zero_lem_426 g i)
theorem matrix_linear_eq_lem_8334 (i : ℕ) : MatrixLinearNs1134 (artinGaloisDef_1418 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p j)) := submodule_zmod_eq_lem_20 (matrix_linear_ne_zero_lem_162 i)
theorem lin_indep_zmod_exists_lem (g : MatrixLinearNs806 p j) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) :=
  (matrix_linear_eq_lem_5946 g Fin.valEmbedding).comp (convex_measure_eq_lem_4216 (finTwoArrowEquiv _))
theorem matrix_linear_eq_of_lin_indep_zmod_lem_16 {a b : IsSubmoduleIffPred42 p j} (h : LinearIndependent (ZMod p) ![zmodZmodDef_66 a, zmodZmodDef_66 b]) :
    ∃ g : MatrixLinearNs806 p j, matrix_linear_exists_lem g 0 = a ∧ matrix_linear_exists_lem g 1 = b := by
  have e : (fun i => zmodZmodDef_66 (![a, b] i)) = ![zmodZmodDef_66 a, zmodZmodDef_66 b] := by
    funext i
    fin_cases i <;> rfl
  exact (zmod_eq_of_lin_indep_lem_2 ![a, b] (e ▸ h) Fin.valEmbedding).imp fun _ hg => ⟨hg 0, hg 1⟩
end MatrixLinearNs1332
open MatrixLinearNs1332
theorem Eqv.matrix_linear_eq_lem_5400 {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) (g : MatrixLinearNs806 p j) {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) :
    rho _ convexMeasureDef_470 g • x (artinGaloisDef_1418 a) = x (artinGaloisDef_1418 (g.1 a)) := by
  rw [hx _ _ (submodule_zmod_eq_lem_20 ha), zmod_le_lem_22 _ prime_zmod_le_lem_6]
theorem Eqv.matrix_linear_prop_lem_1586 [W.IsDense] {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) (g : MatrixLinearNs806 p j) {i i' : ℕ} (h : i ≠ i') :
    (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W (x (artinGaloisDef_1418 (matrix_linear_exists_lem g i'))) := by
  rw [WittSubspaceNs122.MatrixLinearNs2764, ← hx.matrix_linear_eq_lem_5400 g (matrix_linear_ne_zero_lem_162 i'), convexMeasureDef_594, inv_smul_smul]
  refine ((hx.polynomial_rings_exists_lem (matrix_linear_eq_lem_8334 i')).convex_measure_prop_lem_1182 (I := {val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 i')}) ?_).IsTensorLiouvilleLtPred ?_
  · rw [artinGaloisDef_1418, matrix_linear_eq_lem_716]
    intro ω ω' e
    rw [artinGaloisDef_50, artinGaloisDef_50, e _ (by simp)]
  · rw [Finset.disjoint_singleton]
    exact fun e => h (convexMeasureDef_470.injective (congrArg Prod.snd e))

namespace MatrixLinearNs1332
theorem matrix_linear_eq_lem_3992 {X σ : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [DecidableEq σ] {a b : σ}
    (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X} (hu : ∀ i ∉ s, u i = 0) :
    core_arithmetic_prop_lem_1546 s u = u a ⊞₂ u b := by
  by_cases ha : a ∈ s <;> by_cases hb : b ∈ s
  · have perm := Finset.toList_insert (s := {b}) (Finset.notMem_singleton.2 hab)
    rw [Finset.toList_singleton, List.perm_pair] at perm
    rw [show s = {a, b} by grind, core_arithmetic_prop_lem_1546]
    rcases perm with e | e <;> simp [e, convex_measure_eq_lem_5090 (u a)]
  · rw [show s = {a} by grind, convex_measure_mem_lem_64, hu b hb, convex_measure_eq_lem_2852]
  · rw [show s = {b} by grind, convex_measure_mem_lem_64, hu a ha, convex_measure_eq_lem_2438]
  · rw [show s = ∅ by grind, convex_measure_eq_zero_lem_830, hu a ha, hu b hb, convex_measure_eq_lem_2852]
theorem matrix_linear_eq_lem_2684 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (n n' : X) (c : ℝ≥0) : core_arithmetic_eq_of_matrix_lem_476 n n' c = c • n := by
  simp [core_arithmetic_eq_of_matrix_lem_476, Real.toNNReal_of_nonpos]
theorem matrix_linear_eq_lem_6540 (g : MatrixLinearNs806 p j) (a b : ℝ≥0) : ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
    a • IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) ⊞₂ b • IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) := by
  rw [ConvexMeasureNs86, matrix_linear_eq_lem_3992 zero_ne_one, (matrix_linear_ne_zero_lem_40 g 0).top, (matrix_linear_ne_zero_lem_40 g 1).top]
  · simp [matrix_linear_eq_lem_2684]
  · exact Finsupp.support_add.trans
      (Finset.union_subset_union Finsupp.support_single_subset Finsupp.support_single_subset)
  · intro i hi
    rw [Finsupp.notMem_support_iff.1 hi]
    exact (matrix_linear_eq_lem_2684 _ _ 0).trans (CoreArithmeticNs3666.convex_measure_eq_zero_lem_22 _)
theorem matrix_linear_eq_lem_3306 (g : MatrixLinearNs806 p j) (a : ℝ≥0) : ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single 0 (a : ℝ)) = a • IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) := by
  simpa using matrix_linear_eq_lem_6540 (W := W) g a 0
theorem supp_mem_lem_8 (g : MatrixLinearNs806 p j) (i : ℕ) : ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single i (-1)) = (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W := by
  rw [ConvexMeasureNs86, Finsupp.support_single _ (by norm_num), convex_measure_mem_lem_64]
  simp [core_arithmetic_eq_of_matrix_lem_476, Real.toNNReal_of_nonpos]
end MatrixLinearNs1332
theorem MatrixLinearNs606.convex_measure_mem_lem_12 {G : ConvexMeasureNs1340 W j} {g : MatrixLinearNs806 p j} {β} {u : W.M.F} (hu : MatrixLinearNs606 G g β u) : u ∈ IsAbsExistsPred384 G g :=
  subset_closure ⟨β, hu⟩

end PlacedTensorLiouville.MatrixLinearNs370
