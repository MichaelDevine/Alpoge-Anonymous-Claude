module

public import Proofs.MatrixLinear.MatrixLinearNs370PrimeZmodLePart3

public import Proofs.CoreArithmetic.MatrixLinearNs370ArtinGaloisEq

namespace PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
export _root_.PlacedTensorLiouville.MatrixLinearNs370 (convex_measure_eq_zero_lem_602)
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

open CoreArithmeticNs3666 CoreArithmeticNs176

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} {j : ℕ}

section MatrixLinearNs1134

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ] {E E₀ : towerBound → Γ} {E' h_step_hyp_24462 : towerBound → Δ}

theorem MatrixLinearNs1134.conj (h₀ : MatrixLinearNs1134 E₀) (h : MatrixLinearNs1134 E) : ∃ g : convexMeasureDef_312, MatrixLinearNs370.convex_measure_eq_lem_1760 g E₀ = E :=
  conj' h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem MatrixLinearNs1134.combinatorics_graph_eq_lem_380 (h₀ : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E₀ h_step_hyp_24462)) (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) :
    ∃ g : convexMeasureDef_312, MatrixLinearNs370.convex_measure_eq_lem_1760 g E₀ = E ∧ MatrixLinearNs370.convex_measure_eq_lem_1760 g h_step_hyp_24462 = E' :=
  CombinatoricsGraphNs104.combinatorics_graph_eq_lem_380 h₀.1 h.1 fun c => (h₀.2 c).trans (h.2 c).symm

theorem MatrixLinearNs1134.computable_eq_lem_10 (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 E := (convex_measure_iff_lem_102.1 h).1

theorem MatrixLinearNs1134.snd (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 E' := (convex_measure_iff_lem_102.1 h).2.1

theorem MatrixLinearNs1134.mvpoly_poly_val_le_lem (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : Indep E E' := (convex_measure_iff_lem_102.1 h).2.2

theorem MatrixLinearNs1134.swap (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E' E) :=
  h.comp (convex_measure_eq_lem_4216 (Equiv.prodComm Γ Δ))

theorem MatrixLinearNs1134.wittSubspaceDef_454 (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) (e : Δ → Γ ≃ Γ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => e (E' ω) (E ω)) E') :=
  let ⟨u, u', i⟩ := convex_measure_iff_lem_102.1 h
  let ⟨v, w⟩ := i.wittSubspaceDef_454 u e
  convex_measure_iff_lem_102.2 ⟨v, u', w⟩

theorem MatrixLinearNs1134.matrix_linear_eq_lem_2346 [AddCommGroup Γ] (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) (κ : Δ → Γ) :
    MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => E ω + κ (E' ω)) E') :=
  h.wittSubspaceDef_454 fun d => Equiv.addRight (κ d)

theorem MatrixLinearNs1134.matrix_linear_exists_lem_356 {E' : towerBound → Γ} (h : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E E')) : MatrixLinearNs1134 fun ω α => ![E, E'] α ω := by
  convert h.comp (convex_measure_eq_lem_4216 (piFinTwoEquiv fun _ => Γ).symm) using 1
  funext ω α
  fin_cases α <;> rfl

theorem MatrixLinearNs1134.matrix_linear_eq_lem_10900 (h : MatrixLinearNs1134 E) : ∃ B : WittSubspaceNs122, B.Is E := by
  obtain ⟨I, hI⟩ := h.1
  exact (h.core_arithmetic_ne_zero_lem_424 (Z := fun _ => ()) (convex_measure_prop_of_disjoint_lem_2 hI (I' := ∅) (fun _ _ _ => rfl)
    (Finset.disjoint_empty_right _))).imp fun _ b => b.1

variable {K : Type} [Field K] {W : ConvexMeasureNs210 K} {x y : (towerBound → Γ) → W.M.F}

theorem Eqv.integral_eq_lem_164 (hx : Eqv x) (hy : Eqv y) (h₀ : MatrixLinearNs1134 E₀) (h : MatrixLinearNs1134 E) :
    tensorLiouvilleDef_126 (x E) (y E) = tensorLiouvilleDef_126 (x E₀) (y E₀) := by
  obtain ⟨g, rfl⟩ := h₀.conj h
  rw [← hx g _ h₀, ← hy g _ h₀, convex_measure_eq_lem_3466]

theorem Eqv.smul (hx : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E := fun g E hE => by
  simp only [← hx g E hE, smul_comm]

theorem Eqv.box (hx : Eqv x) (hy : Eqv y) : Eqv fun E => x E ⊞₂ y E := fun g E hE => by
  rw [convex_measure_eq_lem_3814, hx g E hE, hy g E hE]

theorem Le.matrix_linear_eq_lem_26 [AddCommGroup Γ] (hx : Le x x) {ϱ h_step_hyp_29182 : ℝ≥0} (h_lt_hyp_82 : ϱ ≤ h_step_hyp_29182) :
    Le (fun E => ϱ • x E) fun E => h_step_hyp_29182 • x E := fun E E' hE => by
  obtain ⟨δ, rfl⟩ := exists_add_of_le h_lt_hyp_82
  simp only
  rw [← convex_measure_eq_zero_lem_602, ← convex_measure_eq_zero_lem_602, ← convex_measure_eq_lem_5054, ← convex_measure_eq_lem_5054, hx E E' hE]

end MatrixLinearNs1134

private theorem zmod_eq_lem_658 (g : MatrixLinearNs806 p j) (l : ℕ) : (convexMeasureDef_594 convexMeasureDef_470 g l).top W = IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g l)) := by
  unfold WittSubspaceNs122.top IsMvpolyPolyIdealEqZeroPred12
  rw [matrix_linear_ne_zero_lem_40]

open MatrixLinearNs580

namespace MatrixLinearNs1332

theorem bij_zmod_eq_lem_6 (x : ZMod (p ^ (j + 1))) :
    zmodZmodDef_58 p 0 x = ZMod.castHom (dvd_pow_self p j.succ_ne_zero) (ZMod p) x := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
  simp [zmodZmodDef_58]

theorem matrix_linear_ne_zero_lem_162 (i : ℕ) : zmodZmodDef_66 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p j) ≠ 0 := by simp [zmod_eq_lem_800]

theorem matrix_linear_eq_lem_12158 (g : MatrixLinearNs806 p j) (i : ℕ) : MatrixLinearNs1134 (artinGaloisDef_1418 (matrix_linear_exists_lem g i)) := submodule_zmod_eq_lem_20 (matrix_linear_ne_zero_lem_426 g i)

theorem matrix_linear_eq_lem_8334 (i : ℕ) : MatrixLinearNs1134 (artinGaloisDef_1418 (convexMeasureDef_40 i : IsSubmoduleIffPred42 p j)) := submodule_zmod_eq_lem_20 (matrix_linear_ne_zero_lem_162 i)

theorem lin_indep_zmod_exists_lem (g : MatrixLinearNs806 p j) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) (artinGaloisDef_1418 (matrix_linear_exists_lem g 1))) := by
  obtain ⟨c, hc⟩ := matrix_linear_eq_lem_11928 g
  have li := (lin_indep_zmod_prop_lem_8 (p := p) zero_ne_one).map' c.1.toLinearMap c.1.ker
  have := matrix_linear_eq_of_lin_indep_zmod_lem_12 convexMeasureDef_470 ![matrix_linear_exists_lem g 0, matrix_linear_exists_lem g 1]
    (by convert li using 1; funext i; fin_cases i <;> simp [← hc, zmod_eq_lem_800])
  exact this.comp (convex_measure_eq_lem_4216 (piFinTwoEquiv _))

theorem matrix_linear_eq_of_lin_indep_zmod_lem_16 {a b : IsSubmoduleIffPred42 p j} (h : LinearIndependent (ZMod p) ![zmodZmodDef_66 a, zmodZmodDef_66 b]) :
    ∃ g : MatrixLinearNs806 p j, matrix_linear_exists_lem g 0 = a ∧ matrix_linear_exists_lem g 1 = b := by
  obtain ⟨g, hg⟩ := zmod_eq_of_lin_indep_lem_2 ![a, b] (by convert h using 1; funext i; fin_cases i <;> rfl)
    Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩

end MatrixLinearNs1332

open MatrixLinearNs1332

theorem Eqv.matrix_linear_eq_lem_5400 {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) (g : MatrixLinearNs806 p j) {a : IsSubmoduleIffPred42 p j} (ha : zmodZmodDef_66 a ≠ 0) :
    rho _ convexMeasureDef_470 g • x (artinGaloisDef_1418 a) = x (artinGaloisDef_1418 (g.1 a)) := by
  rw [hx _ _ (submodule_zmod_eq_lem_20 ha), zmod_le_lem_22 convexMeasureDef_470 (prime_zmod_le_lem_6 (p := p) (j := j))]

theorem Eqv.matrix_linear_prop_lem_1586 [W.IsDense] {x : ConvexMeasureNs1340 W (j + 1)} (hx : Eqv x) (g : MatrixLinearNs806 p j) {i i' : ℕ}
    (h : i ≠ i') : (convexMeasureDef_594 convexMeasureDef_470 g i).MatrixLinearNs2764 W (x (artinGaloisDef_1418 (matrix_linear_exists_lem g i'))) := by
  have u := matrix_linear_eq_lem_12158 (1 : MatrixLinearNs806 p j) i'
  have e : x (artinGaloisDef_1418 (matrix_linear_exists_lem g i')) = rho _ convexMeasureDef_470 g • x (artinGaloisDef_1418 (matrix_linear_exists_lem 1 i')) :=
    (hx.matrix_linear_eq_lem_5400 g (matrix_linear_ne_zero_lem_426 1 i')).symm
  rw [e, WittSubspaceNs122.MatrixLinearNs2764, convexMeasureDef_594, inv_smul_smul]
  refine ((hx.polynomial_rings_exists_lem u).convex_measure_prop_lem_1182 (I := {val_iff_lem_8 (p ^ (j + 1)) (convexMeasureDef_470 i')}) fun ω ω' hω => ?_).IsTensorLiouvilleLtPred
    (Finset.disjoint_singleton.2 fun e => h (convexMeasureDef_470.injective (congrArg Prod.snd e)))
  rw [matrix_linear_ne_zero_lem_858, artinGaloisDef_1418, convexMeasureDef_40, matrix_linear_eq_lem_716]
  unfold artinGaloisDef_50
  rw [hω _ (by simp)]

namespace MatrixLinearNs1332

private theorem convex_measure_eq_lem_6586 {X σ : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) (u : σ → X) : core_arithmetic_prop_lem_1546 {a, b} u = u a ⊞₂ u b := by
  have hp : ({a, b} : Finset σ).toList.Perm [a, b] :=
    (Finset.toList_insert (by simpa using hab)).trans (by rw [Finset.toList_singleton])
  rcases List.pair_perm.mp hp.symm with h | h <;> simp [core_arithmetic_prop_lem_1546, h, CoreArithmeticNs3666.convex_measure_eq_lem_2852]
  exact CoreArithmeticNs3666.convex_measure_eq_lem_5090 _ _

theorem matrix_linear_eq_lem_3992 {X σ : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] [DecidableEq σ]
    {a b : σ} (hab : a ≠ b) {s : Finset σ} (hs : s ⊆ {a, b}) {u : σ → X}
    (hu : ∀ i ∉ s, u i = 0) : core_arithmetic_prop_lem_1546 s u = u a ⊞₂ u b := by
  have hs' := Finset.subset_singleton_iff.1 (Finset.subset_insert_iff.1 hs)
  by_cases ha : a ∈ s
  · rcases hs' with h | h <;> rw [← Finset.insert_erase ha, h]
    · rw [hu b fun hb => by simpa [h] using Finset.mem_erase.2 ⟨hab.symm, hb⟩]
      simp [core_arithmetic_prop_lem_1546, CoreArithmeticNs3666.convex_measure_eq_lem_2852]
    · exact convex_measure_eq_lem_6586 hab u
  · rw [Finset.erase_eq_of_notMem ha] at hs'
    rcases hs' with rfl | rfl <;> simp [core_arithmetic_prop_lem_1546, hu, hab, CoreArithmeticNs3666.convex_measure_eq_lem_2852, CoreArithmeticNs3666.convex_measure_eq_lem_2438]

theorem matrix_linear_eq_lem_2684 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] (n n' : X) (c : ℝ≥0) :
    core_arithmetic_eq_of_matrix_lem_476 n n' c = c • n := by
  simp [core_arithmetic_eq_of_matrix_lem_476, Real.toNNReal_eq_zero.2 (by simp : -(c : ℝ) ≤ 0), CoreArithmeticNs3666.convex_measure_eq_lem_2852]

theorem matrix_linear_eq_lem_6540 (g : MatrixLinearNs806 p j) (a b : ℝ≥0) :
    ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single 0 (a : ℝ) + Finsupp.single 1 (b : ℝ)) =
      a • IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) ⊞₂ b • IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g 1)) := by
  unfold ConvexMeasureNs86
  rw [matrix_linear_eq_lem_3992 zero_ne_one (fun i hi => ?_)
    (fun i hi => by rw [Finsupp.notMem_support_iff.1 hi]; simp [core_arithmetic_eq_of_matrix_lem_476])]
  · simp [matrix_linear_eq_lem_2684, zmod_eq_lem_658]
  · contrapose! hi
    simp_all

theorem matrix_linear_eq_lem_3306 (g : MatrixLinearNs806 p j) (a : ℝ≥0) :
    ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single 0 (a : ℝ)) = a • IsMvpolyPolyIdealEqZeroPred12 W (artinGaloisDef_1418 (matrix_linear_exists_lem g 0)) := by
  simpa using matrix_linear_eq_lem_6540 (W := W) g a 0

theorem supp_mem_lem_8 (g : MatrixLinearNs806 p j) (i : ℕ) :
    ConvexMeasureNs86 W convexMeasureDef_470 g (Finsupp.single i (-1)) = (convexMeasureDef_594 convexMeasureDef_470 g i).mvpoly_poly_eq_lem_14 W := by
  simp [ConvexMeasureNs86, core_arithmetic_prop_lem_1546, core_arithmetic_eq_of_matrix_lem_476, Real.toNNReal_eq_zero.2 (by norm_num : (-1 : ℝ) ≤ 0)]

end MatrixLinearNs1332

theorem MatrixLinearNs606.convex_measure_mem_lem_12 {G : ConvexMeasureNs1340 W j} {g : MatrixLinearNs806 p j} {β} {u : W.M.F} (hu : MatrixLinearNs606 G g β u) : u ∈ IsAbsExistsPred384 G g :=
  subset_closure ⟨β, hu⟩

end PlacedTensorLiouville.CombinatoricsGraphNs618.PlacedTensorLiouville.MatrixLinearNs370
