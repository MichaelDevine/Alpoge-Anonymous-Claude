import Proofs.MatrixLinear.GEuclideanPlaneR2
import Proofs.MatrixLinear.MatrixLinearNs1840SumMem1990
import Proofs.ComplexAnalytic.ComplexAnalyticNs108ComplexAnalyticEq
set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1842.G
open Matrix Complex MatrixLinearNs2372 Filter Topology
open MatrixLinearNs2372.MatrixLinearNs1428 (complexAnalyticDef_30 complexAnalyticDef_136)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746 ConvexMeasureNs1988 complexAnalyticDef_70 complexAnalyticDef_68 submoduleDef_244 submoduleDef_294 complexAnalyticDef_62 complexAnalyticDef_72 matrix_linear_eq_lem_120 ArtinGaloisClosureNs ConvexMeasureNs104)
open MatrixLinearNs2372.ComplexAnalyticNs108.G hiding subsetEqualIndicator matrix_linear_prop_of_matrix_lem
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}

theorem matrix_linear_eq_lem_2898 (F : MatrixLinearNs718) : MatrixLinearNs1840.IsMatrixLinearMemPred68 := fun _ _ _ h =>
  have u : PolynomialRingsNs2078 (⊥ : Sub _) := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
  ⟨F.matrix_linear_mem_lem_1506 h u, F.finrank_submodule_subset_lem h u, fun _ => F.matrix_linear_mem_lem_2378 h u, fun _ => F.matrix_linear_eq_lem_13846 h⟩
theorem submodule_mem_lem_300 : PolynomialRingsNs2078 (⊥ : Sub r) := fun S hS => by rw [(Submodule.mem_bot ℚ).1 hS]; exact isSymm_zero
theorem submodule_le_lem_46 (𝔩 : Lie (g + r)) : subsetEqualIndicator g ⊥ ≤ 𝔩 := LieSubalgebra.lieSpan_le.2 (by
  rintro _ ⟨S, hS, rfl⟩
  rw [(Submodule.mem_bot ℚ).1 hS]; simp)
theorem matrix_eq_lem_942 {G : ℕ} {α β : IsMultiplicativeSpectrumPoint G} {a b c : Lie G} (h : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 α.1) b c) (k : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 β.1) a b) :
    MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 (α * β).1) a c := matrix_linear_exists_lem_382 fun A => by rw [core_arithmetic_eq_lem_6512, matrix_linear_iff_lem_1280 k, matrix_linear_iff_lem_1280 h]
theorem matrix_eq_lem_866 {G : ℕ} {α : IsMultiplicativeSpectrumPoint G} {a b : Lie G} (h : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 α.1) a b) : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 (α⁻¹).1) b a :=
  matrix_linear_exists_lem_382 fun A => by rw [matrix_linear_iff_lem_1280 h, core_arithmetic_eq_lem_15126]
theorem matrix_linear_eq_zero_lem_722 {R : Type} [CommRing R] (A B : Bool → AbelianHeightsNs14 (g + r) R) : mvpoly_poly_eq_lem_12 A * mvpoly_poly_eq_lem_12 B = mvpoly_poly_eq_lem_12 fun j => A j * B j :=
  matrix_linear_eq_lem_8482 fun s t => by rw [matrix_linear_lt_lem_386, matrix_linear_eq_lem_1220, matrix_linear_eq_lem_1220]; split_ifs <;> simp
theorem matrix_linear_eq_lem_7226 {R : Type} [CommRing R] : mvpoly_poly_eq_lem_12 (fun _ => (1 : AbelianHeightsNs14 (g + r) R)) = 1 := matrix_linear_eq_lem_8482 fun s t => by
  have := matrix_linear_lt_lem_386 (R := R) (g := g) (r := r) s t (fun _ => 1) 1
  rwa [mul_one, one_mul] at this
abbrev IsIdealAbsExistsPred (T : Bool → ArtinGaloisNs1088 (g + r)) : ArtinGaloisNs1088 ((g + g) + (r + r)) := zmodDef_96 (T false) (T true)
theorem submodule_abs_le_lem_42 (G Y : ℕ) : {B : AbelianHeightsNs14 G ℤ | ∀ i j, |B i j| ≤ Y}.Finite :=
  (Set.Finite.pi' fun _ => Set.Finite.pi' fun _ => Set.finite_Icc (-(Y : ℤ)) Y).subset fun _ h i j => abs_le.1 (h i j)
theorem submodule_abs_le_lem_56 (G Y : ℕ) : {𝔮 : Lie G | MatrixLinearNs1724 𝔮.toSubmodule Y}.Finite := by
  have le : ∀ a b : Lie G, MatrixLinearNs1724 a.toSubmodule Y → {B : AbelianHeightsNs14 G ℤ | (∀ i j, |B i j| ≤ Y) ∧ combinatoricsGraphDef_32 B ∈ a} =
      {B : AbelianHeightsNs14 G ℤ | (∀ i j, |B i j| ≤ Y) ∧ combinatoricsGraphDef_32 B ∈ b} → a ≤ b := fun a b h e x hx =>
    (Submodule.span_le (p := b.toSubmodule)).2 (by rintro _ ⟨h1, B, h2, rfl⟩; exact (e.subset ⟨h2, h1⟩).2) (h hx)
  exact Set.Finite.of_injOn (f := fun 𝔮 : Lie G => {B : AbelianHeightsNs14 G ℤ | (∀ i j, |B i j| ≤ Y) ∧ combinatoricsGraphDef_32 B ∈ 𝔮})
    (t := {s | s ⊆ {B : AbelianHeightsNs14 G ℤ | ∀ i j, |B i j| ≤ Y}}) (fun _ _ _ h => h.1) (fun a ha b hb e => le_antisymm (le a b ha e) (le b a hb e.symm)) (submodule_abs_le_lem_42 G Y).finite_subsets
theorem abs_eq_lem_208 (G Y : ℕ) : {κ : IsMultiplicativeSpectrumPoint G | AbelianHeightsNs314 Y κ.1}.Finite :=
  ((submodule_abs_le_lem_42 G Y).preimage Subtype.val_injective.injOn).subset fun κ h i j => by
    have := h i j
    rw [Int.norm_eq_abs] at this
    exact_mod_cast this
theorem combinatorics_graph_le_lem_2542 {𝔩 : Lie (g + r)} {N N' : ℕ} (h : MatrixLinearNs466 𝔩 N) (hN : N ≤ N') : MatrixLinearNs466 𝔩 N' :=
  let ⟨γ, a, b⟩ := h
  ⟨γ, a, b.trans (Submodule.span_mono fun _ ⟨x, B, y, z⟩ => ⟨x, B, fun i j => (y i j).trans (by exact_mod_cast hN), z⟩)⟩

namespace MatrixLinearNs718
variable (F : MatrixLinearNs718)
include F
theorem matrix_linear_eq_lem_8954 {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) : ∃ γ₀ : IsMultiplicativeSpectrumPoint g, γ₀.1 = artin_galois_mem_lem_1100 γ.1 :=
  let ⟨a, _, _, h, _⟩ := ((F.log_sum_prod_exists_lem g r).2.2.1 γ k).2
  ⟨a, h⟩
theorem matrix_linear_eq_lem_9008 {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) {γ₀ : IsMultiplicativeSpectrumPoint g} (e : γ₀.1 = artin_galois_mem_lem_1100 γ.1) : (γ₀⁻¹).1 = artin_galois_mem_lem_1100 (γ⁻¹).1 := by
  obtain ⟨δ, h⟩ := F.matrix_linear_eq_lem_8954 (matrix_linear_eq_lem_3084 k)
  have := matrix_linear_eq_lem_10482 k (matrix_linear_eq_lem_3084 k) e h
  rw [mul_inv_cancel] at this
  rw [← h, ← eq_inv_of_mul_eq_one_right (Subtype.ext (this.trans inj_eq_lem_324) : γ₀ * δ = 1)]
theorem cont_compact_closed_exists_lem {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) : ContinuousOn (arithmeticAction γ.1) (absDef_574 g r) := fun T h => by
  obtain ⟨γ₀, e⟩ := F.matrix_linear_eq_lem_8954 k
  have d : (den γ.1 T).det ≠ 0 := by
    rw [(F.abelian_heights_eq_lem_2914 g r).2.2.1 γ k, ← e]; exact (((F.sqrtNormIntegralDef g).2.1 γ₀).2 _ h.2).1
  have c2 : Continuous (den γ.1) := (continuous_const.mul continuous_id).add continuous_const
  have e : (fun T : ArtinGaloisNs1088 (g + r) => (den γ.1 T)⁻¹) = fun T => ((den γ.1 T).det)⁻¹ • (den γ.1 T).adjugate := by
    funext σ; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  have matrix_linear_eq_lem_12938 : ContinuousAt (fun T : ArtinGaloisNs1088 (g + r) => (den γ.1 T)⁻¹) T :=
    e ▸ ((c2.matrix_det.continuousAt).inv₀ d).smul c2.matrix_adjugate.continuousAt
  exact ((((continuous_const.mul continuous_id).add continuous_const).continuousAt).mul matrix_linear_eq_lem_12938).continuousWithinAt
theorem matrix_linear_mem_lem_76 {α : Bool → IsMultiplicativeSpectrumPoint (g + r)} (k : ∀ j, MatrixLinearNs1276 (α j)) {𝒯 : Set (Bool → ArtinGaloisNs1088 (g + r))}
    (h : ∀ T ∈ 𝒯, ∀ j, T j ∈ absDef_574 g r) {b} (hb : ∀ j, b j ∈ absDef_574 g r) (cl : b ∈ closure 𝒯) :
    matrix_linear_eq_lem_120 α b ∈ closure (matrix_linear_eq_lem_120 α '' 𝒯) :=
  have co : ContinuousOn (matrix_linear_eq_lem_120 α) {τ | ∀ j, τ j ∈ absDef_574 g r} := continuousOn_pi.2 fun j =>
    (F.cont_compact_closed_exists_lem (k j)).comp (continuous_apply j).continuousOn fun _ h => h j
  ((co b hb).mono h).mem_closure_image cl
theorem matrixDef_316 {α : Bool → IsMultiplicativeSpectrumPoint (g + r)} (k : ∀ j, MatrixLinearNs1276 (α j)) : ∃ δ : IsMultiplicativeSpectrumPoint ((g + g) + (r + r)), MatrixLinearNs1276 δ ∧
    δ.1 = mvpoly_poly_eq_lem_12 (fun j => (α j).1) ∧ (δ⁻¹).1 = mvpoly_poly_eq_lem_12 (fun j => ((α j)⁻¹).1) ∧
      ∀ T : Bool → ArtinGaloisNs1088 (g + r), (∀ j, T j ∈ absDef_574 g r) → arithmeticAction δ.1 (IsIdealAbsExistsPred T) = IsIdealAbsExistsPred (matrix_linear_eq_lem_120 α T) := by
  obtain ⟨δ, a, b, c⟩ := (F.val_fld_146 g r g r).2.1 _ _ (k false) (k true)
  change δ.1 = mvpoly_poly_eq_lem_12 (fun j => (α j).1) at b
  refine ⟨δ, a, b, ?_, fun T h => c _ (h _) _ (h _)⟩
  have : δ.1 * mvpoly_poly_eq_lem_12 (fun j => ((α j)⁻¹).1) = 1 := by simp only [b, matrix_linear_eq_zero_lem_722, core_arithmetic_eq_lem_19022, matrix_linear_eq_lem_7226]
  rw [← mul_one (δ⁻¹).1, ← this, ← mul_assoc, core_arithmetic_eq_lem_15762, one_mul]
theorem ideal_exists_lem_30 {G : Type} [Group G] {ρ : Bool → G →* IsMultiplicativeSpectrumPoint (g + r)} {π 𝒯} (M : AbelianHeightsStruct12 ρ π 𝒯) {α : Bool → IsMultiplicativeSpectrumPoint (g + r)}
    (k : ∀ j, MatrixLinearNs1276 (α j)) : ∃ π', AbelianHeightsStruct12 (fun j => complexAnalyticDef_72 (α j) (ρ j)) π' (matrix_linear_eq_lem_120 α '' 𝒯) := by
  choose α₀ e using fun j => F.matrix_linear_eq_lem_8954 (k j)
  have hP := fun j γ => (M.prop_fld_1120 j γ).1
  refine ⟨fun j => complexAnalyticDef_72 (α₀ j) (π j), ?_, fun j γ => ⟨matrix_linear_eq_lem_10010 (matrix_linear_eq_lem_10010 (k j) (hP j γ)) (matrix_linear_eq_lem_3084 (k j)),
    matrix_linear_eq_lem_10482 (matrix_linear_eq_lem_10010 (k j) (hP j γ)) (matrix_linear_eq_lem_3084 (k j)) (matrix_linear_eq_lem_10482 (k j) (hP j γ) (e j) (M.prop_fld_1120 j γ).2) (F.matrix_linear_eq_lem_9008 (k j) (e j))⟩,
    ?_, ?_, ?_⟩
  · rintro _ ⟨T, h, rfl⟩ j; exact (F.matrix_linear_mem_lem_830 (M.mem T h j) (k j)).1
  · rintro γ _ ⟨T, h, rfl⟩
    refine ⟨_, M.artin_galois_exists_of_submodule_lem γ T h, funext fun j => ?_⟩
    change arithmeticAction _ (arithmeticAction _ _) = arithmeticAction (α j * ρ j γ * (α j)⁻¹).1 (arithmeticAction _ _)
    rw [← F.matrix_linear_eq_lem_5850 (M.mem T h j) (k j) (hP j γ),
      ← F.matrix_linear_eq_lem_5850 (M.mem T h j) (matrix_linear_eq_lem_10010 (matrix_linear_eq_lem_10010 (k j) (hP j γ)) (matrix_linear_eq_lem_3084 (k j))) (k j), inv_mul_cancel_right]
  · convert ComplexAnalyticNs108.complex_analytic_eq_lem_234 F.sqrtNormIntegralDef M.pure α₀ using 1
    rw [Set.image_image, Set.image_image]
    exact Set.image_congr fun T h => funext fun j => F.matrix_eq_lem_1976 (M.mem T h j) (k j) (e j)
  · rintro _ ⟨T, h, rfl⟩ _ ⟨T', h', rfl⟩
    obtain ⟨n, c, γ, m⟩ := M.mon T h T' h'
    obtain ⟨δ, d1, d2, d3, core_arithmetic_le_lem_3474⟩ := F.matrixDef_316 k
    refine ⟨n, c, γ, fun Y hY => ?_⟩
    have := congrArg (complexAnalyticDef_136 ℂ δ) (m _ (matrix_eq_lem_1514 hY (matrix_linear_eq_lem_3084 d1)))
    change complexAnalyticDef_136 ℂ δ (_ * coreArithmeticDef_926 ℂ _ - coreArithmeticDef_926 ℂ _ * _) = _ at this
    rw [matrix_linear_eq_lem_964, submodule_matrix_iff_lem_24, core_arithmetic_eq_lem_15126, core_arithmetic_eq_lem_14810, ← (F.matrix_linear_mem_lem_830 (F.core_arithmetic_eq_lem_19562 (M.mem T h)).1 d1).2,
      ← (F.matrix_linear_mem_lem_830 (F.core_arithmetic_eq_lem_19562 (M.mem T' h')).1 d1).2, core_arithmetic_le_lem_3474 T (M.mem T h), core_arithmetic_le_lem_3474 T' (M.mem T' h')] at this
    refine this.trans ?_
    rw [complexAnalyticDef_136, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => (matrix_linear_eq_zero_lem_116 _ _ _).trans (congrArg _ ((submodule_matrix_iff_lem_24 _ _).symm.trans (congrArg _ ?_)))
    have e1 : ∀ x : Bool → IsMultiplicativeSpectrumPoint (g + r), combinatoricsGraphDef_32 (matrixLinearDef_806 (α false * x false * (α false)⁻¹).1 (α true * x true * (α true)⁻¹).1) =
        complexAnalyticDef_136 ℚ δ (combinatoricsGraphDef_32 (matrixLinearDef_806 (x false).1 (x true).1)) := fun x => by
      change combinatoricsGraphDef_32 (mvpoly_poly_eq_lem_12 fun j => (α j).1 * (x j).1 * ((α j)⁻¹).1) = combinatoricsGraphDef_32 δ.1 * combinatoricsGraphDef_32 (mvpoly_poly_eq_lem_12 fun j => (x j).1) * combinatoricsGraphDef_32 (δ⁻¹).1
      rw [← ComplexAnalyticNs108.G.matrix_eq_lem_772, ← ComplexAnalyticNs108.G.matrix_eq_lem_772, d2, d3, matrix_linear_eq_zero_lem_722, matrix_linear_eq_zero_lem_722]
    rw [core_arithmetic_eq_lem_14810, core_arithmetic_eq_lem_13320, core_arithmetic_eq_lem_13320, core_arithmetic_eq_lem_15126, ← e1 fun j => ρ j (γ i), ← e1 fun j => (ρ j (γ i))⁻¹]
    simp only [core_arithmetic_le_lem_3408, _root_.conj_inv]
theorem complex_analytic_eq_lem_108 {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) {𝔩 h_step_hyp_27536 : Lie (g + r)} (c : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536) {T T' : ArtinGaloisNs1088 (g + r)}
    (h : T ∈ absDef_574 g r) (h' : T' ∈ absDef_574 g r) : T' ∈ OptimalSubvarieties.submoduleAbsDef 𝔩 T ↔ arithmeticAction γ.1 T' ∈ OptimalSubvarieties.submoduleAbsDef h_step_hyp_27536 (arithmeticAction γ.1 T) := by
  simp only [OptimalSubvarieties.submoduleAbsDef, Set.mem_setOf_eq, h', (F.matrix_linear_mem_lem_830 h' k).1, true_and, (F.matrix_linear_mem_lem_830 h' k).2, (F.matrix_linear_mem_lem_830 h k).2, ← core_arithmetic_eq_lem_14810]
  exact matrix_linear_iff_lem_180 c _
theorem surj_eq_lem {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) {T : ArtinGaloisNs1088 (g + r)} (h : T ∈ absDef_574 g r) : ∃ T' ∈ absDef_574 g r, T = arithmeticAction γ.1 T' :=
  ⟨_, (F.matrix_linear_mem_lem_830 h (matrix_linear_eq_lem_3084 k)).1, by simpa only [inv_inv] using (F.matrix_linear_eq_lem_3418 h (matrix_linear_eq_lem_3084 k)).symm⟩
theorem mvpoly_poly_eq_lem_4 {γ : IsMultiplicativeSpectrumPoint (g + r)} (k : MatrixLinearNs1276 γ) {𝔩 h_step_hyp_27536 : Lie (g + r)} (c : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 γ.1) 𝔩 h_step_hyp_27536) : (∀ N, MatrixLinearNs466 𝔩 N → MatrixLinearNs466 h_step_hyp_27536 N) ∧
    ∀ T, (OptimalSubvarieties.ArtinGaloisNs1668 𝔩 T → OptimalSubvarieties.ArtinGaloisNs1668 h_step_hyp_27536 (arithmeticAction γ.1 T)) ∧ (OptimalSubvarieties.ConvexMeasureNs1540 𝔩 T → OptimalSubvarieties.ConvexMeasureNs1540 h_step_hyp_27536 (arithmeticAction γ.1 T)) := by
  obtain ⟨a, -, b⟩ := (F.val_fld_2816 g r _ (F.polynomialRingsDef_1072 k)).2.2.2 _ _ c
  simp only [F.matrix_linear_eq_lem_6006]
  exact ⟨a γ rfl, fun T => ⟨fun h => (b T h.1).1 h, fun h => (b T h.1).2.1 h⟩⟩
theorem matrix_linear_prop_lem_1604 {α : Bool → IsMultiplicativeSpectrumPoint (g + r)} (k : ∀ j, MatrixLinearNs1276 (α j)) {𝔲 : Sub r} {X : ℝ} {T : Bool → ArtinGaloisNs1088 (g + r)}
    (h : ∀ j, T j ∈ absDef_574 g r) : IsCoreArithmeticExistsPred424 𝔲 X (T false) (T true) → IsCoreArithmeticExistsPred424 𝔲 X (matrix_linear_eq_lem_120 α T false) (matrix_linear_eq_lem_120 α T true) := by
  rintro ⟨𝔮, N, a, b, c, d⟩
  obtain ⟨δ, d1, -, -, core_arithmetic_le_lem_3474⟩ := F.matrixDef_316 k
  obtain ⟨val_fld_1926, q⟩ := matrix_linear_exists_lem_996 δ 𝔮
  refine ⟨val_fld_1926, N, a, (congrArg (OptimalSubvarieties.ConvexMeasureNs1540 val_fld_1926) (core_arithmetic_le_lem_3474 T h)).mp (((F.mvpoly_poly_eq_lem_4 d1 q).2 _).2 b), (F.mvpoly_poly_eq_lem_4 d1 q).1 N c, fun T₀ h₀ T₂ h₂ ad => ?_⟩
  obtain ⟨T₀, k₀, rfl⟩ := F.surj_eq_lem (k false) h₀.1
  obtain ⟨T₂, k₂, rfl⟩ := F.surj_eq_lem (k true) h₂
  have m : ∀ j, cond j T₂ T₀ ∈ absDef_574 g r := by rintro (_ | _); exacts [k₀, k₂]
  refine (F.complex_analytic_eq_lem_108 (k true) (F.tensor_liouville_prop_lem_220 (h true) (k true)) (h true) k₂).1 (d T₀
    ((F.complex_analytic_eq_lem_108 (k false) ((F.val_fld_2816 g r _ (F.polynomialRingsDef_1072 (k false))).2.1 𝔲) (h false) k₀).2 h₀) T₂ k₂ ?_)
  have := ((F.mvpoly_poly_eq_lem_4 (matrix_linear_eq_lem_3084 d1) (matrix_eq_lem_866 q)).2 _).2 ad
  rw [show zmodDef_96 (arithmeticAction (α false).1 T₀) (arithmeticAction (α true).1 T₂) = _ from (core_arithmetic_le_lem_3474 _ m).symm, F.matrix_linear_eq_lem_3418 (F.core_arithmetic_eq_lem_19562 m).1 d1] at this
  exact this
theorem matrix_linear_prop_of_mvpoly_poly_lem_2 {a X : ArtinGaloisNs1088 (g + r)} (h : a ∈ absDef_574 g r) (k : OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ a) X) {𝔣 : Lie (g + r)} (f : matrixLinearDef_1292 a ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔣) :
    matrixLinearDef_1292 X ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔣 := by
  have := add_mem (submodule_le_lem_38 (sup_le (F.matrix_linear_le_lem_1848 h f) (submodule_le_lem_46 𝔣))
    (F.finrank_submodule_subset_lem h submodule_mem_lem_300 ⟨k.1, sub_mem k.2.2 (F.matrix_linear_mem_lem_1506 h submodule_mem_lem_300).2.2⟩).2) f
  rwa [sub_add_cancel] at this
end MatrixLinearNs718

def convex_measure_eq_lem_120 (κ : IsMultiplicativeSpectrumPoint (g + r)) (𝔞 : Lie (g + r)) : Lie ((g + g) + (r + r)) := matrixLinearDef_438 (fun Y => artin_galois_le_lem_2234 false true Y = 0 ∧
    artin_galois_le_lem_2234 true false Y = 0 ∧ artin_galois_le_lem_2234 true true Y ∈ 𝔞.normalizer ∧ artin_galois_le_lem_2234 true true Y - complexAnalyticDef_136 ℚ κ (artin_galois_le_lem_2234 false false Y) ∈ 𝔞)
  ⟨rfl, rfl, zero_mem _, by change 0 - complexAnalyticDef_136 ℚ κ 0 ∈ _; simp [matrix_linear_eq_zero_lem_1720]⟩
  (fun a b h k => by
    simp only [matrix_linear_eq_lem_12376, matrix_linear_eq_lem_14118, h.1, h.2.1, k.1, k.2.1, add_zero, true_and, add_sub_add_comm]
    exact ⟨add_mem h.2.2.1 k.2.2.1, add_mem h.2.2.2 k.2.2.2⟩)
  (fun c a h => by
    simp only [matrix_linear_eq_zero_lem_876, matrix_linear_eq_zero_lem_116, h.1, h.2.1, smul_zero, true_and, ← smul_sub]
    exact ⟨LieSubalgebra.smul_mem _ c h.2.2.1, 𝔞.smul_mem c h.2.2.2⟩)
  fun a b h k => by
    simp only [matrix_linear_eq_lem_5876, matrix_linear_eq_lem_10842, h.1, h.2.1, k.1, k.2.1, mul_zero, zero_mul, add_zero, zero_add, sub_self, true_and, matrix_linear_eq_lem_964]
    refine ⟨matrix_linear_mem_of_submodule_lem_232 h.2.2.1 k.2.2.1, ?_⟩
    convert sub_mem (sub_mem (matrix_linear_iff_lem_1230.1 h.2.2.1 _ k.2.2.2) (matrix_linear_iff_lem_1230.1 k.2.2.1 _ h.2.2.2)) (matrix_linear_mem_of_submodule_lem_232 h.2.2.2 k.2.2.2) using 1
    noncomm_ring
theorem matrix_linear_iff_lem_32 {κ : IsMultiplicativeSpectrumPoint (g + r)} {𝔞 : Lie (g + r)} {x : Bool → AbelianHeightsNs14 (g + r) ℂ} : mvpoly_poly_eq_lem_12 x ∈ OptimalSubvarieties.core_arithmetic_le_lem (convex_measure_eq_lem_120 κ 𝔞) ↔
    x true ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔞.normalizer ∧ x true - complexAnalyticDef_136 ℂ κ (x false) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔞 := by
  simp only [mvpoly_poly_iff_lem_178, ← forall_and, matrix_eq_lem_2644, matrix_linear_eq_lem_7408]
  refine forall_congr' fun l => ?_
  rw [matrix_linear_eq_lem_3138 _ (map_zero l)]
  change _ ∧ _ ∧ _ ∧ _ ↔ _
  simp [matrix_linear_eq_lem_1220]
def IsSubmoduleCardProdLePred (𝔮 : Lie ((g + g) + (r + r))) (κ : IsMultiplicativeSpectrumPoint (g + r)) (𝔩 : Lie (g + r)) : Prop := (∀ A ∈ 𝔩, MatrixLinearSpanNs2 0 A) ∧
  ∀ T : Bool → ArtinGaloisNs1088 (g + r), (∀ j, T j ∈ absDef_574 g r) → OptimalSubvarieties.ConvexMeasureNs1540 𝔮 (IsIdealAbsExistsPred T) →
    matrixLinearDef_1292 (T true) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩.normalizer ∧ matrixLinearDef_1292 (T true) - complexAnalyticDef_136 ℂ κ (matrixLinearDef_1292 (T false)) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔩
def euclid_norm_eq_lem_8 (𝔮 : Lie ((g + g) + (r + r))) (κ : IsMultiplicativeSpectrumPoint (g + r)) : Lie (g + r) := matrixLinearDef_438 (fun A => ∀ 𝔩, IsSubmoduleCardProdLePred 𝔮 κ 𝔩 → A ∈ 𝔩)
  (fun _ _ => zero_mem _) (fun _ _ h k l m => add_mem (h l m) (k l m)) (fun c _ h l m => l.smul_mem c (h l m))
  fun _ _ h k l m => matrix_linear_mem_of_submodule_lem_232 (h l m) (k l m)
def matrixLinearDef_10 (𝔞 : Lie (g + r)) : Lie (g + r) := matrixLinearDef_438 (fun A => A ∈ 𝔞 ∧ MatrixLinearSpanNs2 0 A) ⟨zero_mem _, matrix_linear_eq_lem_6800⟩
  (fun _ _ h k => ⟨add_mem h.1 k.1, by simpa using h.2.add k.2⟩)
  (fun c _ h => ⟨𝔞.smul_mem c h.1, by simpa using h.2.smul c⟩) fun _ _ h k => ⟨matrix_linear_mem_of_submodule_lem_232 h.1 k.1, h.2.matrix_linear_le_of_matrix_lem_2 k.2⟩

theorem core_arithmetic_eq_lem_9248 {G : ℕ} {α β : IsMultiplicativeSpectrumPoint G} {a b : Lie G} (h : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 α.1) a b) (e : β = α) : MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 β.1) a b := e ▸ h
theorem matrix_linear_mem_lem_472 (F : MatrixLinearNs718) {G : Type} [Group G] {ρ : Bool → G →* IsMultiplicativeSpectrumPoint (g + r)} {π 𝒯} (D : AbelianHeightsStruct12 ρ π 𝒯) {𝔲 : Sub r} (u : PolynomialRingsNs2078 𝔲)
    {κ : IsMultiplicativeSpectrumPoint (g + r)} (hκ : MatrixLinearNs1276 κ) {b} (hb : b ∈ absDef_574 g r) (cl : (fun j => cond j (arithmeticAction κ.1 b) b) ∈ closure 𝒯) {s}
    (hs : s ∈ 𝒯) (val_lt_lem_128 : ∀ γ, MatrixLinearNs2372.CoreArithmeticNs3204 (combinatoricsGraphDef_32 (ρ true γ * κ * (ρ false γ)⁻¹).1) (combinatorics_graph_mem_lem_360 𝔲 (s false)) (combinatorics_graph_mem_lem_360 𝔲 (s true))) {a}
    (ha : a ∈ 𝒯) : matrixLinearDef_1292 (a true) - complexAnalyticDef_136 ℂ κ (matrixLinearDef_1292 (a false)) ∈ OptimalSubvarieties.core_arithmetic_le_lem (IsMatrixLinearIffPred84 (ρ true) (combinatorics_graph_mem_lem_360 𝔲 (s true))) := by
  have hβ : ∀ j : Bool, MatrixLinearNs1276 (cond j 1 κ) := by rintro (_ | _); exacts [hκ, matrix_linear_eq_lem_12654]
  obtain ⟨π', D'⟩ := F.ideal_exists_lem_30 D hβ
  have coreArithmeticDef_2492 := (F.matrix_linear_mem_lem_830 hb hκ).1
  have e1 : ∀ T : Bool → ArtinGaloisNs1088 (g + r), matrix_linear_eq_lem_120 (fun j => cond j 1 κ) T true = T true := fun T => ComplexAnalyticNs108.G.core_arithmetic_eq_lem_248 F.sqrtNormIntegralDef _
  have e2 : ∀ T : Bool → ArtinGaloisNs1088 (g + r), matrix_linear_eq_lem_120 (fun j => cond j 1 κ) T false = arithmeticAction κ.1 (T false) := fun T => rfl
  have h_mem_hyp_4370 := F.matrix_linear_mem_lem_76 hβ D.mem (by rintro (_ | _); exacts [hb, coreArithmeticDef_2492]) cl
  rw [show matrix_linear_eq_lem_120 (fun j => cond j 1 κ) (fun j => cond j (arithmeticAction κ.1 b) b) = fun _ => arithmeticAction κ.1 b from
    funext fun j => by cases j; exacts [e2 _, e1 _]] at h_mem_hyp_4370
  refine mvpoly_poly_iff_lem_178.2 fun l γ => ?_
  have c := F.matrix_linear_eq_lem_13846 (𝔲 := 𝔲) (D.mem s hs true) (D.prop_fld_1120 true γ⁻¹).1
  have := abelian_heights_lt_lem_46 F g r G _ π' _ 𝔲 _ D' u coreArithmeticDef_2492 h_mem_hyp_4370 _ ⟨_, D.artin_galois_exists_of_submodule_lem γ⁻¹ s hs, rfl⟩ (fun β => by
    rw [e1]
    refine core_arithmetic_eq_lem_9248 (matrix_eq_lem_942 (matrix_eq_lem_942 c (matrix_eq_lem_942 (val_lt_lem_128 (γ * β)) (matrix_eq_lem_866 (val_lt_lem_128 γ)))) (matrix_eq_lem_866 c)) ?_
    simp only [cond_true, cond_false, core_arithmetic_le_lem_3408, map_mul, map_inv]; group) _ ⟨a, ha, rfl⟩
  rw [e1, e1, e2, (F.matrix_linear_mem_lem_830 (D.mem a ha false) hκ).2] at this
  rw [← matrix_linear_eq_lem_7408]
  refine mvpoly_poly_iff_lem_178.1 ((matrix_linear_iff_lem_180 c _).2 ?_) l
  rw [← core_arithmetic_eq_lem_6512, ← map_mul, inv_mul_cancel, map_one, core_arithmetic_eq_lem_23376]
  exact this

theorem matrix_linear_eq_lem_6262 (F : MatrixLinearNs718) (supp_coeff_eq_lem_2 : PolynomialRingsNs1434) : IsSubmoduleExistsPred52 := fun g r M Y => by
  choose sz log_height_finrank_log_le_lem_8 using (supp_coeff_eq_lem_2 g r).1
  obtain ⟨B, hB⟩ := (((submodule_abs_le_lem_56 ((g + g) + (r + r)) Y).prod (abs_eq_lem_208 (g + r) Y)).image
    fun p => sz (euclid_norm_eq_lem_8 p.1 p.2)).bddAbove
  refine ⟨B, fun G _ ρ π 𝒯 𝔲 b κ N t D u hκ h_step_hyp_19624 hb cl a ha s1 s2 ad s hs val_lt_lem_128 α hα st => ?_⟩
  have m := D.mem s hs
  have le : IsMatrixLinearIffPred84 (ρ true) (combinatorics_graph_mem_lem_360 𝔲 (s true)) ≤ combinatorics_graph_mem_lem_360 𝔲 (s true) := fun A h => by
    have := h 1
    rwa [map_one, core_arithmetic_eq_lem_23376] at this
  have x1 := matrix_linear_mem_lem_472 F D u hκ hb cl hs val_lt_lem_128 ha
  have sum_le_lem_288 := matrix_linear_exists_lem_1036 F D u hs a ha
  generalize IsMatrixLinearIffPred84 (ρ true) (combinatorics_graph_mem_lem_360 𝔲 (s true)) = 𝔞 at le x1 sum_le_lem_288
  have matrixLinearDef_510 : ∀ T : Bool → ArtinGaloisNs1088 (g + r), (∀ j, T j ∈ absDef_574 g r) → OptimalSubvarieties.ConvexMeasureNs1540 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) (IsIdealAbsExistsPred T) →
      matrixLinearDef_1292 (T true) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔞.normalizer ∧ matrixLinearDef_1292 (T true) - complexAnalyticDef_136 ℂ κ (matrixLinearDef_1292 (T false)) ∈ OptimalSubvarieties.core_arithmetic_le_lem 𝔞 := fun T h k => by
    have := F.matrix_linear_prop_of_mvpoly_poly_lem_2 (F.core_arithmetic_eq_lem_19562 (D.mem a ha)).1 k (𝔣 := convex_measure_eq_lem_120 κ 𝔞) (by
      rw [(F.core_arithmetic_eq_lem_19562 (D.mem a ha)).2]
      exact matrix_linear_iff_lem_32.2 ⟨submodule_le_lem_38 ((F.matrix_linear_iff_lem_1104 sum_le_lem_288.1 sum_le_lem_288.2.1).1 sum_le_lem_288) (F.matrix_linear_eq_lem_13516 sum_le_lem_288.1).2.2, x1⟩)
    rw [(F.core_arithmetic_eq_lem_19562 h).2] at this
    exact matrix_linear_iff_lem_32.1 this
  have submoduleDef_162 : IsSubmoduleCardProdLePred (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) κ (matrixLinearDef_10 𝔞) := ⟨fun _ h => h.2, fun T h k =>
    ⟨mvpoly_poly_iff_lem_178.2 fun l => matrix_linear_iff_lem_1230.2 fun A hA => ⟨matrix_linear_iff_lem_1230.1 (mvpoly_poly_iff_lem_178.1 (matrixLinearDef_510 T h k).1 l) A hA.1, ((F.matrix_linear_mem_lem_2684 (h true)).artin_galois_le_lem_818 l).matrix_linear_le_of_matrix_lem_2 hA.2⟩,
      mvpoly_poly_iff_lem_178.2 fun l => ⟨mvpoly_poly_iff_lem_178.1 (matrixLinearDef_510 T h k).2 l, by
        simpa using ((F.matrix_linear_mem_lem_2684 (h true)).core_arithmetic_prop_lem_12 ((F.matrix_linear_mem_lem_2684 (h false)).MatrixLinearNs2008 hκ)).artin_galois_le_lem_818 l⟩⟩⟩
  have hα' := fun j => matrix_linear_eq_lem_3084 (hα j)
  refine ⟨F.matrix_linear_prop_lem_1604 hα' m ⟨_, N, le_rfl, ad s hs, s1, fun T₀ h₀ T₂ h₂ k => F.finrank_submodule_subset_lem (m true) u ⟨h₂, ?_⟩⟩, ?_⟩
  · have linear_recurrence_eq_lem_486 := (matrixLinearDef_510 (fun j => cond j T₂ T₀) (by rintro (_ | _); exacts [h₀.1, h₂]) k).2
    have linear_recurrence_eq_lem_500 := (matrix_linear_iff_lem_180 ((F.val_fld_2816 g r _ (F.polynomialRingsDef_1072 hκ)).2.1 𝔲) _).1 h₀.2
    convert add_mem (submodule_le_lem_38 le (sub_mem linear_recurrence_eq_lem_486 (matrixLinearDef_510 s m (ad s hs)).2))
      (submodule_le_lem_38 ((le_sup_right : subsetEqualIndicator g 𝔲 ≤ tensorLiouvilleDef_70 𝔲 _).trans (F.artin_galois_le_lem_2424 (m true) u)) linear_recurrence_eq_lem_500) using 1
    simp only [core_arithmetic_eq_lem_14810, cond_true, cond_false]; abel
  · obtain ⟨𝔫, c⟩ := matrix_linear_exists_lem_996 (α true)⁻¹ (euclid_norm_eq_lem_8 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) κ)
    have p0 : ∀ A ∈ euclid_norm_eq_lem_8 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) κ, MatrixLinearSpanNs2 0 A := fun A h => (h _ submoduleDef_162).2
    have n1 : OptimalSubvarieties.ArtinGaloisNs1668 (euclid_norm_eq_lem_8 (combinatorics_graph_mem_lem_360 ⊥ (IsIdealAbsExistsPred a)) κ) (s true) := (F.matrix_linear_iff_lem_1104 (m true) fun A h => polynomial_rings_ne_zero_lem_164.2 ⟨0, p0 A h⟩).2
      (F.matrix_linear_le_lem_1848 (m true) (mvpoly_poly_iff_lem_178.2 fun l => matrix_linear_iff_lem_1230.2 fun A hA 𝔩 h =>
        matrix_linear_iff_lem_1230.1 (mvpoly_poly_iff_lem_178.1 (h.2 s m (ad s hs)).1 l) A (hA 𝔩 h)))
    have mk := F.matrix_linear_mem_lem_830 (m false) hκ
    refine ⟨𝔫, ((F.mvpoly_poly_eq_lem_4 (hα' true) c).2 _).1 n1, fun A hA j => ?_,
      (F.mvpoly_poly_eq_lem_4 (hα' true) c).1 B (combinatorics_graph_le_lem_2542 (log_height_finrank_log_le_lem_8 _) (hB ⟨(_, κ), ⟨s2, h_step_hyp_19624⟩, rfl⟩)), fun T hT => ?_,
      _, inv_mem st, _, (F.complex_analytic_eq_lem_108 (hα' true) c (m true) mk.1).1 ⟨mk.1, ?_⟩, ?_⟩
    · have := (p0 _ ((matrix_linear_iff_lem_1280 (matrix_eq_lem_866 c) A).1 hA)).MatrixLinearNs2008 (hα' true)
      rw [core_arithmetic_eq_lem_15126] at this
      rw [convex_measure_iff_lem_120.2 this.2 j, zero_smul]
    · obtain ⟨T, h, rfl⟩ := F.surj_eq_lem (hα' true) hT.1
      exact (F.complex_analytic_eq_lem_108 (hα' true) (F.tensor_liouville_prop_lem_220 (m true) (hα' true)) (m true) h).1 (F.finrank_submodule_subset_lem (m true) u
        ⟨h, submodule_le_lem_38 (fun A hA => le (hA _ submoduleDef_162).1) ((F.complex_analytic_eq_lem_108 (hα' true) c (m true) h).2 hT).2⟩)
    · rw [mk.2, ← neg_sub]
      exact neg_mem (mvpoly_poly_iff_lem_178.2 fun l 𝔩 h => mvpoly_poly_iff_lem_178.1 (h.2 s m (ad s hs)).2 l)
    · rw [← F.matrix_linear_eq_lem_5850 (m false) (hα' true) hκ, ← F.matrix_linear_eq_lem_5850 (m false)
        (matrix_linear_eq_lem_3084 (matrix_linear_eq_lem_10010 (matrix_linear_eq_lem_10010 (hα' true) hκ) (hα false))) (matrix_linear_eq_lem_10010 (hα' true) hκ)]
      exact congrArg (fun x : IsMultiplicativeSpectrumPoint (g + r) => arithmeticAction x.1 (s false)) (by group)

end OptimalSubvarieties.MatrixLinearNs1842.G
