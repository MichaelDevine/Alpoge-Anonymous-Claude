import Proofs.CombinatoricsGraph.MatrixLinearNs44CombinatoricsGraphLe
import Proofs.CoreArithmetic.MatrixLinearNs44MvpolyPolyAnalytic
import Proofs.CoreArithmetic.PureShimuraWittSubspaceNs60

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs44
open Set PureShimura.AbelianHeightsNs16
open MatrixLinearNs2372 (ConvexMeasureNs1122)

theorem matrix_linear_eq_lem_8706 {ι : Type} [Finite ι] (K : Subfield ℂ) {x : ι → ℂ} (a : ∀ i, IsAlgebraic ℚ (x i)) :
    ∃ E : IntermediateField K ℂ, FiniteDimensional K E ∧ ∀ i, x i ∈ E :=
  ⟨IntermediateField.adjoin K (range x), IntermediateField.finiteDimensional_adjoin
    (forall_mem_range.2 fun i => ((a i).tower_top K).isIntegral), fun i => IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
theorem polynomial_rings_not_of_val_lem_2 (v : ConvexMeasureNs1330) (supp_coeff_eq_lem_16 : IsAbsIffPred12) (IsMvpolyPolyCoeffNeZeroPred : MvpolyPolyAnalyticStruct4) (D : PolynomialRingsNs280) {Γ} {M : ℕ} (ar : SchemesCurvesGaloisNs D.L D.y₀ Γ) (M0 : 0 < M) (le : D.core_arithmetic_eq_of_matrix_lem_476 M ≤ Γ) :
    ∃ c : ConvexMeasureNs240 D.L D.y₀ Γ, ∀ S, WittSubspaceNs904 D.L D.y₀ Γ S → dim D.L D.y₀ Γ S = 0 → ∀ J ∈ S, ∃ d, c.PolynomialRingsLemmasNs ∅ d J := by
  have h := polynomial_rings_prop_lem_952 v ar
  obtain ⟨r, k, u, c, b, a⟩ := IsMvpolyPolyCoeffNeZeroPred D Γ M M0 le h.g1
  obtain ⟨B, -, d2, d3⟩ := supp_coeff_eq_lem_16 D
  choose f f1 f2 using fun i => (d3 Γ h.g1 k).2 _ (c.finrankDef_12 i).1.1 (c.finrankDef_12 i).2 (b i)
  have q : ∀ y F, IsFrame D.L D.y₀ y F → ConvexMeasureNs1122 (u y) fun i => f i F := fun y F t => let ⟨s, s0, e⟩ := d2 y F t
    ⟨_, pow_ne_zero k s0, funext fun i => (e Γ k _ (f1 i)).trans (congrArg _ (f2 i y t.1))⟩
  have z : ∀ y F, IsFrame D.L D.y₀ y F → (fun i => f i F) ≠ 0 := fun y F t => let ⟨_, s0, e⟩ := q y F t
    e ▸ smul_ne_zero s0 (c.ne y t.1)
  refine ⟨⟨r, k, f, f1, fun y F t => Function.ne_iff.1 (z y F t), fun x F y G t t' m => (c.sep x t.1 y t'.1 (matrix_linear_eq_lem_12252 (q x F t)
    (matrix_linear_eq_lem_12252 (matrix_linear_eq_lem_1584 (z x F t) (z y G t') m) (matrix_linear_eq_lem_3008 (q y G t'))))).imp fun _ ⟨a, _, i, j⟩ => ⟨a, i ▸ j⟩⟩,
    fun T i d y j => ?_⟩
  unfold dim chains_2 Subvariety at d
  rw [h.e] at d
  have w := CoreArithmeticNs192.PolynomialRingsNs1144.core_arithmetic_subset_lem_24 ((h.snd v).1 T i).1 j
  obtain ⟨E, e1, e2⟩ := matrix_linear_eq_lem_8706 (Subfield.closure ((∅ : Finset ℂ) : Set ℂ)) fun p : Fin r × Fin r =>
    a y (((v.abs_subset_lem D).2.1 y w).2 (Nat.le_zero.1 ((h.matrix_linear_le_lem_1994 v i j).trans_eq d))) p.1 p.2
  refine ⟨_, w, E, e1, le_rfl, fun F t i j => ?_⟩
  obtain ⟨s, s0, e⟩ := q y F t
  change f i F / f j F ∈ E
  rw [show f i F = s * u y i from congrFun e i, show f j F = s * u y j from congrFun e j, mul_div_mul_left _ _ s0]
  exact e2 (i, j)
theorem nat_deg_ne_zero_of_coeff_lem (v : ConvexMeasureNs1330) (supp_coeff_eq_lem_16 : IsAbsIffPred12) (IsMvpolyPolyCoeffNeZeroPred : MvpolyPolyAnalyticStruct4) : WittSubspaceNs60 := fun n L J _ M m ar M0 le =>
  polynomial_rings_not_of_val_lem_2 v supp_coeff_eq_lem_16 IsMvpolyPolyCoeffNeZeroPred ⟨n, L, J, m⟩ ar M0 fun γ g => let t := ((v.lv _ M).1 γ).1 g; le γ t.1 t.2

end PureShimura.MatrixLinearNs44
