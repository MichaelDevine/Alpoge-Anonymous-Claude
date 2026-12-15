module
public import Proofs.MatrixLinear.MatrixLinearNs370SubmoduleIffPart2
public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphEqPart3

@[expose] public section

noncomputable section
namespace PlacedTensorLiouville.MatrixLinearNs370
open CoreArithmeticNs170 ConvexMeasureNs2026 Matrix
variable {K : Type} [Field K] {M : ConvexMeasureNs826.{0} K} {O : M.Sub Unit}

namespace CoreArithmeticNs506
variable (G : CoreArithmeticNs506 M) (h : ∀ i, Stab (G.π i) O)

def coreArithmeticDef_68 : CoreArithmeticNs506 (ConvexMeasureNs2026.cont_measurable_norm_eq_lem ⊤ O le_top) where
  π i := matrixLinearDef_1040 O ⟨G.π i, h i⟩
  idem i := by rw [← map_mul]; exact congrArg _ (Subtype.ext (G.idem i))
  matrix_linear_eq_zero_lem_1342 i j hij := by rw [← map_mul, ← map_zero (matrixLinearDef_1040 O)]; exact congrArg _ (Subtype.ext (G.matrix_linear_eq_zero_lem_1342 i j hij))
  total := by simp only [matrix_linear_eq_zero_lem_336, ← matrix_linear_eq_lem_2260, G.total, matrix_linear_eq_lem_10688]
  sq := G.sq.of_nonneg_of_le (fun _ => mul_nonneg (sq_nonneg _) (ConvexMeasureNs826.matrix_le_lem_220 _)) fun i =>
    mul_le_mul_of_nonneg_left (by rw [matrix_linear_eq_zero_lem_336]; exact matrix_linear_exists_lem_336 _) (sq_nonneg _)

theorem core_arithmetic_eq_lem_12764 (i : ℤ) : (G.coreArithmeticDef_68 h).π i = matrixLinearDef_1040 O ⟨G.π i, h i⟩ := rfl

theorem core_arithmetic_eq_lem_4656 (i : ℤ) : (G.coreArithmeticDef_68 h).suppSumProdDef i = tensor_liouville_le_lem_2 ⊤ O le_top Unit (G.suppSumProdDef i) := by
  show ⨆ l ≥ i, IsSubmoduleAbsExistsPred2 (matrixLinearDef_1040 O ⟨G.π l, h l⟩) = tensor_liouville_le_lem_2 ⊤ O le_top Unit (⨆ l ≥ i, IsSubmoduleAbsExistsPred2 (G.π l))
  simp only [matrix_linear_eq_zero_lem_336, matrix_linear_eq_lem_2260]

theorem core_arithmetic_eq_lem_22714 (i : ℤ) : (G.coreArithmeticDef_68 h).core_arithmetic_le_lem_36 i = tensor_liouville_le_lem_2 ⊤ O le_top Unit (G.core_arithmetic_le_lem_36 i) := by
  show ⨆ l < i, IsSubmoduleAbsExistsPred2 (matrixLinearDef_1040 O ⟨G.π l, h l⟩) = tensor_liouville_le_lem_2 ⊤ O le_top Unit (⨆ l < i, IsSubmoduleAbsExistsPred2 (G.π l))
  simp only [matrix_linear_eq_zero_lem_336, matrix_linear_eq_lem_2260]

theorem core_arithmetic_le_lem_3844 (φ : ℤ → K) (hφ : Stab (G.polynomial_rings_eq_lem_74 φ) O) : matrixLinearDef_1040 O ⟨G.polynomial_rings_eq_lem_74 φ, hφ⟩ = (G.coreArithmeticDef_68 h).polynomial_rings_eq_lem_74 φ :=
  (G.coreArithmeticDef_68 h).convex_measure_eq_lem_644 fun i => by
    rw [convex_measure_eq_lem_7614, core_arithmetic_eq_lem_12764, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (G.convex_measure_eq_lem_7614 φ i))

theorem abs_eq_lem_424 {n : ℕ} (h₁ : G.suppSumProdDef n ≤ O) (h₂ : G.core_arithmetic_le_lem_36 (-n) ≤ O) : (G.coreArithmeticDef_68 h).ConvexMeasureCalculusNs n := fun i hi => by
  rw [core_arithmetic_eq_lem_12764]
  exact matrix_linear_eq_zero_lem_732 (hi.elim (fun hl => (G.convex_measure_le_lem_3292 hl).trans h₂) fun hg => (G.convex_measure_le_lem_3404 hg).trans h₁)
end CoreArithmeticNs506

namespace CoreArithmeticNs3906
variable {S : CoreArithmeticNs3906 M} {T : M.Sub Unit}

theorem CoreArithmeticNs50.core_arithmetic_eq_lem_13484 (h : S.CoreArithmeticNs50 T) (α : K) : Stab (S.u α) T :=
  S.combinatorics_graph_prop_lem_512.artin_galois_exists_of_submodule_lem h.1 (fun l => (h.2 l).1) α

theorem CoreArithmeticNs50.core_arithmetic_eq_lem_5218 (h : S.CoreArithmeticNs50 T) (β : K) : Stab (S.v β) T :=
  S.combinatorics_graph_prop_lem_416.artin_galois_exists_of_submodule_lem h.1 (fun l => (h.2 l).2) β

def coreArithmeticDef_68 (S : CoreArithmeticNs3906 M) (h : S.CoreArithmeticNs50 O) : CoreArithmeticNs3906 (ConvexMeasureNs2026.cont_measurable_norm_eq_lem ⊤ O le_top) where
  toCoreArithmeticNs506 := S.toCoreArithmeticNs506.coreArithmeticDef_68 h.1
  U l := matrixLinearDef_1040 O ⟨S.U l, (h.2 l).1⟩
  V l := matrixLinearDef_1040 O ⟨S.V l, (h.2 l).2⟩
  u α := matrixLinearDef_1040 O ⟨S.u α, h.core_arithmetic_eq_lem_13484 α⟩
  v β := matrixLinearDef_1040 O ⟨S.v β, h.core_arithmetic_eq_lem_5218 β⟩
  U_zero := (congrArg _ (Subtype.ext S.U_zero)).trans (map_one _)
  zmod_eq_zero_lem_82 := (congrArg _ (Subtype.ext S.zmod_eq_zero_lem_82)).trans (map_one _)
  deriv_deg_exists_of_mvpoly_poly_lem i l := by
    simp only [CoreArithmeticNs506.core_arithmetic_eq_lem_12764, ← map_mul]
    exact congrArg _ (Subtype.ext (S.deriv_deg_exists_of_mvpoly_poly_lem i l))
  prop_fld_990 i l := by
    simp only [CoreArithmeticNs506.core_arithmetic_eq_lem_12764, ← map_mul]
    exact congrArg _ (Subtype.ext (S.prop_fld_990 i l))
  prop_fld_850 α i l := by
    simp only [CoreArithmeticNs506.core_arithmetic_eq_lem_12764, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.prop_fld_850 α i l))
  complex_analytic_eventually_lem_36 α i j hij := by
    simp only [CoreArithmeticNs506.core_arithmetic_eq_lem_12764, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.complex_analytic_eventually_lem_36 α i j hij))).trans (map_zero _)
  prop_fld_1746 β i l := by
    simp only [CoreArithmeticNs506.core_arithmetic_eq_lem_12764, ← map_mul, ← map_smul]
    exact congrArg _ (Subtype.ext (S.prop_fld_1746 β i l))
  prop_fld_738 β i j hij := by
    simp only [CoreArithmeticNs506.core_arithmetic_eq_lem_12764, ← map_mul]
    exact (congrArg _ (Subtype.ext (S.prop_fld_738 β i j hij))).trans (map_zero _)
  witt_subspace_eq_lem_1476 α β := (congrArg _ (Subtype.ext (S.witt_subspace_eq_lem_1476 α β))).trans (map_mul _ _ _)
  prop_fld_730 α β := (congrArg _ (Subtype.ext (S.prop_fld_730 α β))).trans (map_mul _ _ _)
  join i := by
    rw [CoreArithmeticNs506.core_arithmetic_eq_lem_4656, CoreArithmeticNs506.core_arithmetic_eq_lem_22714, matrix_linear_eq_lem_8388, matrix_linear_eq_lem_8388]
    exact congrArg _ (S.join i)

theorem CoreArithmeticNs50.coreArithmeticDef_68 (h : S.CoreArithmeticNs50 O) (hT : S.CoreArithmeticNs50 T) : (S.coreArithmeticDef_68 h).CoreArithmeticNs50 (tensor_liouville_le_lem_2 ⊤ O le_top Unit T) :=
  ⟨fun i => Stab.IsPolynomialRingsExistsPred102 (f := ⟨S.π i, h.1 i⟩) (hT.1 i),
    fun l => ⟨Stab.IsPolynomialRingsExistsPred102 (f := ⟨S.U l, (h.2 l).1⟩) (hT.2 l).1, Stab.IsPolynomialRingsExistsPred102 (f := ⟨S.V l, (h.2 l).2⟩) (hT.2 l).2⟩⟩
end CoreArithmeticNs3906

namespace ConvexMeasureNs906
variable (S : ConvexMeasureNs906 M) (h : S.CoreArithmeticNs50 O) (hρ : ∀ g, Stab (S.ρ g).1 O)

def coreArithmeticDef_2760 : SpecialLinearGroup (Fin 2) K →* coreArithmeticDef_2520 O :=
  ((Units.coeHom _).comp S.ρ).codRestrict (coreArithmeticDef_2520 O) hρ

def coreArithmeticDef_68 : ConvexMeasureNs906 (ConvexMeasureNs2026.cont_measurable_norm_eq_lem ⊤ O le_top) where
  toCoreArithmeticNs3906 := S.toCoreArithmeticNs3906.coreArithmeticDef_68 h
  ρ := ((matrixLinearDef_1040 O).toRingHom.toMonoidHom.comp (S.coreArithmeticDef_2760 hρ)).toHomUnits
  sum_mem_fld_6 α := congrArg (matrixLinearDef_1040 O) (Subtype.ext (S.sum_mem_fld_6 α))
  sum_mem_fld_2 β := congrArg (matrixLinearDef_1040 O) (Subtype.ext (S.sum_mem_fld_2 β))
  sum_mem_fld t := (congrArg (matrixLinearDef_1040 O) (Subtype.ext (S.sum_mem_fld t))).trans
    (S.toCoreArithmeticNs506.core_arithmetic_le_lem_3844 h.1 _ (S.sum_mem_fld t ▸ hρ (detDef_24 t)))

theorem core_arithmetic_eq_lem_7484 (s : OnePoint K) : (S.coreArithmeticDef_68 h hρ).mvpoly_poly_weighted_homog_le_lem_2 s = poly_coeff_mem_lem_8 ⊤ O le_top (S.mvpoly_poly_weighted_homog_le_lem_2 s) := by
  refine FilteredRingGrading.ext (funext fun a => ?_)
  show (convexMeasureDef_570 _ _).step a = tensor_liouville_le_lem_2 ⊤ O le_top Unit ((convexMeasureDef_570 _ _).step a)
  rw [convex_measure_eq_lem_3418, convex_measure_eq_lem_3418, CoreArithmeticNs506.convex_measure_eq_lem_3514, CoreArithmeticNs506.convex_measure_eq_lem_3514]
  show Sub.matrixLinearDef_58 (matrixLinearDef_1040 O (S.coreArithmeticDef_2760 hρ (detDef_18 s))) ((S.toCoreArithmeticNs506.coreArithmeticDef_68 h.1).suppSumProdDef _) = _
  rw [CoreArithmeticNs506.core_arithmetic_eq_lem_4656, matrix_linear_eq_lem_8388]
  rfl
end ConvexMeasureNs906
end PlacedTensorLiouville.MatrixLinearNs370
