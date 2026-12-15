import Mathlib
import Proofs.ComplexAnalytic.MatrixLinearNs1428MvpolyPolyStruct162
import Proofs.MatrixLinear.MatrixLinearNs1428ArtinGaloisLt
import Proofs.ComplexAnalytic.MatrixLinearNs1428ComplexAnalyticEqPart4
set_option autoImplicit false
set_option linter.deprecated false
noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs1428
open Matrix Complex Filter Topology Metric MatrixLinearNs2372 MatrixLinearNs2372.MatrixLinearNs1428
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem submodule_matrix_mem_lem_10 {g r : ℕ} {R : Type} [Field R] (x y : MatrixLinearNs2262 g r R) : matrixLinearDef_962 x (y - x) = matrixLinearDef_962 x y := by
  simp only [matrixLinearDef_962, transpose_sub, Matrix.mul_sub, Matrix.sub_mul]
  abel

theorem matrix_linear_iff_of_submodule_matrix_lem {m n : Type} {L : Submodule ℚ (Matrix m n ℚ)} {x : Matrix m n ℝ} (h : x ∈ submoduleMatrixSubmoduleDef ℝ L) : matrixMatrixDef_14 x ∈ submoduleMatrixSubmoduleDef ℂ L := by
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a, ha, rfl⟩ := hy
    exact Submodule.subset_span ⟨a, ha, by ext i j; simp [matrixMatrixDef_14]⟩
  | zero => exact (show matrixMatrixDef_14 (0 : Matrix m n ℝ) = 0 by ext i j; simp [matrixMatrixDef_14]) ▸ Submodule.zero_mem _
  | add y z _ _ hy hz => exact (show matrixMatrixDef_14 y + matrixMatrixDef_14 z = matrixMatrixDef_14 (y + z) by ext i j; simp [matrixMatrixDef_14]) ▸ Submodule.add_mem _ hy hz
  | smul t y _ hy => exact (show (t : ℂ) • matrixMatrixDef_14 y = matrixMatrixDef_14 (t • y) by ext i j; simp [matrixMatrixDef_14]) ▸ Submodule.smul_mem _ _ hy

theorem matrix_linear_eq_lem_10774 {G : ℕ} (γ : IsMultiplicativeSpectrumPoint G) : combinatoricsGraphDef_32 γ.1 * combinatoricsGraphDef_32 γ⁻¹.1 = 1 := by
  have : (γ.1 * γ⁻¹.1).map (Int.castRingHom ℚ) = 1 := by
    rw [← Submonoid.coe_mul, mul_inv_cancel]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  rw [Matrix.map_mul] at this
  exact this
theorem matrix_mem_lem_264 {G : ℕ} (γ : IsMultiplicativeSpectrumPoint G) : (combinatoricsGraphDef_32 γ.1)⁻¹ = combinatoricsGraphDef_32 γ⁻¹.1 := Matrix.inv_eq_right_inv (matrix_linear_eq_lem_10774 γ)

theorem matrix_linear_prop_lem_692 {g r : ℕ} {β β' Y : AbelianHeightsNs14 (g + r) ℚ} (h : IsMatrixLinearMemPred2 β) (h' : IsMatrixLinearMemPred2 β') (hb : β * β' = 1) (hY : IsTensorLiouvilleExistsPred10 Y) :
    IsTensorLiouvilleExistsPred10 (β * Y * β') := by
  obtain ⟨h1, c, h2⟩ := hY
  refine ⟨?_, c, fun j => by rw [← mulVec_mulVec, ← mulVec_mulVec, h'.2, h2, mulVec_smul, h.2]⟩
  have matrix_eq_zero_lem_168 := SymplecticGroup.mem_iff'.1 h.1
  have e1 : βᵀ * J (Fin (g + r)) ℚ = J (Fin (g + r)) ℚ * β' := by
    conv_rhs => rw [← matrix_eq_zero_lem_168, Matrix.mul_assoc, hb, Matrix.mul_one]
  have e2 : J (Fin (g + r)) ℚ * β = β'ᵀ * J (Fin (g + r)) ℚ := by
    conv_rhs => rw [← matrix_eq_zero_lem_168, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, hb, transpose_one, Matrix.one_mul]
  unfold PolynomialRingsNs660 at h1 ⊢
  calc _ = β'ᵀ * Yᵀ * (βᵀ * J _ ℚ) + J _ ℚ * β * Y * β' := by simp only [transpose_mul, Matrix.mul_assoc]
    _ = β'ᵀ * (Yᵀ * J _ ℚ + J _ ℚ * Y) * β' := by
        rw [e1, e2]; simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h1, Matrix.mul_zero, Matrix.zero_mul]

section
variable {g r : ℕ} {d e : Type} [Fintype d] [Fintype e] {h : MvPolynomial d ℂ} {S : Set (WittSubspaceNs134 (g + r) d e)}
  {Γ : Subgroup (IsMultiplicativeSpectrumPoint (g + r))}
def MatrixLinearNs1262 (X : MvpolyPolyStruct104 h S Γ g r) (x : complexAnalyticDef_90 (g + r)) : ArtinGaloisNs1088 (g + r) := IsConvexMeasureExistsPred2 (sym (X.pr x)) (X.v x) (matrixMatrixDef_14 (X.s₁ x) + I • matrixMatrixDef_14 (X.s₂ x))
def MatrixLinearNs70 (X : MvpolyPolyStruct104 h S Γ g r) (v : MatrixLinearNs2262 g r ℚ) (s : MatrixLinearNs1734 r ℚ) : Prop := s.IsSymm ∧
  (∀ p ∈ S, sym p.2.1 = artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v s) (MatrixLinearNs1262 X p.2.1)) ∧
    ∀ γ : Γ, combinatoricsGraphDef_32 γ.1.1 * combinatorics_graph_eq_lem_20 1 v s = combinatorics_graph_eq_lem_20 1 v s * combinatorics_graph_eq_lem_20 (complexAnalyticDef_30 ℚ (X.π γ)) (X.b γ) (X.c γ)
theorem matrix_linear_prop_lem_1222 (X : MvpolyPolyStruct104 h S Γ g r) {p : WittSubspaceNs134 (g + r) d e} (hp : p ∈ S) :
    (matrixMatrixDef_14 (X.s₁ p.2.1) + I • matrixMatrixDef_14 (X.s₂ p.2.1)).IsSymm :=
  ((X.ran p hp).2.2.2.1.map _).add (((X.ran p hp).2.2.2.2.map _).smul I)
theorem matrix_linear_mem_lem_1944 (core_arithmetic_iff_lem_756 : IsMatrixLinearIffPred122) (v : MatrixLinearNs2262 g r ℚ) {s : MatrixLinearNs1734 r ℚ} (hs : s.IsSymm) : IsMatrixLinearMemPred2 (combinatorics_graph_eq_lem_20 1 v s) :=
  (((core_arithmetic_iff_lem_756 g r).1 ℚ).1 _).2 ⟨1, one_mem _, v, s, hs, rfl⟩

theorem matrix_linear_exists_lem_1172 (sqrtNormIntegralDef : ArtinGaloisNs94) (h_step_hyp_15224 : IsMatrixLinearIffPred110) (core_arithmetic_iff_lem_756 : IsMatrixLinearIffPred122) (h_step_hyp_48392 : IsMatrixLinearIffPred138) (det_ne_zero_lem_60 : IsDetIffPred6) {X Y : MvpolyPolyStruct104 h S Γ g r} {v v₀ : MatrixLinearNs2262 g r ℚ}
    {s : MatrixLinearNs1734 r ℚ} (hT : SchemesCurvesNs116 X Y v₀) (hF : MatrixLinearNs70 X v s) : ∃ v' s', MatrixLinearNs70 Y v' s' := by
  have hmul := ((core_arithmetic_iff_lem_756 g r).1 ℚ).2.2
  have e0 := (hmul 1 (one_mem _) v s).2.1 1 v₀ 0
  rw [Matrix.mul_one] at e0
  have hpr : Y.pr = X.pr := congrArg ConvexMeasureNs2114.pr hT.1
  have hπ : Y.π = X.π := congrArg ConvexMeasureNs2114.π hT.1
  refine ⟨v + (1 : AbelianHeightsNs14 g ℚ) * v₀, s + 0 + (2 : ℚ)⁻¹ • matrixLinearDef_962 v ((1 : AbelianHeightsNs14 g ℚ) * v₀),
    (hF.1.add isSymm_zero).add (((h_step_hyp_15224 g r).1 ℚ 0 0 0 0 0 v ((1 : AbelianHeightsNs14 g ℚ) * v₀) 0 0).2.2.2.1.smul _),
    fun p hp => ?_, fun γ => ?_⟩
  · obtain ⟨hm, -, -, -, hact⟩ := (h_step_hyp_48392 g r).2.1 _ (Y.matrix_linear_eq_lem_6810 p hp).2 (Y.v p.2.1) _ (matrix_linear_prop_lem_1222 Y hp)
    rw [← e0, MatrixLinearNs1262, ((det_ne_zero_lem_60 g r _ hm).2.2.2 _ (matrix_linear_mem_lem_1944 core_arithmetic_iff_lem_756 v₀ isSymm_zero)).2.2 _ (matrix_linear_mem_lem_1944 core_arithmetic_iff_lem_756 v hF.1),
      hact 1 (one_mem _) v₀ 0 isSymm_zero, hF.2.1 p hp, MatrixLinearNs1262, ((sqrtNormIntegralDef g).2.2.1 _).1, hpr,
      show toR (1 : AbelianHeightsNs14 g ℚ) = 1 from Matrix.map_one _ Rat.cast_zero Rat.cast_one, Matrix.one_mul,
      (hT.2.1 _).1, (hT.2.1 _).2.1, (hT.2.1 _).2.2, sub_add_cancel, submodule_matrix_mem_lem_10]
    congr 2
    ext i j
    simp [matrixMatrixDef_14, submoduleMatrixMatrixDef_2]
    ring
  · rw [← e0, ← Matrix.mul_assoc, hF.2.2, Matrix.mul_assoc, Matrix.mul_assoc,
      (hmul (complexAnalyticDef_30 ℚ (X.π γ)) ((sqrtNormIntegralDef g).2.1 (X.π γ)).1 _ _).2.1, (hmul 1 (one_mem _) _ _).2.1 (complexAnalyticDef_30 ℚ (Y.π γ)), hπ, (hT.2.2 γ).1,
      (hT.2.2 γ).2]
    simp only [Matrix.one_mul, Matrix.mul_one, submodule_matrix_mem_lem_10]
    congr 2 <;> abel
end

theorem matrix_linear_eq_lem_4658 : IsComplexAnalyticEqPred230 := by
  intro sqrtNormIntegralDef complex_analytic_eq_lem_634 h_step_hyp_15224 core_arithmetic_iff_lem_756 h_step_hyp_48392 det_ne_zero_lem_60 h_step_hyp_43216 matrix_linear_eq_lem_10760 complex_analytic_mem_lem_50 mon matrix_linear_eq_zero_lem_1696 matrix_linear_le_lem_1930 abs_eq_lem_542 mvpoly_poly_matrix_eq_lem_62 abelianHeightsDef_260 complexAnalyticDef_38 span g r d e _ _ h S Γ hM
  obtain ⟨X, hX1, hX2⟩ := mvpoly_poly_matrix_eq_lem_62 g r d e h S Γ hM
  obtain ⟨v₀, Y, B, y, hT, hW⟩ := abelianHeightsDef_260 _ g r d e h S Γ hM.polynomial_rings_iff_lem_290 hM.conn X
  obtain ⟨𝔫, core_arithmetic_le_lem_1142⟩ := mon _ d e h S Γ hM.polynomial_rings_iff_lem_290 hM.conn g Y.toConvexMeasureNs2114
  obtain ⟨v₁, Z, L, hT', IsConvexMeasureExistsPred82, -⟩ := complexAnalyticDef_38 _ g r d e h S Γ hM.polynomial_rings_iff_lem_290 hM.conn Y B y hW 𝔫 core_arithmetic_le_lem_1142
  have h_step_hyp_56442 : ∀ p ∈ S, sym (X.pr p.2.1) = tau_2 (sym p.2.1) := fun p hp => by
    rw [(hX1 _).1]; exact matrix_eq_lem_2478 (hM.mem p hp).2.1
  have hF0 : MatrixLinearNs70 X 0 0 := by
    refine ⟨isSymm_zero, fun p hp => ?_, fun γ => ?_⟩
    · rw [((core_arithmetic_iff_lem_756 g r).1 ℚ).2.1, ((sqrtNormIntegralDef _).2.2.1 _).1, MatrixLinearNs1262, h_step_hyp_56442 p hp, (hX1 _).2.1, (hX1 _).2.2.1, (hX1 _).2.2.2]
      conv_lhs => rw [← ((h_step_hyp_48392 g r).1 _ (hM.mem p hp)).1]
      congr 1
      ext i j
      simp [matrixMatrixDef_14, mul_comm I]
    · rw [((core_arithmetic_iff_lem_756 g r).1 ℚ).2.1, Matrix.mul_one, Matrix.one_mul]
      exact (hX2 γ).2
  obtain ⟨_, _, val_fld_1424⟩ := matrix_linear_exists_lem_1172 sqrtNormIntegralDef h_step_hyp_15224 core_arithmetic_iff_lem_756 h_step_hyp_48392 det_ne_zero_lem_60 hT hF0
  obtain ⟨v, s, hs, matrix_linear_exists_lem_288, h_mem_hyp_3096⟩ := matrix_linear_exists_lem_1172 sqrtNormIntegralDef h_step_hyp_15224 core_arithmetic_iff_lem_756 h_step_hyp_48392 det_ne_zero_lem_60 hT' val_fld_1424
  have hper : Z.toConvexMeasureNs2114 = X.toConvexMeasureNs2114 := hT'.1.trans hT.1
  have hτ : ∀ p ∈ S, tau_2 (sym p.2.1) = sym (Z.pr p.2.1) := fun p hp => by
    rw [show Z.pr = X.pr from congrArg ConvexMeasureNs2114.pr hper, h_step_hyp_56442 p hp]
  have hα := matrix_linear_mem_lem_1944 core_arithmetic_iff_lem_756 v hs
  set α := combinatorics_graph_eq_lem_20 1 v s with h_eq_hyp_9566
  have hu : IsUnit α.det := SymplecticGroup.symplectic_det hα.1
  obtain ⟨𝔩, h_mem_hyp_1386⟩ := (complex_analytic_eq_lem_634 _ α hα.1).1 (mk false 𝔫 B L)
  obtain ⟨artin_galois_eq_lem_782, e0, e1, e2⟩ := (h_step_hyp_15224 g r).2.2.2 false 𝔫 B L IsConvexMeasureExistsPred82.det_eq_lem_342
  have hn := IsConvexMeasureExistsPred82.mon
  have h_mem_hyp_1298 : ∀ p ∈ S, MatrixLinearNs2372.ArtinGaloisNs1668 𝔫 (sym (Z.pr p.2.1)) := fun p hp => ⟨(Z.matrix_linear_eq_lem_6810 p hp).2, hn.sp, fun A hA =>
    hn.normal _ ⟨p, hp, rfl⟩ _ (Submodule.subset_span ⟨A, hA, rfl⟩)⟩
  have h_le_hyp_1882 : ∀ p ∈ S, ∀ q ∈ S, sym (Z.pr q.2.1) ∈ MatrixLinearNs2372.submoduleAbsDef 𝔫 (sym (Z.pr p.2.1)) := fun p hp q hq =>
    ⟨(Z.matrix_linear_eq_lem_6810 q hq).2, hn.diff _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩⟩
  have hc : ∀ p ∈ S, MatrixLinearNs1262 Z p.2.1 ∈ absDef_574 g r ∧ tau_2 (MatrixLinearNs1262 Z p.2.1) = sym (Z.pr p.2.1) ∧ polynomial_rings_eq_lem_2610 (MatrixLinearNs1262 Z p.2.1) = Z.v p.2.1 ∧
      matrixLinearDef_1370 (MatrixLinearNs1262 Z p.2.1) = matrixMatrixDef_14 (Z.s₁ p.2.1) + I • matrixMatrixDef_14 (Z.s₂ p.2.1) := fun p hp => by
    obtain ⟨a, b, c, d, -⟩ := (h_step_hyp_48392 g r).2.1 _ (Z.matrix_linear_eq_lem_6810 p hp).2 (Z.v p.2.1) _ (matrix_linear_prop_lem_1222 Z hp)
    exact ⟨a, b, c, d⟩
  have h_step_hyp_32212 : ∀ p ∈ S, OptimalSubvarieties.ArtinGaloisNs1668 (mk false 𝔫 B L) (MatrixLinearNs1262 Z p.2.1) := fun p hp => by
    rw [((matrix_linear_eq_lem_10760 g r _ (hc p hp).1).2.1 𝔫 B L IsConvexMeasureExistsPred82.det_eq_lem_342).2, (hc p hp).2.1, (hc p hp).2.2.1]
    exact ⟨h_mem_hyp_1298 p hp, IsConvexMeasureExistsPred82.matrix_linear_prop_lem_2132 p hp⟩
  have hww : IsConvexMeasureLtPred g r ∈ (mk false 𝔫 B L).normalizer := by
    rw [LieSubalgebra.mem_normalizer_iff]
    intro A hA
    obtain ⟨c, hc0, a, ha, x, hx, T, hT, rfl⟩ := (artin_galois_eq_lem_782 A).1 hA
    rw [hc0 rfl, Ring.lie_def, IsConvexMeasureLtPred, ((h_step_hyp_15224 g r).1 ℚ 1 0 0 0 a 0 x 0 T).2.2.2.2 (by simp [PolynomialRingsNs660]) (IsConvexMeasureExistsPred82.det_eq_lem_342.1 a ha), artin_galois_eq_lem_782]
    refine ⟨0, fun _ => rfl, _, ?_, _, ?_, _, ?_, rfl⟩
    · simp
    · simpa using hx
    · simpa [matrixLinearDef_962] using L.smul_mem 2 hT
  have hws : ∀ p ∈ S, ∀ q ∈ S, MatrixLinearNs1262 Z q.2.1 ∈ OptimalSubvarieties.submoduleAbsDef (mk false 𝔫 B L) (MatrixLinearNs1262 Z p.2.1) := fun p hp q hq => by
    rw [(((matrix_linear_eq_lem_10760 g r _ (hc p hp).1).2.2.1 _ (h_step_hyp_32212 p hp).2.1 hww).2.2.2 (h_step_hyp_32212 p hp)).2.1, e0, e1, e2]
    obtain ⟨a1, a2, a3, polynomial_rings_le_lem_1128⟩ := hc q hq
    obtain ⟨-, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690⟩ := hc p hp
    obtain ⟨d1, d2, d3⟩ := IsConvexMeasureExistsPred82.abelian_heights_lt_lem_46 q hq p hp
    refine ⟨a1, by rw [a2, polynomial_rings_eq_lem_4406]; exact h_le_hyp_1882 p hp q hq, by rw [a3, polynomial_rings_eq_lem_3516]; exact d1, ?_⟩
    rw [polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690]
    convert Submodule.add_mem _ (matrix_linear_iff_of_submodule_matrix_lem d2) (Submodule.smul_mem _ I (matrix_linear_iff_of_submodule_matrix_lem d3)) using 1
    ext i j
    simp [matrixMatrixDef_14]
    ring
  obtain ⟨h_step_hyp_35818, combinatoricsGraphDef_90⟩ := abs_eq_lem_542 _ d e h S Γ hM.polynomial_rings_iff_lem_290 hM.conn g Z.toConvexMeasureNs2114 𝔫 hn
  refine ⟨𝔩, 𝔫, ?_, fun A hA => ?_, ⟨v, s, B, L, hs, IsConvexMeasureExistsPred82.det_eq_lem_342, h_mem_hyp_1386⟩, h_step_hyp_35818, fun γ hγ => ⟨hM.prop_fld_1120 γ hγ, ?_, fun A => ?_⟩,
    fun 𝔪 hm => hn.least 𝔪 ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨linear_recurrence_eq_lem_486, -, linear_recurrence_eq_lem_320, -⟩ := ((h_step_hyp_43216 g r α hα).2.2.2 _ _ h_mem_hyp_1386).2.2 _ (hc p hp).1
    rw [← matrix_linear_exists_lem_288 p hp] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_320
    refine ⟨linear_recurrence_eq_lem_486 (h_step_hyp_32212 p hp), ?_, ?_, ?_⟩
    · rintro _ ⟨q, hq, rfl⟩
      exact linear_recurrence_eq_lem_320 ▸ ⟨_, hws p hp q hq, (matrix_linear_exists_lem_288 q hq).symm⟩
    · rw [hτ p hp]
      exact ⟨h_mem_hyp_1298 p hp, fun 𝔪 hm => matrix_linear_eq_zero_lem_1696 _ d e h S Γ hM.polynomial_rings_iff_lem_290 hM.conn g Z.toConvexMeasureNs2114 𝔫 hn p hp 𝔪
        (by rw [sum_eq_lem_2214] at hm; exact hm)⟩
    · rintro _ ⟨q, hq, rfl⟩
      rw [hτ p hp, hτ q hq]
      exact h_le_hyp_1882 p hp q hq
  · have h1 : α * α⁻¹ = 1 := mul_nonsing_inv _ hu
    have h2 : α⁻¹ * α = 1 := nonsing_inv_mul _ hu
    have hk : ∀ Y : AbelianHeightsNs14 (g + r) ℚ, α * (α⁻¹ * Y * α) * α⁻¹ = Y := fun Y => by
      simp only [← Matrix.mul_assoc, h1, Matrix.one_mul]
      rw [Matrix.mul_assoc, h1, Matrix.mul_one]
    obtain ⟨c, hc0, a, ha, x, hx, T, hT, h_ne_zero_hyp_1368⟩ := (artin_galois_eq_lem_782 _).1 ((h_mem_hyp_1386 (α⁻¹ * A * α)).2 (by rwa [hk]))
    rw [hc0 rfl] at h_ne_zero_hyp_1368
    obtain ⟨s', t, hst⟩ := span g r Γ Z.π Z.b Z.c B L IsConvexMeasureExistsPred82.complex_analytic_eq_lem_166 a (IsConvexMeasureExistsPred82.det_eq_lem_342.1 a ha)
      ((matrix_linear_le_lem_1930 _ d e h S Γ hM.polynomial_rings_iff_lem_290 hM.conn g Z.toConvexMeasureNs2114).2 𝔫 hn a ha) x hx T hT
    refine ⟨s'.card, fun j => t (s'.equivFin.symm j), fun j => (s'.equivFin.symm j).1.1,
      fun j => (s'.equivFin.symm j).1.2, fun Y hY => ?_⟩
    have h3 := congrArg (fun W => α * W * α⁻¹) (hst _ (matrix_linear_prop_lem_692 (h_step_hyp_43216 g r α hα).1 hα h2 hY))
    have h4 : ∀ γ : Γ, combinatorics_graph_eq_lem_20 (complexAnalyticDef_30 ℚ (Z.π γ)) (Z.b γ) (Z.c γ) = α⁻¹ * combinatoricsGraphDef_32 γ.1.1 * α := fun γ => by
      rw [Matrix.mul_assoc, h_mem_hyp_3096, ← Matrix.mul_assoc, h2, Matrix.one_mul]
    have h5 : ∀ P Q : AbelianHeightsNs14 (g + r) ℚ, α⁻¹ * P * α * (α⁻¹ * Q * α) = α⁻¹ * (P * Q) * α := fun P Q => by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc α, h1, Matrix.one_mul]
    have core_arithmetic_eq_lem_23628 : ∀ γ : Γ, (α⁻¹ * combinatoricsGraphDef_32 γ.1.1 * α)⁻¹ = α⁻¹ * combinatoricsGraphDef_32 γ.1⁻¹.1 * α := fun γ =>
      Matrix.inv_eq_right_inv (by rw [h5, matrix_linear_eq_lem_10774, Matrix.mul_one, h2])
    simp only [← h_ne_zero_hyp_1368, h4, core_arithmetic_eq_lem_23628, h5, Matrix.mul_sub, Matrix.sub_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul,
      Matrix.smul_mul, hk] at h3
    rw [h3, ← Finset.sum_coe_sort, ← s'.equivFin.symm.sum_comp]
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨_, hM.polynomial_rings_iff_lem_290.schemes_curves_eq_lem_248 _ hγ p hp, ((complex_analytic_mem_lem_50 _ _).2 _ ((hM.polynomial_rings_iff_lem_290.mem p hp).2 _ hγ)).2.1⟩
  · have h1 : artin_galois_mem_lem_1100 γ.1 = (Z.π ⟨γ, hγ⟩).1 := by
      rw [show Z.π = X.π from congrArg ConvexMeasureNs2114.π hper]; exact (hX2 ⟨γ, hγ⟩).1.symm
    rw [h1, matrix_mem_lem_264]
    refine ⟨combinatoricsGraphDef_90 ⟨γ, hγ⟩ A, fun hA => ?_⟩
    have h2 := combinatoricsGraphDef_90 (⟨γ, hγ⟩ : Γ)⁻¹ _ hA
    have h3 := matrix_linear_eq_lem_10774 (Z.π ⟨γ, hγ⟩)⁻¹
    rw [inv_inv] at h3
    rw [map_inv, complexAnalyticDef_136, inv_inv] at h2
    change combinatoricsGraphDef_32 _ * _ * combinatoricsGraphDef_32 _ ∈ 𝔫 at h2
    rwa [← Matrix.mul_assoc, ← Matrix.mul_assoc, h3, Matrix.one_mul, Matrix.mul_assoc, h3, Matrix.mul_one] at h2
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    have := hm _ ⟨q, hq, rfl⟩ _ ⟨p, hp, rfl⟩
    rwa [hτ p hp, hτ q hq] at this

end OptimalSubvarieties.MatrixLinearNs1428
