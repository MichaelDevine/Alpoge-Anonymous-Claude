import Proofs.MatrixLinear.PolynomialRingsNs58MatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.PolynomialRingsNs58
open Matrix Complex MatrixLinearNs2372
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r n : ℕ}

namespace U
def IsSubmoduleAbsSubmoduleExistsPred8 (𝔥 : Lie g) (B : Submodule ℚ (artinGaloisDef_1040 g → ℚ)) (L : Submodule ℚ (Fin n → ℚ)) : Set (ArtinGaloisNs1088 (g + (n + 1))) :=
  {T | ∃ τ ∈ IsAbsExistsPred6 𝔥, ∃ v ∈ submoduleDef_192 ℝ (B : Set (artinGaloisDef_1040 g → ℚ)), ∃ w ∈ submoduleDef_192 ℂ (L : Set (Fin n → ℚ)), ∃ a,
    T = IsConvexMeasureExistsPred2 τ (IsNormLePred22 n v) (matrix_linear_le_lem_12 a w)}
def MatrixLinearNs2108 (𝔥 : Lie g) (B : Submodule ℚ (artinGaloisDef_1040 g → ℚ)) (v₀ : artinGaloisDef_1040 g → ℚ) (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ) :
    Set (ArtinGaloisNs1088 (g + (n + 1))) :=
  {T | ∃ τ ∈ IsAbsExistsPred6 𝔥, ∃ v ∈ submoduleDef_192 ℝ (B : Set (artinGaloisDef_1040 g → ℚ)), ∃ w ∈ submoduleDef_192 ℂ (L : Set (Fin n → ℚ)), ∃ a,
    T = IsConvexMeasureExistsPred2 τ (IsNormLePred22 n fun i => (v₀ i : ℝ) + v i) (matrix_linear_le_lem_12 a fun j => (w₀ j : ℂ) + w j)}
abbrev PolynomialRingsNs526 (𝔥 : Lie g) (B : Submodule ℚ (artinGaloisDef_1040 g → ℚ)) (L : Submodule ℚ (Fin n → ℚ)) : Lie (g + (n + 1)) :=
  mk true 𝔥 (B.map (matrixDef_468 ℚ (artinGaloisDef_1040 g) n)) (ArtinGaloisNs1516 L)
theorem matrix_linear_iff_lem_696 {𝔪 : Lie (g + r)} {T₀ : ArtinGaloisNs1088 (g + r)} (h : ConvexMeasureNs1540 𝔪 T₀) (T : ArtinGaloisNs1088 (g + r)) : T ∈ submoduleAbsDef 𝔪 T₀ ↔ ConvexMeasureNs1540 𝔪 T :=
  ⟨fun a => ⟨a.1, h.2.1, by simpa using add_mem a.2 h.2.2⟩, fun a => ⟨a.1, sub_mem a.2.2 h.2.2⟩⟩
theorem core_arithmetic_mem_lem_390 (l1 : coefficientNorm) {𝔥 : Lie g} {τ : ArtinGaloisNs1088 g} : τ ∈ IsAbsExistsPred6 𝔥 ↔ τ ∈ absDef_314 g ∧ artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔥 :=
  and_congr_right fun h => ⟨fun ⟨J, a, b⟩ => ((((l1 g).1 τ h).2.2.2.2 J).1 b) ▸ a,
    fun a => ⟨_, a, (((l1 g).1 τ h).2.2.2.2 _).2 rfl⟩⟩
theorem matrix_linear_subset_lem_92 {𝔥 : Lie g} {B v₀ L w₀} : matrix_linear_eq_lem_14106 (n := n) 𝔥 B v₀ L w₀ ⊆ convex_measure_eq_lem g n := by
  rintro p ⟨a, -, w, -, e⟩
  exact ⟨a.1, fun j => by rw [e]; exact exp_ne_zero _⟩

structure PolynomialRingsNs2228 : Prop where
  H : MatrixLinearNs44
  l1 : coefficientNorm
  core_arithmetic_le_lem_2090 : ConvexMeasureNs386
  val_fld_5530 : ArtinGaloisNs2432
  complex_analytic_eq_lem_634 : PolynomialRingsNs2336
  val_fld_5106 : IsMatrixLinearIffPred6
  val_fld_2816 : IsMatrixLinearMemPred62
  val_fld_4138 : IsMatrixLinearIffPred74
  val_fld_5732 : IsMatrixLinearExistsPred552
  val_fld_5118 : AnalyticStruct
  mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172
namespace PolynomialRingsNs2228
variable (Y : PolynomialRingsNs2228)
include Y
theorem polynomialRingsDef_1072 (b : MatrixLinearNs2262 g r ℚ) {c : MatrixLinearNs1734 r ℚ} (h : c.IsSymm) : IsMatrixLinearMemPred2 (combinatorics_graph_eq_lem_20 1 b c) :=
  (((Y.H.log_sum_prod_exists_lem g r).1 ℚ).1 _).2 ⟨1, one_mem _, b, c, h, rfl⟩
theorem matrix_linear_eq_lem_11750 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (v : MatrixLinearNs2262 g r ℝ) {s : ArtinGaloisNs1088 r} (hs : s.IsSymm) (b : MatrixLinearNs2262 g r ℚ) {c : MatrixLinearNs1734 r ℚ}
    (h : c.IsSymm) : artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 b c) (IsConvexMeasureExistsPred2 τ v s) = IsConvexMeasureExistsPred2 τ (v + submoduleMatrixMatrixDef_2 b) (s + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) v)) ∧
      (s + matrixMatrixDef_14 (submoduleMatrixMatrixDef_2 c + (2 : ℝ)⁻¹ • matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) v)).IsSymm := by
  have e : toR (1 : AbelianHeightsNs14 g ℚ) = 1 := Matrix.map_one _ Rat.cast_zero Rat.cast_one
  have a := ((Y.H.abelian_heights_eq_lem_2914 g r).2.1 τ hτ v s hs).2.2.2.2 1 (one_mem _) b c h
  have b' := Y.H.matrix_exists_lem_92 1 b h v
  rw [mvpolyPolyDef_12] at b'
  rw [e, Matrix.one_mul] at a b'
  rw [((Y.H.sqrtNormIntegralDef g).2.2.1 τ).1] at a
  exact ⟨a, hs.add (matrix_eq_zero_lem_192 b')⟩
theorem trans {α : AbelianHeightsNs14 (g + r) ℚ} (p : IsMatrixLinearMemPred2 α) {𝔲 : Sub r} {𝔩 : Lie (g + r)} {T} (a : ConvexMeasureNs1540 𝔩 T) (u : subsetEqualIndicator g 𝔲 ≤ 𝔩) :
    ∃ h_step_hyp_27536, ConvexMeasureNs1540 h_step_hyp_27536 (artinGaloisDef_1512 α T) ∧ subsetEqualIndicator g 𝔲 ≤ h_step_hyp_27536 ∧ artinGaloisDef_1512 α '' submoduleAbsDef 𝔩 T = submoduleAbsDef h_step_hyp_27536 (artinGaloisDef_1512 α T) ∧ finrankDef_12 h_step_hyp_27536 (artinGaloisDef_1512 α T) = finrankDef_12 𝔩 T := by
  obtain ⟨h_step_hyp_27536, j⟩ := (Y.complex_analytic_eq_lem_634 _ _ p.1).1 𝔩
  obtain ⟨-, x, y, z⟩ := ((Y.val_fld_2816 g r _ p).2.2.2 𝔩 h_step_hyp_27536 j).2.2 T a.1
  refine ⟨h_step_hyp_27536, x a, fun A hA => ?_, y, z⟩
  have d := SymplecticGroup.symplectic_det p.1
  have e : α * (α⁻¹ * A * α) * α⁻¹ = A := by
    rw [Matrix.mul_assoc α⁻¹, Matrix.mul_nonsing_inv_cancel_left _ _ d, Matrix.mul_nonsing_inv_cancel_right _ _ d]
  have k := (j _).1 (u (((Y.val_fld_2816 g r _ p).2.1 𝔲 (α⁻¹ * A * α)).2 (by rw [e]; exact hA)))
  rwa [e] at k
theorem convex_measure_eq_lem_1886 {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (v : artinGaloisDef_1040 g → ℝ) (v₀ : artinGaloisDef_1040 g → ℚ) (a₀ : ℚ) (w₀ : Fin n → ℚ) : ∃ t : ℂ, ∀ a w,
    artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 (IsNormLePred22 n v₀) (matrix_linear_le_lem_12 a₀ w₀)) (IsConvexMeasureExistsPred2 τ (IsNormLePred22 n v) (matrix_linear_le_lem_12 a w)) =
      IsConvexMeasureExistsPred2 τ (IsNormLePred22 n fun i => (v₀ i : ℝ) + v i) (matrix_linear_le_lem_12 (a + t) fun j => (w₀ j : ℂ) + w j) := by
  obtain ⟨t, ht⟩ := matrix_exists_lem_164 (n := n) (fun i => (v₀ i : ℝ)) v
  have e1 : submoduleMatrixMatrixDef_2 (IsNormLePred22 n v₀) = IsNormLePred22 n fun i => (v₀ i : ℝ) := matrix_linear_eq_lem_8064 _ Rat.cast_zero v₀
  have e2 : submoduleMatrixMatrixDef_2 (matrix_linear_le_lem_12 a₀ w₀) = matrix_linear_le_lem_12 (a₀ : ℝ) fun j => (w₀ j : ℝ) := polynomial_rings_eq_lem_6472 (Rat.castHom ℝ) a₀ w₀
  have matrix_linear_eq_lem_9940 : ∀ (a : ℝ) (w : Fin n → ℝ), matrixMatrixDef_14 (matrix_linear_le_lem_12 a w) = matrix_linear_le_lem_12 (a : ℂ) fun j => (w j : ℂ) := polynomial_rings_eq_lem_6472 ofRealHom
  refine ⟨(((a₀ : ℝ) + 2⁻¹ * t : ℝ) : ℂ), fun a w => ?_⟩
  rw [(Y.matrix_linear_eq_lem_11750 hτ _ (matrix_linear_eq_lem_8424 a w) _ (matrix_linear_eq_lem_8424 a₀ w₀)).1, e1, e2, ht, convex_measure_eq_lem_3852, integral_lt_lem_6, matrix_linear_eq_lem_9940, integral_lt_lem_6, ← matrix_linear_eq_zero_lem_1446]
  congr 2
  · exact add_comm _ _
  · funext j
    simp [add_comm]
theorem move (𝔥 : Lie g) (B) (v₀ : artinGaloisDef_1040 g → ℚ) (L) (a₀ : ℚ) (w₀ : Fin n → ℚ) :
    artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 (IsNormLePred22 n v₀) (matrix_linear_le_lem_12 a₀ w₀)) '' IsSubmoduleAbsSubmoduleExistsPred8 𝔥 B L = MatrixLinearNs2108 𝔥 B v₀ L w₀ := by
  ext T
  constructor
  · rintro ⟨_, ⟨τ, hτ, v, core_arithmetic_eq_lem_15176, w, hw, a, rfl⟩, rfl⟩
    obtain ⟨t, ht⟩ := Y.convex_measure_eq_lem_1886 hτ.1 v v₀ a₀ w₀
    exact ⟨τ, hτ, v, core_arithmetic_eq_lem_15176, w, hw, _, ht a w⟩
  · rintro ⟨τ, hτ, v, core_arithmetic_eq_lem_15176, w, hw, a, rfl⟩
    obtain ⟨t, ht⟩ := Y.convex_measure_eq_lem_1886 hτ.1 v v₀ a₀ w₀
    exact ⟨_, ⟨τ, hτ, v, core_arithmetic_eq_lem_15176, w, hw, a - t, rfl⟩, by rw [ht, sub_add_cancel]⟩
theorem matrix_linear_iff_lem_1160 {𝔥 : Lie g} {B L} (t : CoreArithmeticNs1322 (r := r) 𝔥 B L) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (v : MatrixLinearNs2262 g r ℝ) {s : ArtinGaloisNs1088 r}
    (hs : s.IsSymm) : ConvexMeasureNs1540 (OptimalSubvarieties.mk true 𝔥 B L) (IsConvexMeasureExistsPred2 τ v s) ↔ τ ∈ IsAbsExistsPred6 𝔥 ∧ v ∈ submoduleMatrixSubmoduleDef ℝ B ∧ s ∈ submoduleMatrixSubmoduleDef ℂ L := by
  rw [((Y.val_fld_4138 g r _ (Y.H.convex_measure_mem_lem_12 hτ v hs)).2.1 𝔥 B L t).1, Y.H.matrix_linear_mem_lem_1160 hτ v hs, Y.H.matrix_linear_eq_lem_10856 hτ v hs, Y.H.matrix_linear_eq_lem_4888 hτ v hs,
    core_arithmetic_mem_lem_390 Y.l1]
  exact and_congr_left' ⟨fun a => ⟨a.1, a.2.2⟩, fun a => ⟨a.1, t.1, a.2⟩⟩
theorem matrix_linear_iff_of_submodule_lem_18 {𝔥 : Lie g} {B : Submodule ℚ (artinGaloisDef_1040 g → ℚ)} {L : Submodule ℚ (Fin n → ℚ)}
    (t : CoreArithmeticNs1322 𝔥 (B.map (matrixDef_468 ℚ (artinGaloisDef_1040 g) n)) (ArtinGaloisNs1516 L)) (T) : ConvexMeasureNs1540 (PolynomialRingsNs526 𝔥 B L) T ↔ T ∈ IsSubmoduleAbsSubmoduleExistsPred8 𝔥 B L := by
  constructor
  · intro a
    obtain ⟨τ, hτ, v, s, hs, rfl⟩ := Y.H.rep a.1
    obtain ⟨x, y, z⟩ := (Y.matrix_linear_iff_lem_1160 t hτ v hs).1 a
    obtain ⟨v', core_arithmetic_eq_lem_15176, rfl⟩ := matrix_linear_iff_of_submodule_lem_36.1 y
    obtain ⟨w, hw, a', rfl⟩ := matrix_linear_iff_of_submodule_lem_50.1 z
    exact ⟨τ, x, v', core_arithmetic_eq_lem_15176, w, hw, a', rfl⟩
  · rintro ⟨τ, hτ, v, core_arithmetic_eq_lem_15176, w, hw, a, rfl⟩
    exact (Y.matrix_linear_iff_lem_1160 t hτ.1 _ (matrix_linear_eq_lem_8424 a w)).2 ⟨hτ, matrix_linear_iff_of_submodule_lem_36.2 ⟨v, core_arithmetic_eq_lem_15176, rfl⟩, matrix_linear_iff_of_submodule_lem_50.2 ⟨w, hw, a, rfl⟩⟩
theorem polynomial_rings_eq_lem_4332 {𝔥 : Lie g} (h : IsMatrixMatrixEqZeroPred2 𝔥) {B : Submodule ℚ (artinGaloisDef_1040 g → ℚ)} (hB : ∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) (v₀)
    (L : Submodule ℚ (Fin n → ℚ)) (w₀) {τ} (hτ : τ ∈ IsAbsExistsPred6 𝔥) : ∃ 𝔪 T, ConvexMeasureNs1540 𝔪 T ∧ subsetEqualIndicator g (submoduleDef_44 n) ≤ 𝔪 ∧
    submoduleAbsDef 𝔪 T = MatrixLinearNs2108 𝔥 B v₀ L w₀ ∧ 2 * finrankDef_12 𝔪 T = 2 * MatrixLinearNs2372.finrankDef_12 𝔥 τ + Module.finrank ℚ (B.map (matrixDef_468 ℚ (artinGaloisDef_1040 g) n)) +
      2 * Module.finrank ℚ (ArtinGaloisNs1516 L) := by
  have t := det_eq_lem_342 h hB L
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844⟩ := (Y.H.m1 g (n + 1)).2.2.2 true _ _ _ t
  have a := (Y.matrix_linear_iff_of_submodule_lem_18 t _).2 ⟨τ, hτ, 0, zero_mem _, 0, zero_mem _, 0, rfl⟩
  obtain ⟨𝔪, x, y, z, d⟩ := Y.trans (Y.polynomialRingsDef_1072 (IsNormLePred22 n v₀) (matrix_linear_eq_lem_8424 0 w₀)) (𝔲 := submoduleDef_44 n) a fun A hA => by
    obtain ⟨S, hS, rfl⟩ := ((Y.H.m1 g (n + 1)).2.2.1 _ A).1 hA
    exact (linear_recurrence_eq_lem_486 _).2 ⟨0, fun _ => rfl, 0, zero_mem _, 0, zero_mem _, S, Submodule.mem_sup_left hS, rfl⟩
  refine ⟨𝔪, _, x, y, ?_, ?_⟩
  · rw [← z, ← Y.move 𝔥 B v₀ L 0 w₀]
    exact congrArg _ (Set.ext fun T => (matrix_linear_iff_lem_696 a T).trans (Y.matrix_linear_iff_of_submodule_lem_18 t T))
  · have := (((Y.val_fld_4138 g (n + 1) _ a.1).2.2.1 _ a.2.1 (LieSubalgebra.le_normalizer _ ((linear_recurrence_eq_lem_486 _).2
      ⟨1, fun e => absurd e (by decide), 0, zero_mem _, 0, zero_mem _, 0, zero_mem _, rfl⟩))).2.2.2
      (((Y.val_fld_5106 g (n + 1)).2.2 _ a.1).2.2.1 _ a).1).2.2
    rw [linear_recurrence_eq_lem_500, linear_recurrence_eq_lem_320, linear_recurrence_eq_lem_844, Y.H.matrix_linear_mem_lem_1160 hτ.1 _ (matrix_linear_eq_lem_8424 0 0)] at this
    rw [d]
    exact this
theorem matrix_linear_eq_lem_11192 (M : ℕ) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (x : artinGaloisDef_1040 g → ℝ) (u : Fin n → ℂ) :
    co M (sumDef_8 (τ, convex_measure_exists_lem_240 τ x, fun j => complexAnalyticDef_42 (u j))) = co M (IsConvexMeasureExistsPred2 τ (IsNormLePred22 n x) (matrix_linear_le_lem_12 (matrixLinearDef_44 τ x) u)) := by
  obtain ⟨k, hk⟩ := matrix_linear_ne_zero_lem_372 u
  rw [matrix_linear_eq_lem_1898, hk, matrix_lt_lem_24, add_right_comm, integral_lt_lem_6 0 _ u, zero_add, add_zero]
  have s1 := matrix_linear_eq_lem_8424 (matrixLinearDef_44 τ x) u
  have s2 := s1.add (matrix_linear_eq_lem_8424 0 fun j => (k j : ℂ))
  funext o
  rw [(((Y.mvpoly_poly_eq_lem_1986 g _).1 _ (Y.H.convex_measure_mem_lem_12 hτ _ s1)).2.2.2 M o).1, (((Y.mvpoly_poly_eq_lem_1986 g _).1 _ (Y.H.convex_measure_mem_lem_12 hτ _ s2)).2.2.2 M o).1,
    Y.H.matrix_linear_mem_lem_1160 hτ _ s1, Y.H.matrix_linear_mem_lem_1160 hτ _ s2, Y.H.matrix_linear_eq_lem_10856 hτ _ s1, Y.H.matrix_linear_eq_lem_10856 hτ _ s2, Y.H.matrix_linear_eq_lem_4888 hτ _ s1, Y.H.matrix_linear_eq_lem_4888 hτ _ s2, artin_galois_ne_zero_lem_124]
variable {M : ℕ} {𝒯 : Finset (Finset (MatrixLinearNs1568 g M))}
theorem polynomial_rings_ne_zero_lem_164 (D : TensorLiouvilleNs16 g (n + 1) M (submoduleDef_44 n)) {τ : ArtinGaloisNs1088 g} (hτ : τ ∈ absDef_314 g) (x : artinGaloisDef_1040 g → ℝ) (u : Fin n → ℂ) {T}
    (hT : T ∈ absDef_574 g (n + 1)) : ConvexMeasureNs1122 (D.θ (sumDef_8 (τ, convex_measure_exists_lem_240 τ x, fun j => complexAnalyticDef_42 (u j)))) (D.θ T) ↔
      ∃ γ ∈ artin_galois_eq_lem_4852 g (n + 1) M, ∃ a, T = arithmeticAction γ.1 (IsConvexMeasureExistsPred2 τ (IsNormLePred22 n x) (matrix_linear_le_lem_12 a u)) := by
  have s1 := matrix_linear_eq_lem_8424 (matrixLinearDef_44 τ x) u
  have m := Y.H.convex_measure_mem_lem_12 hτ (IsNormLePred22 n x) s1
  have k : ∀ t : ℂ, IsConvexMeasureExistsPred2 τ (IsNormLePred22 n x) (matrix_linear_le_lem_12 (matrixLinearDef_44 τ x) u) + IsMatrixCoeffMatrixEqZeroPred g (t • single 0 0 1) = IsConvexMeasureExistsPred2 τ (IsNormLePred22 n x) (matrix_linear_le_lem_12 (matrixLinearDef_44 τ x + t) u) :=
    fun t => by rw [← Y.H.convex_measure_eq_lem_7214 hτ _ s1, matrix_lt_lem_24, integral_lt_lem_6, add_zero]
  rw [TensorLiouvilleNs16.θ, TensorLiouvilleNs16.θ, Y.matrix_linear_eq_lem_11192 M hτ, D.sep _ m T hT, (((Y.val_fld_5106 g _).2.2 _ m).2.2.2.2.2 _ D.symm).2.2.2, submodule_matrix_lt_lem]
  refine exists_congr fun γ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨_, h, rfl⟩, e⟩
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 h
    exact ⟨_, by rw [e, k]⟩
  · rintro ⟨a, e⟩
    exact ⟨_, ⟨_, Submodule.mem_span_singleton.2 ⟨a - matrixLinearDef_44 τ x, rfl⟩, by rw [k, add_sub_cancel]⟩, e⟩
theorem linear_recurrence_eq_lem_154 (coreArithmeticDef_2492 : DetStruct g (n + 1) M 𝒯) (D : TensorLiouvilleNs16 g (n + 1) M (submoduleDef_44 n)) (𝔥 : Lie g) (B v₀ L w₀) :
    up (absDef_574 g (n + 1)) D.θ sumDef_8 (matrix_linear_eq_lem_14106 𝔥 B v₀ L w₀) = abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g (n + 1) M) (MatrixLinearNs2108 𝔥 B v₀ L w₀) := by
  ext T
  constructor
  · rintro ⟨hT, ⟨τ, z, y⟩, ⟨hτ, ⟨v, core_arithmetic_eq_lem_15176, e⟩, w, hw, e'⟩, p⟩
    obtain rfl : z = convex_measure_exists_lem_240 τ fun i => (v₀ i : ℝ) + v i := e
    obtain rfl : y = fun j => complexAnalyticDef_42 ((w₀ j : ℂ) + w j) := e'
    obtain ⟨γ, hγ, a, e⟩ := (Y.polynomial_rings_ne_zero_lem_164 D (τ := τ) hτ.1 (fun i => (v₀ i : ℝ) + v i) (fun j => (w₀ j : ℂ) + w j) hT).1 p
    exact ⟨γ, hγ, _, ⟨τ, hτ, v, core_arithmetic_eq_lem_15176, w, hw, a, rfl⟩, e⟩
  · rintro ⟨γ, hγ, _, ⟨τ, hτ, v, core_arithmetic_eq_lem_15176, w, hw, a, rfl⟩, rfl⟩
    have hT := Y.H.mvpoly_poly_val_exists_lem_10 ((coreArithmeticDef_2492.mem γ).1 hγ).1 (Y.H.convex_measure_mem_lem_12 hτ.1 (IsNormLePred22 n fun i => (v₀ i : ℝ) + v i)
      (matrix_linear_eq_lem_8424 a fun j => (w₀ j : ℂ) + w j))
    exact ⟨hT, (τ, convex_measure_exists_lem_240 τ fun i => (v₀ i : ℝ) + v i, fun j => complexAnalyticDef_42 ((w₀ j : ℂ) + w j)), ⟨hτ, ⟨v, core_arithmetic_eq_lem_15176, rfl⟩, w, hw, rfl⟩,
      (Y.polynomial_rings_ne_zero_lem_164 D hτ.1 (fun i => (v₀ i : ℝ) + v i) (fun j => (w₀ j : ℂ) + w j) hT).2 ⟨γ, hγ, a, rfl⟩⟩
theorem abs_le_lem_22 {𝔰 : Lie g} (h : IsAbsExistsPred6 𝔰 = absDef_314 g) : convex_measure_eq_lem g n = matrix_linear_eq_lem_14106 𝔰 ⊤ 0 ⊤ 0 := by
  refine le_antisymm ?_ matrix_linear_subset_lem_92
  rintro ⟨τ, z, y⟩ ⟨hτ, hy⟩
  have t : tau_2 (sumDef_8 (n := 0) (τ, z, 0)) = τ := by ext i j; simp [tau_2, sumDef_8]
  have m : sumDef_8 (n := 0) (τ, z, 0) ∈ absDef_574 g (0 + 1) :=
    ⟨(Matrix.IsSymm.fromBlocks hτ.1 rfl (isSymm_diagonal _)).submatrix _, by
      have : tau_2 (sumDef_8 (n := 0) (τ, z, 0)) ∈ absDef_314 g := by rw [t]; exact hτ
      exact this⟩
  have e := ((Y.H.abelian_heights_eq_lem_2914 g _).1 _ m).1
  rw [t] at e
  generalize polynomial_rings_eq_lem_2610 (sumDef_8 (n := 0) (τ, z, 0)) = v at e
  refine ⟨h.ge hτ, ⟨fun i => v i 0, submodule_mem_lem_2 _, funext fun i => ?_⟩, fun j => log (y j) / (2 * Real.pi * I), submodule_mem_lem_2 _,
    funext fun j => ?_⟩
  · have := congrFun (congrFun e (Fin.castAdd _ i)) (Fin.natAdd g 0)
    simp only [IsConvexMeasureExistsPred2, sumDef_8, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
      fromBlocks_apply₁₂] at this
    simp only [Pi.zero_apply, Rat.cast_zero, zero_add]
    exact this.symm
  · simp only [Pi.zero_apply, Rat.cast_zero, zero_add, complexAnalyticDef_42]
    rw [mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log (hy j)]
theorem matrix_linear_eq_lem_14052 (coreArithmeticDef_2492 : DetStruct g r M 𝒯) {γ : IsMultiplicativeSpectrumPoint (g + r)} (hγ : γ ∈ artin_galois_eq_lem_4852 g r M) {X : Set (ArtinGaloisNs1088 (g + r))} (hX : X ⊆ absDef_574 g r) :
    abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (arithmeticAction γ.1 '' X) = abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) X := by
  have p := fun δ (h : δ ∈ artin_galois_eq_lem_4852 g r M) => ((coreArithmeticDef_2492.mem δ).1 h).1
  ext T
  constructor
  · rintro ⟨δ, hδ, _, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨δ * γ, mul_mem hδ hγ, x, hx, (Y.H.linear_recurrence_eq_lem_954 (p _ hγ) (p _ hδ) (hX hx)).symm⟩
  · rintro ⟨δ, hδ, x, hx, rfl⟩
    have k := mul_mem hδ (inv_mem hγ)
    refine ⟨_, k, _, ⟨x, hx, rfl⟩, ?_⟩
    rw [← Y.H.linear_recurrence_eq_lem_954 (p _ hγ) (p _ k) (hX hx), inv_mul_cancel_right]
theorem matrix_linear_exists_lem_542 {γ : IsMultiplicativeSpectrumPoint (g + r)} (p : MatrixLinearNs1276 γ) {𝔲 : Sub r} {𝔩 : Lie (g + r)} {T} (a : ConvexMeasureNs1540 𝔩 T) (u : subsetEqualIndicator g 𝔲 ≤ 𝔩) :
    ∃ h_step_hyp_27536 T', ConvexMeasureNs1540 h_step_hyp_27536 T' ∧ subsetEqualIndicator g 𝔲 ≤ h_step_hyp_27536 ∧ arithmeticAction γ.1 '' submoduleAbsDef 𝔩 T = submoduleAbsDef h_step_hyp_27536 T' := by
  obtain ⟨h_step_hyp_27536, x, y, z, -⟩ := Y.trans ((Y.H.log_sum_prod_exists_lem g r).2.2.1 γ p).1 a u
  rw [show arithmeticAction γ.1 = artinGaloisDef_1512 (combinatoricsGraphDef_32 γ.1) from funext (matrix_linear_eq_lem_6006 _)]
  exact ⟨h_step_hyp_27536, _, x, y, z⟩
theorem matrix_linear_mem_lem_2820 (coreArithmeticDef_2492 : DetStruct g r M 𝒯) {𝔲 : Sub r} {𝔩 𝔪 : Lie (g + r)} {T T₀} (a : ConvexMeasureNs1540 𝔩 T) (u : subsetEqualIndicator g 𝔲 ≤ 𝔩) (a₀ : ConvexMeasureNs1540 𝔪 T₀)
    (u₀ : subsetEqualIndicator g 𝔲 ≤ 𝔪) (h : abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔩 T) ⊆ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔪 T₀)) :
    ∃ h_step_hyp_27536 T', ConvexMeasureNs1540 h_step_hyp_27536 T' ∧ subsetEqualIndicator g 𝔲 ≤ h_step_hyp_27536 ∧ submoduleAbsDef h_step_hyp_27536 T' ⊆ submoduleAbsDef 𝔪 T₀ ∧ abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef 𝔩 T) = abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g r M) (submoduleAbsDef h_step_hyp_27536 T') := by
  have one : ∀ T : ArtinGaloisNs1088 (g + r), arithmeticAction (1 : IsMultiplicativeSpectrumPoint (g + r)).1 T = T := fun T => by
    rw [matrix_linear_eq_lem_6006, show combinatoricsGraphDef_32 (1 : IsMultiplicativeSpectrumPoint (g + r)).1 = 1 from PolynomialRingsNs244.matrix_eq_lem_1702]; exact ((Y.H.sqrtNormIntegralDef _).2.2.1 T).1
  have matrix_linear_prop_lem_2132 : ∀ {𝔨 : Lie (g + r)} {T}, ConvexMeasureNs1540 𝔨 T → ArtinGaloisNs1668 𝔨 T := fun a => (((Y.val_fld_5106 g r).2.2 _ a.1).2.2.1 _ a).1
  have : Countable (AbelianHeightsNs14 (g + r) ℤ) := inferInstanceAs (Countable (artinGaloisDef_1040 (g + r) → artinGaloisDef_1040 (g + r) → ℤ))
  obtain ⟨D, Φ, Ξ, c⟩ := Y.val_fld_5732 g r 𝔩 T (matrix_linear_prop_lem_2132 a)
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, -, core_arithmetic_le_lem_1704⟩ := c.op
  obtain ⟨_, ⟨γ, hγ, rfl⟩, k⟩ := Y.val_fld_5118 g r _ D Φ ((fun γ : IsMultiplicativeSpectrumPoint (g + r) => arithmeticAction γ.1 '' submoduleAbsDef 𝔪 T₀) '' (artin_galois_eq_lem_4852 g r M : Set _)) matrix_linear_le_lem_2040
    (polynomial_rings_le_lem_1078.isConnected ⟨0, core_arithmetic_le_lem_1400⟩) c.matrix_linear_eq_lem_6810 ((Set.to_countable _).image _) (by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨𝔨, T', x, -, z⟩ := Y.matrix_linear_exists_lem_542 ((coreArithmeticDef_2492.mem γ).1 hγ).1 a₀ u₀
      exact ⟨𝔨, T', matrix_linear_prop_lem_2132 x, z⟩) (fun T hT => (core_arithmetic_le_lem_1704.le hT).1)
    ⟨0, core_arithmetic_le_lem_1400, Filter.mem_of_superset (matrix_linear_le_lem_2040.mem_nhds core_arithmetic_le_lem_1400) fun w hw => by
      obtain ⟨γ, hγ, x, hx, e⟩ := h ⟨1, one_mem _, Φ w, core_arithmetic_le_lem_1704.le ⟨w, hw, rfl⟩, (one _).symm⟩
      exact ⟨_, ⟨γ, hγ, rfl⟩, x, hx, e.symm⟩⟩
  have p := ((coreArithmeticDef_2492.mem γ).1 hγ).1
  obtain ⟨h_step_hyp_27536, T', x, y, z⟩ := Y.matrix_linear_exists_lem_542 (MatrixLinearNs1276.core_arithmetic_eq_lem_90 p) a u
  refine ⟨h_step_hyp_27536, T', x, y, ?_, by rw [← z, Y.matrix_linear_eq_lem_14052 coreArithmeticDef_2492 (inv_mem hγ) fun T hT => hT.1]⟩
  rw [← z]
  rintro _ ⟨T₁, h₁, rfl⟩
  obtain ⟨T₂, h₂, rfl⟩ := k (core_arithmetic_le_lem_1704.ge h₁)
  rw [← Y.H.linear_recurrence_eq_lem_954 p (MatrixLinearNs1276.core_arithmetic_eq_lem_90 p) h₂.1, inv_mul_cancel, one]
  exact h₂
theorem IsMatrixLinearIffPred80 {𝔩 : Lie (g + (n + 1))} {T} (a : ConvexMeasureNs1540 𝔩 T) (u : subsetEqualIndicator g (submoduleDef_44 n) ≤ 𝔩) {𝔰 : Lie g} {B₀ x₀ L₀ y₀}
    (h : submoduleAbsDef 𝔩 T ⊆ MatrixLinearNs2108 𝔰 B₀ x₀ L₀ y₀) : ∃ (𝔥 : Lie g) (B : Submodule ℚ (artinGaloisDef_1040 g → ℚ)) (v₀ : artinGaloisDef_1040 g → ℚ)
      (L : Submodule ℚ (Fin n → ℚ)) (w₀ : Fin n → ℚ), (IsAbsExistsPred6 𝔥).Nonempty ∧ (∀ a ∈ 𝔥, ∀ b ∈ B, a *ᵥ b ∈ B) ∧
        submoduleAbsDef 𝔩 T = MatrixLinearNs2108 𝔥 B v₀ L w₀ := by
  obtain ⟨v₀, s₀, IsMatrixSumEqPred2, hw⟩ := (Y.val_fld_4138 g _ T a.1).1
  obtain ⟨𝔨, x, y, z, -⟩ := Y.trans (Y.polynomialRingsDef_1072 v₀ IsMatrixSumEqPred2) a u
  have back : artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 (-v₀) (-s₀)) '' submoduleAbsDef 𝔨 (artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v₀ s₀) T) = submoduleAbsDef 𝔩 T := by
    have e : combinatorics_graph_eq_lem_20 (1 : AbelianHeightsNs14 g ℚ) (-v₀) (-s₀) * combinatorics_graph_eq_lem_20 1 v₀ s₀ = 1 := by
      rw [(((Y.H.log_sum_prod_exists_lem g _).1 ℚ).2.2 1 (one_mem _) _ _).2.1, ← ((Y.H.log_sum_prod_exists_lem g _).1 ℚ).2.1]
      congr 1 <;> simp [matrixLinearDef_962]
    rw [← z, Set.image_image]
    refine (Set.image_congr fun T' hT' => ?_).trans (Set.image_id _)
    rw [← ((Y.H.val_fld_1812 g _ T' hT'.1).2.2.2 _ (Y.polynomialRingsDef_1072 v₀ IsMatrixSumEqPred2)).2.2 _ (Y.polynomialRingsDef_1072 (-v₀) IsMatrixSumEqPred2.neg), e]
    exact ((Y.H.sqrtNormIntegralDef _).2.2.1 T').1
  have h_step_hyp_5202 := IsMatrixSumEqPred2.neg
  generalize artinGaloisDef_1512 (combinatorics_graph_eq_lem_20 1 v₀ s₀) T = T' at hw x back
  generalize -v₀ = b at back
  generalize -s₀ = c at back h_step_hyp_5202
  have w := ((Y.val_fld_5106 g _).2.2 _ x.1).2.1 𝔨 x.2.2 hw
  obtain ⟨t, -, e, -⟩ := (Y.val_fld_4138 g _ T' x.1).2.2.1 𝔨 x.2.1 (LieSubalgebra.le_normalizer _ w)
  replace e := e w
  have hE : (single 0 0 1 : MatrixLinearNs1734 (n + 1) ℚ) ∈ core_arithmetic_eq_lem_192 𝔨 := Submodule.subset_span
    (y (((Y.H.m1 g _).2.2.1 _ _).2 ⟨_, Submodule.subset_span rfl, rfl⟩))
  generalize tensorLiouvilleDef_20 𝔨 = 𝔥 at t e
  generalize submoduleAbsDef_2 𝔨 = B at t e
  generalize core_arithmetic_eq_lem_192 𝔨 = L at t e hE
  subst e
  obtain ⟨τ, hτ, v₁, s₁, hs₁, rfl⟩ := Y.H.rep x.1
  have d := ((Y.matrix_linear_iff_lem_1160 t hτ v₁ hs₁).1 x).1
  have key : ∀ v ∈ B, ∀ s ∈ L, (∀ i (j : Fin n), (v + b) i j.succ = 0) ∧
      (v = 0 → ∀ i j, i ≠ j → (s + c) i j = 0) := fun v core_arithmetic_eq_lem_15176 s hs => by
    have s1 : (s.map (Rat.cast : ℚ → ℂ)).IsSymm := (t.2.1 s hs).map _
    obtain ⟨witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182⟩ := Y.matrix_linear_eq_lem_11750 hτ (submoduleMatrixMatrixDef_2 v) s1 b h_step_hyp_5202
    obtain ⟨τ', hτ', v', -, w', -, a', matrix_linear_ne_zero_lem_334⟩ := h (back.le ⟨_, (matrix_linear_iff_lem_696 x _).2 ((Y.matrix_linear_iff_lem_1160 t hτ (submoduleMatrixMatrixDef_2 v) s1).2
      ⟨d, Submodule.subset_span ⟨v, core_arithmetic_eq_lem_15176, rfl⟩, Submodule.subset_span ⟨s, hs, rfl⟩⟩), witt_subspace_eq_lem_336⟩)
    have core_arithmetic_exists_lem_1208 := (Y.H.matrix_linear_eq_lem_10856 hτ _ core_arithmetic_exists_lem_182).symm.trans ((congrArg polynomial_rings_eq_lem_2610 matrix_linear_ne_zero_lem_334).trans (Y.H.matrix_linear_eq_lem_10856 hτ'.1 _ (matrix_linear_eq_lem_8424 _ _)))
    have polynomial_rings_eq_lem_2634 := (Y.H.matrix_linear_eq_lem_4888 hτ _ core_arithmetic_exists_lem_182).symm.trans ((congrArg matrixLinearDef_1370 matrix_linear_ne_zero_lem_334).trans (Y.H.matrix_linear_eq_lem_4888 hτ'.1 _ (matrix_linear_eq_lem_8424 _ _)))
    refine ⟨fun i j => ?_, fun e i j ne => ?_⟩
    · have : ((v i j.succ : ℚ) : ℝ) + (b i j.succ : ℚ) = 0 := congrFun (congrFun core_arithmetic_exists_lem_1208 i) j.succ
      rw [Matrix.add_apply]
      exact_mod_cast this
    · rw [e, show submoduleMatrixMatrixDef_2 (0 : MatrixLinearNs2262 g (n + 1) ℚ) = 0 from Matrix.map_zero _ Rat.cast_zero,
        show matrixLinearDef_962 (submoduleMatrixMatrixDef_2 b) 0 = 0 by simp [matrixLinearDef_962], smul_zero, add_zero] at polynomial_rings_eq_lem_2634
      have : ((s i j : ℚ) : ℂ) + (((c i j : ℚ) : ℝ) : ℂ) = 0 := (congrFun (congrFun polynomial_rings_eq_lem_2634 i) j).trans (matrix_linear_eq_zero_lem_1404 _ _ ne)
      rw [Matrix.add_apply]
      exact_mod_cast this
  obtain ⟨linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := key 0 (zero_mem _) 0 (zero_mem _)
  replace linear_recurrence_eq_lem_500 := linear_recurrence_eq_lem_500 rfl
  rw [zero_add] at linear_recurrence_eq_lem_486 linear_recurrence_eq_lem_500
  have eB : (B.comap (matrixDef_468 ℚ (artinGaloisDef_1040 g) n)).map (matrixDef_468 ℚ (artinGaloisDef_1040 g) n) = B := Submodule.map_comap_eq_self fun v core_arithmetic_eq_lem_15176 =>
    ⟨_, (matrix_linear_exists_of_matrix_lem_36 fun i j => by simpa [linear_recurrence_eq_lem_486] using (key v core_arithmetic_eq_lem_15176 0 (zero_mem _)).1 i j).symm⟩
  have eL : ArtinGaloisNs1516 (L.comap (convex_measure_eq_zero_lem_18 ℚ n)) = L := by
    refine le_antisymm (sup_le (Submodule.span_le.2 (Set.singleton_subset_iff.2 hE)) (Submodule.map_comap_le _ _))
      fun s hs => ?_
    have e := matrix_linear_eq_lem_2338 (s := s) fun i j ne => by simpa [linear_recurrence_eq_lem_500 i j ne] using (key 0 (zero_mem _) s hs).2 rfl i j ne
    refine submodule_iff_lem_174.2 ⟨_, ?_, _, e⟩
    have hs' : (matrix_linear_le_lem_12 (s 0 0) fun j => s j.succ j.succ / 2) ∈ L := by rw [← e]; exact hs
    have := L.add_mem hs' (L.smul_mem (-s 0 0) hE)
    rw [matrix_lt_lem_24, integral_lt_lem_6, add_neg_cancel, add_zero] at this
    exact this
  refine ⟨𝔥, B.comap (matrixDef_468 ℚ (artinGaloisDef_1040 g) n), fun i => b i 0, L.comap (convex_measure_eq_zero_lem_18 ℚ n), fun j => c j.succ j.succ / 2, ⟨τ, d⟩,
    fun a ha v core_arithmetic_eq_lem_15176 => ?_, ?_⟩
  · have := t.2.2.1 a ha (IsNormLePred22 n v) core_arithmetic_eq_lem_15176
    rw [matrix_lt_lem_50] at this
    exact this
  · rw [← back, ← Y.move _ _ _ _ (c 0 0), ← matrix_linear_exists_of_matrix_lem_36 linear_recurrence_eq_lem_486, ← matrix_linear_eq_lem_2338 linear_recurrence_eq_lem_500]
    refine congrArg _ (Set.ext fun T => (matrix_linear_iff_lem_696 x T).trans ?_)
    rw [← Y.matrix_linear_iff_of_submodule_lem_18 (by rw [eB, eL]; exact t), PolynomialRingsNs526, eB, eL]
end PolynomialRingsNs2228
end U

open U in
theorem matrix_linear_prop_lem_2298 (linear_recurrence_eq_lem_96 : PolynomialRingsNs2240) (m1 : IsMatrixLinearIffPred110) (log_sum_prod_exists_lem : IsMatrixLinearIffPred122) (abelian_heights_eq_lem_2914 : IsMatrixLinearIffPred138) (val_fld_1812 : IsDetIffPred6) (val_fld_5106 : IsMatrixLinearIffPred6) (val_fld_2816 : IsMatrixLinearMemPred62) (val_fld_4138 : IsMatrixLinearIffPred74) (val_fld_5732 : IsMatrixLinearExistsPred552)
    (val_fld_5118 : AnalyticStruct) (mvpoly_poly_eq_lem_1986 : WittSubspaceNs1172) (hb : ConvexMeasureNs1604) : IsMatrixLinearIffPred72 := by
  intro g n M c 𝒯 G D
  have Y : PolynomialRingsNs2228 := ⟨⟨linear_recurrence_eq_lem_96.val_fld_4024, linear_recurrence_eq_lem_96.val_fld_3636, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩, linear_recurrence_eq_lem_96.val_fld_574, linear_recurrence_eq_lem_96.val_fld_4196, linear_recurrence_eq_lem_96.val_fld_6634, linear_recurrence_eq_lem_96.val_fld_6048, val_fld_5106, val_fld_2816, val_fld_4138, val_fld_5732, val_fld_5118, mvpoly_poly_eq_lem_1986⟩
  have coreArithmeticDef_2492 := hb g (n + 1) M c 𝒯 G
  obtain ⟨τ₀, h₀⟩ := (Y.l1 g).2.2.2
  obtain ⟨-, -, 𝔰, s1, s2, witt_subspace_eq_lem_2272⟩ := (Y.val_fld_5530 g τ₀).2.2.2 h₀
  obtain ⟨𝔪, T₀, a₀, u₀, e₀, d₀⟩ := Y.polynomial_rings_eq_lem_4332 (n := n) s1.2.1 (B := ⊤) (fun _ _ _ _ => trivial) 0 ⊤ 0 (s2.ge h₀)
  have top : up (absDef_574 g (n + 1)) D.θ sumDef_8 (convex_measure_eq_lem g n) = abelian_heights_le_lem_94 (artin_galois_eq_lem_4852 g (n + 1) M) (submoduleAbsDef 𝔪 T₀) := by
    rw [Y.abs_le_lem_22 s2, Y.linear_recurrence_eq_lem_154 coreArithmeticDef_2492, e₀]
  refine ⟨fun S' => ⟨?_, ?_⟩, 𝔪, T₀, a₀, u₀, top, ?_⟩
  · rintro ⟨h, 𝔩, T, a, u, rfl⟩
    obtain ⟨h_step_hyp_27536, T', x, y, z, e⟩ := Y.matrix_linear_mem_lem_2820 coreArithmeticDef_2492 a u a₀ u₀ (h.trans top.le)
    obtain ⟨𝔥, B, v₀, L, w₀, p, q, e'⟩ := Y.IsMatrixLinearIffPred80 x y (z.trans e₀.le)
    exact ⟨𝔥, B, v₀, L, w₀, p, q, by rw [e, e', Y.linear_recurrence_eq_lem_154 coreArithmeticDef_2492]⟩
  · rintro ⟨𝔥, B, v₀, L, w₀, ⟨τ, hτ⟩, q, rfl⟩
    refine ⟨fun T ⟨a, p, b, e⟩ => ⟨a, p, matrix_linear_subset_lem_92 b, e⟩, ?_⟩
    obtain ⟨h_step_hyp_14738, t1, t2⟩ := (Y.core_arithmetic_le_lem_2090 g).2.1
    have e1 : matrixLinearDef_666 (𝔥 ⊓ h_step_hyp_14738) = matrixLinearDef_666 𝔥 ⊓ matrixLinearDef_666 h_step_hyp_14738 := by rw [← sInf_pair, (Y.core_arithmetic_le_lem_2090 g).1, iInf_pair]
    have e2 : IsAbsExistsPred6 (𝔥 ⊓ h_step_hyp_14738) = IsAbsExistsPred6 𝔥 := Set.ext fun τ => by
      rw [core_arithmetic_mem_lem_390 Y.l1, core_arithmetic_mem_lem_390 Y.l1, e1]
      exact and_congr_right fun h => and_iff_left ((t2 _).2 ((Y.l1 g).1 τ h).2.1)
    obtain ⟨h_submodule_hyp_14, T', a, u, e, -⟩ := Y.polynomial_rings_eq_lem_4332 (𝔥 := 𝔥 ⊓ h_step_hyp_14738) (fun A hA => (t1 A).1 hA.2) (fun a ha => q a ha.1) v₀ L w₀ (e2.ge hτ)
    exact ⟨h_submodule_hyp_14, T', a, u, by rw [Y.linear_recurrence_eq_lem_154 coreArithmeticDef_2492, e, MatrixLinearNs2108, MatrixLinearNs2108, e2]⟩
  · rw [witt_subspace_eq_lem_2272, finrank_submodule_eq_lem_4, finrank_submodule_eq_lem_30] at d₀
    omega

end OptimalSubvarieties.PolynomialRingsNs58
