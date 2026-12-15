import Proofs.CoreArithmetic.CoreArithmeticNs2556CoreArithmeticEqPart2
import Proofs.CoreArithmetic.CoreArithmeticNs2556CoreArithmetic2812
import Proofs.MatrixLinear.ConvexMeasureNs386CoreArithmetic62
import Proofs.MatrixLinear.MatrixLinearNs826CoreArithmeticLe
import Proofs.MatrixLinear.TMatrixEq460

set_option autoImplicit false
noncomputable section
namespace OptimalSubvarieties.ArtinGaloisNs2432
open Matrix Complex MatrixLinearNs2372 OptimalSubvarieties.LT.CoreArithmeticNs2556
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {G g₁ r₁ g r : ℕ}

section
variable {R : Type} [CommRing R]
theorem matrix_eq_lem_776 {M N : AbelianHeightsNs14 ((g₁ + g) + (r₁ + r)) R}
    (h : ∀ u v, M (coreArithmeticDef_2812 g₁ r₁ g r u) (coreArithmeticDef_2812 g₁ r₁ g r v) = N (coreArithmeticDef_2812 g₁ r₁ g r u) (coreArithmeticDef_2812 g₁ r₁ g r v)) : M = N := by
  ext x y
  obtain ⟨u, rfl⟩ := (coreArithmeticDef_2812 g₁ r₁ g r).surjective x
  obtain ⟨v, rfl⟩ := (coreArithmeticDef_2812 g₁ r₁ g r).surjective y
  exact h u v
variable (A A' : AbelianHeightsNs14 (g₁ + r₁) R) (B B' : AbelianHeightsNs14 (g + r) R)
theorem matrix_abs_lt_lem_58 : matrixLinearDef_806 A B + matrixLinearDef_806 A' B' = matrixLinearDef_806 (A + A') (B + B') := matrix_eq_lem_776 fun u v => by
  simp only [Matrix.add_apply, core_arithmetic_eq_lem_15326]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem matrix_abs_lt_lem_12 : matrixLinearDef_806 A B - matrixLinearDef_806 A' B' = matrixLinearDef_806 (A - A') (B - B') := matrix_eq_lem_776 fun u v => by
  simp only [Matrix.sub_apply, core_arithmetic_eq_lem_15326]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem matrix_abs_eq_zero_lem_8 (c : R) : c • matrixLinearDef_806 A B = matrixLinearDef_806 (c • A) (c • B) := matrix_eq_lem_776 fun u v => by
  simp only [Matrix.smul_apply, core_arithmetic_eq_lem_15326]
  rcases u with u | u <;> rcases v with v | v <;> simp
theorem matrix_linear_eq_zero_lem_1142 : matrixLinearDef_806 (0 : AbelianHeightsNs14 (g₁ + r₁) R) (0 : AbelianHeightsNs14 (g + r) R) = 0 := by
  rw [core_arithmetic_eq_lem_20324, fromBlocks_zero]; rfl
theorem matrix_linear_eq_lem_7930 : matrixLinearDef_806 (1 : AbelianHeightsNs14 (g₁ + r₁) R) (1 : AbelianHeightsNs14 (g + r) R) = 1 := by
  rw [core_arithmetic_eq_lem_20324, fromBlocks_one, reindex_apply, submatrix_one_equiv]
variable {A A' B B'}
theorem matrix_linear_eq_lem_8598 (h : matrixLinearDef_806 A B = matrixLinearDef_806 A' B') : A = A' ∧ B = B' :=
  have := fromBlocks_inj.1 ((reindex _ _).injective h)
  ⟨this.1, this.2.2.2⟩
theorem matrix_linear_iff_lem_270 : PolynomialRingsNs660 (matrixLinearDef_806 A B) ↔ PolynomialRingsNs660 A ∧ PolynomialRingsNs660 B := by
  have matrix_eq_zero_lem_168 : (J (Fin ((g₁ + g) + (r₁ + r))) R) = matrixLinearDef_806 (J (Fin (g₁ + r₁)) R) (J (Fin (g + r)) R) := matrix_eq_lem_776 fun u v => by
    rw [core_arithmetic_eq_lem_15326]
    rcases u with ((a | a) | (a | a)) <;> rcases v with ((b | b) | (b | b)) <;>
      simp [core_arithmetic_eq_lem_594, core_arithmetic_eq_lem_20332, core_arithmetic_eq_lem_5570, core_arithmetic_eq_lem_4994, Matrix.J, one_apply, (convex_measure_eq_lem_4402 g₁ r₁ g r).injective.eq_iff]
  rw [PolynomialRingsNs660, matrix_eq_zero_lem_168, core_arithmetic_eq_lem_15926, core_arithmetic_eq_lem_15854, core_arithmetic_eq_lem_15854, matrix_abs_lt_lem_58, ← matrix_linear_eq_zero_lem_1142]
  exact ⟨matrix_linear_eq_lem_8598, fun h => congrArg₂ matrixLinearDef_806 h.1 h.2⟩
theorem convex_measure_iff_lem_120 (B : AbelianHeightsNs14 (g + r) R) (c : R) (j : Fin r) : B *ᵥ low R g j = c • low R g j ↔
    ∀ y, B y (.inl (Fin.natAdd g j)) = if y = .inl (Fin.natAdd g j) then c else 0 := by
  simp [funext_iff, mulVec, dotProduct, low, Pi.single_apply]
theorem matrix_linear_iff_lem_36 (c : R) : (∀ j, matrixLinearDef_806 A B *ᵥ low R (g₁ + g) j = c • low R (g₁ + g) j) ↔
    (∀ j, A *ᵥ low R g₁ j = c • low R g₁ j) ∧ ∀ j, B *ᵥ low R g j = c • low R g j := by
  simp only [convex_measure_iff_lem_120]
  rw [Fin.forall_fin_add]
  refine and_congr (forall_congr' fun j => ?_) (forall_congr' fun j => ?_)
  · rw [← core_arithmetic_eq_lem_18648, ← core_arithmetic_eq_lem_594, (coreArithmeticDef_2812 g₁ r₁ g r).surjective.forall, Sum.forall]
    simp [-Sum.forall, core_arithmetic_eq_lem_15326]
  · rw [← core_arithmetic_eq_lem_12984, ← core_arithmetic_eq_lem_5570, (coreArithmeticDef_2812 g₁ r₁ g r).surjective.forall, Sum.forall]
    simp [-Sum.forall, core_arithmetic_eq_lem_15326]
end

theorem convex_measure_iff_lem_52 {𝔩 : Lie G} {X : AbelianHeightsNs14 G ℂ} : X ∈ core_arithmetic_le_lem 𝔩 ↔ ∀ f : ℂ →ₗ[ℚ] ℚ, X.map f ∈ 𝔩 :=
  ConvexMeasureNs386.supp_iff_lem_4 (U := 𝔩.toSubmodule)
theorem matrix_linear_eq_lem_4702 (A : AbelianHeightsNs14 (g₁ + r₁) ℚ) (B : AbelianHeightsNs14 (g + r) ℚ) : toC (matrixLinearDef_806 A B) = matrixLinearDef_806 (toC A) (toC B) :=
  core_arithmetic_eq_lem_9640 _ Rat.cast_zero A B

def ev (T : ArtinGaloisNs1088 G) : AbelianHeightsNs14 G ℂ →ₗ[ℂ] ArtinGaloisNs1088 G where
  toFun M := matrixDef_792 T * M * matrixDef_106 T
  map_add' M N := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl
theorem submodule_eq_lem_174 (𝔩 : Lie G) (T : ArtinGaloisNs1088 G) : submodule_abs_mem_lem_20 𝔩 T = (core_arithmetic_le_lem 𝔩).map (ev T) := by
  rw [submodule_abs_mem_lem_20, core_arithmetic_le_lem, Submodule.map_span, ← Set.image_comp]; rfl
theorem mvpoly_poly_eq_lem_994 (T : ArtinGaloisNs1088 G) (M : AbelianHeightsNs14 G ℂ) :
    ev T M = M.toBlocks₁₁ * T + M.toBlocks₁₂ + -T * (M.toBlocks₂₁ * T + M.toBlocks₂₂) := by
  show matrixDef_792 T * M * matrixDef_106 T = _
  conv_lhs => rw [← fromBlocks_toBlocks M]
  rw [Matrix.mul_assoc, matrixDef_106, matrixDef_792, fromBlocks_mul_fromRows, fromCols_mul_fromRows]
  simp only [Matrix.mul_one, Matrix.one_mul]
theorem matrix_linear_eq_lem_11166 (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) (B : AbelianHeightsNs14 (g + r) ℂ) :
    ev (zmodDef_96 s T) (matrixLinearDef_806 0 B) = zmodDef_96 0 (ev T B) := by
  have h : -zmodDef_96 s T = zmodDef_96 (-s) (-T) := neg_eq_of_add_eq_zero_right (by
    rw [core_arithmetic_eq_lem_14372, add_neg_cancel, add_neg_cancel, core_arithmetic_eq_lem_7782, fromBlocks_zero]; rfl)
  conv_rhs => rw [← (ev s).map_zero]
  simp only [mvpoly_poly_eq_lem_994, h, core_arithmetic_eq_lem_1160, core_arithmetic_eq_lem_13836, core_arithmetic_eq_lem_14372]

theorem proj {T : ArtinGaloisNs1088 G} {K : AbelianHeightsNs14 G ℂ} (h1 : K * matrixDef_106 T = I • matrixDef_106 T) (h2 : matrixDef_792 T * K = -I • matrixDef_792 T) (Z : AbelianHeightsNs14 G ℂ) :
    ev T ((1 + I • K) * Z * (1 - I • K)) = (4 : ℂ) • ev T Z ∧ (ev T Z = 0 → (1 + I • K) * Z * (1 - I • K) = 0) := by
  constructor
  · have a1 : matrixDef_792 T * (1 + I • K) = (2 : ℂ) • matrixDef_792 T := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, h2, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, two_smul]
    have a2 : (1 - I • K) * matrixDef_106 T = (2 : ℂ) • matrixDef_106 T := by
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, h1, smul_smul, I_mul_I, neg_one_smul, sub_neg_eq_add, two_smul]
    show matrixDef_792 T * ((1 + I • K) * Z * (1 - I • K)) * matrixDef_106 T = (4 : ℂ) • (matrixDef_792 T * Z * matrixDef_106 T)
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, a1, Matrix.mul_assoc, a2, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    norm_num
  · intro (h : matrixDef_792 T * Z * matrixDef_106 T = 0)
    have a1 : (1 + I • K) * matrixDef_106 T = 0 := by
      rw [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, h1, smul_smul, I_mul_I, neg_one_smul, add_neg_cancel]
    have a2 : matrixDef_792 T * (1 - I • K) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, h2, smul_smul, mul_neg, I_mul_I, neg_neg, one_smul, sub_self]
    generalize 1 + I • K = M at a1
    generalize 1 - I • K = N at a2
    have mvpoly_poly_eq_lem_1986 : M = M.toCols₁ * matrixDef_792 T := by
      rw [← fromCols_toCols M, matrixDef_106, fromCols_mul_fromRows, Matrix.mul_one] at a1
      rw [matrixDef_792, mul_fromCols, Matrix.mul_one, Matrix.mul_neg, ← eq_neg_of_add_eq_zero_right a1, fromCols_toCols]
    have polynomial_rings_eq_lem_4406 : N = matrixDef_106 T * N.toRows₂ := by
      rw [← fromRows_toRows N, matrixDef_792, fromCols_mul_fromRows, Matrix.one_mul, Matrix.neg_mul, add_neg_eq_zero] at a2
      rw [matrixDef_106, fromRows_mul, Matrix.one_mul, ← a2, fromRows_toRows]
    rw [mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, ← Matrix.mul_assoc, Matrix.mul_assoc M.toCols₁, Matrix.mul_assoc M.toCols₁, h, Matrix.mul_zero,
      Matrix.zero_mul]

theorem core_arithmetic_eq_lem_22472 (h4 : IsDetIffPred6) (𝔥 : Lie ((g₁ + g) + (r₁ + r))) (s : ArtinGaloisNs1088 (g₁ + r₁)) (T : ArtinGaloisNs1088 (g + r)) (h : ConvexMeasureNs1540 𝔥 (zmodDef_96 s T)) :
    ∃ 𝔨, ArtinGaloisNs1668 𝔨 T ∧ submoduleAbsDef 𝔨 T = {T' | ConvexMeasureNs1540 𝔥 (zmodDef_96 s T')} ∧ ∀ Δ, Δ ∈ submodule_abs_mem_lem_20 𝔨 T ↔ zmodDef_96 0 Δ ∈ submodule_abs_mem_lem_20 𝔥 (zmodDef_96 s T) := by
  let 𝔨 : Lie (g + r) :=
    { carrier := {B | matrixLinearDef_806 (0 : AbelianHeightsNs14 (g₁ + r₁) ℚ) B ∈ 𝔥}
      zero_mem' := show matrixLinearDef_806 0 0 ∈ 𝔥 by rw [matrix_linear_eq_zero_lem_1142]; exact zero_mem 𝔥
      add_mem' := fun {A B} hA hB => by
        have := 𝔥.add_mem hA hB
        rwa [matrix_abs_lt_lem_58, add_zero] at this
      smul_mem' := fun c A hA => by
        have := 𝔥.smul_mem c hA
        rwa [matrix_abs_eq_zero_lem_8, smul_zero] at this
      lie_mem' := fun {A B} hA hB => by
        have := 𝔥.lie_mem hA hB
        rwa [Ring.lie_def, core_arithmetic_eq_lem_15854, core_arithmetic_eq_lem_15854, matrix_abs_lt_lem_12, sub_self] at this }
  have hk : ∀ B, B ∈ core_arithmetic_le_lem 𝔨 ↔ matrixLinearDef_806 0 B ∈ core_arithmetic_le_lem 𝔥 := fun B => by
    rw [convex_measure_iff_lem_52, convex_measure_iff_lem_52]
    refine forall_congr' fun f => ?_
    rw [core_arithmetic_eq_lem_9640 _ f.map_zero, Matrix.map_zero _ f.map_zero]; rfl
  obtain ⟨hs, hT⟩ := (matrix_linear_iff_lem_672 s T).1 h.1
  have hg := core_arithmetic_eq_lem_20520 h4 s T h.1
  have matrix_linear_le_of_matrix_lem_2 : ∀ Z ∈ core_arithmetic_le_lem 𝔥, matrixLinearDef_1292 (zmodDef_96 s T) * Z - Z * matrixLinearDef_1292 (zmodDef_96 s T) ∈ core_arithmetic_le_lem 𝔥 := fun Z IsConvexMeasureExistsPred82 => by
    have := MatrixLinearNs826.linear_recurrence_eq_zero_lem_28 𝔥 _ h.2.2 Z IsConvexMeasureExistsPred82
    rwa [MatrixLinearNs826.core_arithmetic_eq_lem_188] at this
  refine ⟨𝔨, ⟨hT, fun B hB => ?_, fun B hB => (hk _).2 ?_⟩, Set.ext fun T' => ?_, fun Δ => ?_⟩
  · obtain ⟨a1, c, a2⟩ := h.2.1 _ hB
    exact ⟨(matrix_linear_iff_lem_270.1 a1).2, c, ((matrix_linear_iff_lem_36 c).1 a2).2⟩
  · have := matrix_linear_le_of_matrix_lem_2 _ ((hk (toC B)).1 (Submodule.subset_span ⟨B, hB, rfl⟩))
    rwa [hg, core_arithmetic_eq_lem_15854, core_arithmetic_eq_lem_15854, matrix_abs_lt_lem_12, mul_zero, zero_mul, sub_self] at this
  · have e : zmodDef_96 s T' ∈ absDef_574 _ _ → (matrixLinearDef_1292 T' - matrixLinearDef_1292 T ∈ core_arithmetic_le_lem 𝔨 ↔ matrixLinearDef_1292 (zmodDef_96 s T') ∈ core_arithmetic_le_lem 𝔥) := fun h' => by
      rw [hk, ← sub_self (matrixLinearDef_1292 s), ← matrix_abs_lt_lem_12, ← hg, ← core_arithmetic_eq_lem_20520 h4 s T' h', (core_arithmetic_le_lem 𝔥).sub_mem_iff_left h.2.2]
    exact ⟨fun h' => have := (matrix_linear_iff_lem_672 s T').2 ⟨hs, h'.1⟩; ⟨this, h.2.1, (e this).1 h'.2⟩,
      fun h' => ⟨((matrix_linear_iff_lem_672 s T').1 h'.1).2, (e h'.1).2 h'.2.2⟩⟩
  · rw [submodule_eq_lem_174, submodule_eq_lem_174]
    refine ⟨?_, fun ⟨Z, IsConvexMeasureExistsPred82, e⟩ => ?_⟩
    · rintro ⟨B, hB, rfl⟩
      exact ⟨_, (hk B).1 hB, matrix_linear_eq_lem_11166 s T B⟩
    obtain ⟨B, rfl⟩ : ∃ B, ev T B = Δ := ⟨fromBlocks 0 Δ 0 0, by simp [mvpoly_poly_eq_lem_994]⟩
    obtain ⟨a1, a2, a3⟩ := MatrixLinearNs826.matrix_linear_eq_lem_7238 h4 h.1
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := MatrixLinearNs826.matrix_linear_eq_lem_7238 h4 hT
    have c1 := (proj a1 a2 (Z - matrixLinearDef_806 0 B)).2 (by rw [map_sub, e, matrix_linear_eq_lem_11166, sub_self])
    have c2 : (1 + I • matrixLinearDef_1292 (zmodDef_96 s T)) * Z * (1 - I • matrixLinearDef_1292 (zmodDef_96 s T)) ∈ core_arithmetic_le_lem 𝔥 := by
      have := sub_mem ((core_arithmetic_le_lem 𝔥).smul_mem I (matrix_linear_le_of_matrix_lem_2 Z IsConvexMeasureExistsPred82)) ((core_arithmetic_le_lem 𝔥).smul_mem (2 : ℂ)⁻¹ (matrix_linear_le_of_matrix_lem_2 _ (matrix_linear_le_of_matrix_lem_2 Z IsConvexMeasureExistsPred82)))
      generalize matrixLinearDef_1292 (zmodDef_96 s T) = K at a3 this
      have polynomial_rings_le_lem_1128 : ∀ Y, K * (K * Y) = -Y := fun Y => by rw [← mul_assoc, a3, neg_one_mul]
      convert this using 1
      simp only [mul_sub, sub_mul, add_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul,
        I_mul_I, mul_assoc, a3, polynomial_rings_le_lem_1128, mul_neg]
      module
    rw [mul_sub _ Z, sub_mul, sub_eq_zero] at c1
    rw [c1, hg, ← matrix_linear_eq_lem_7930, matrix_abs_eq_zero_lem_8, matrix_abs_lt_lem_58, matrix_abs_lt_lem_12, core_arithmetic_eq_lem_15854, core_arithmetic_eq_lem_15854, mul_zero, zero_mul, ← hk] at c2
    refine ⟨_, (core_arithmetic_le_lem 𝔨).smul_mem (4 : ℂ)⁻¹ c2, ?_⟩
    rw [map_smul, (proj mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 B).1, inv_smul_smul₀ (by norm_num : (4 : ℂ) ≠ 0)]

theorem core_arithmetic_eq_lem_17920 (h4 : IsDetIffPred6) {X : ArtinGaloisNs1088 ((g₁ + g) + (r₁ + r))} (hX : X ∈ absDef_574 (g₁ + g) (r₁ + r)) {Y : AbelianHeightsNs14 (g₁ + r₁) ℂ}
    {Y' : AbelianHeightsNs14 (g + r) ℂ} (h : matrixLinearDef_1292 X = matrixLinearDef_806 Y Y') : ∃ s T, X = zmodDef_96 s T := by
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := PolynomialRingsNs2206.T.matrix_linear_eq_of_det_lem_30 (h4 _ _ X hX).1 (h4 _ _ X hX).1 (a := matrixLinearDef_806 (fromBlocks 1 0 0 1) (fromBlocks 0 0 0 0))
    (by rw [h, core_arithmetic_eq_lem_15854, core_arithmetic_eq_lem_15854]; simp)
  have h0 : zmodDef_96 (0 : ArtinGaloisNs1088 (g₁ + r₁)) (0 : ArtinGaloisNs1088 (g + r)) = 0 := by rw [core_arithmetic_eq_lem_7782, fromBlocks_zero]; rfl
  rw [← fromBlocks_toBlocks (matrixLinearDef_806 _ _), matrixDef_106, fromBlocks_mul_fromRows, fromRows_mul, fromRows_ext_iff] at IsConvexMeasureExistsPred82
  simp only [core_arithmetic_eq_lem_1160, toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂, h0,
    Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, add_zero, zero_add] at IsConvexMeasureExistsPred82
  obtain ⟨h1, rfl⟩ := IsConvexMeasureExistsPred82
  obtain ⟨W, rfl⟩ := (reindex (convex_measure_eq_lem_4402 g₁ r₁ g r) (convex_measure_eq_lem_4402 g₁ r₁ g r)).surjective X
  rw [core_arithmetic_eq_lem_7782, reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv, ← reindex_apply,
    ← reindex_apply] at h1
  have h2 := (reindex (convex_measure_eq_lem_4402 g₁ r₁ g r) (convex_measure_eq_lem_4402 g₁ r₁ g r)).injective h1
  rw [← fromBlocks_toBlocks W, fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj] at h2
  simp only [Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_one, Matrix.one_mul, add_zero] at h2
  refine ⟨W.toBlocks₁₁, W.toBlocks₂₂, congrArg _ ?_⟩
  conv_lhs => rw [← fromBlocks_toBlocks W, h2.2.1, ← h2.2.2.1]

theorem norm_sum_le_of_compact_lem (h4 : IsDetIffPred6) (𝔮 𝔟 val_fld_1926 : Lie (g + r)) (hP : ∀ A ∈ 𝔮, IsTensorLiouvilleExistsPred10 A) (hn : 𝔮 ≤ 𝔟.normalizer) (hq : val_fld_1926 ≤ 𝔮) :
    ∃ 𝔥 : Lie ((g + g) + (r + r)), ∀ X, ConvexMeasureNs1540 𝔥 X ↔ ∃ T T', X = zmodDef_96 T T' ∧ ConvexMeasureNs1540 𝔮 T ∧ ConvexMeasureNs1540 val_fld_1926 T' ∧ T' ∈ submoduleAbsDef 𝔟 T := by
  have z : ∀ A ∈ 𝔮, ∀ B ∈ 𝔮, ∀ j, (A * B - B * A) *ᵥ low ℚ g j = 0 := fun A hA B hB j => by
    obtain ⟨-, c, a⟩ := hP A hA
    obtain ⟨-, d, b⟩ := hP B hB
    rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, a, b, mulVec_smul, mulVec_smul, a, b, smul_comm, sub_self]
  let 𝔥 : Lie ((g + g) + (r + r)) :=
    { carrier := {M | ∃ A ∈ 𝔮, ∃ A' ∈ val_fld_1926, A' - A ∈ 𝔟 ∧ (∀ j, A' *ᵥ low ℚ g j = A *ᵥ low ℚ g j) ∧ M = matrixLinearDef_806 A A'}
      zero_mem' := ⟨0, zero_mem _, 0, zero_mem _, by simp, fun _ => rfl, matrix_linear_eq_zero_lem_1142.symm⟩
      add_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, polynomial_rings_le_lem_1128, rfl⟩ ⟨B, mvpoly_poly_eq_lem_1986, B', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, rfl⟩
        exact ⟨_, add_mem a1 mvpoly_poly_eq_lem_1986, _, add_mem a2 polynomial_rings_eq_lem_4406, add_sub_add_comm A' B' A B ▸ add_mem a3 polynomial_rings_eq_lem_3516,
          fun j => by rw [add_mulVec, add_mulVec, polynomial_rings_le_lem_1128, polynomial_rings_exists_lem_690], matrix_abs_lt_lem_58 ..⟩
      smul_mem' := by
        rintro c _ ⟨A, a1, A', a2, a3, polynomial_rings_le_lem_1128, rfl⟩
        exact ⟨_, 𝔮.smul_mem c a1, _, val_fld_1926.smul_mem c a2, smul_sub c A' A ▸ 𝔟.smul_mem c a3,
          fun j => by rw [smul_mulVec, smul_mulVec, polynomial_rings_le_lem_1128], matrix_abs_eq_zero_lem_8 ..⟩
      lie_mem' := by
        rintro _ _ ⟨A, a1, A', a2, a3, polynomial_rings_le_lem_1128, rfl⟩ ⟨B, mvpoly_poly_eq_lem_1986, B', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, rfl⟩
        refine ⟨_, 𝔮.lie_mem a1 mvpoly_poly_eq_lem_1986, _, val_fld_1926.lie_mem a2 polynomial_rings_eq_lem_4406, ?_,
          fun j => (z _ (hq a2) _ (hq polynomial_rings_eq_lem_4406) j).trans (z _ a1 _ mvpoly_poly_eq_lem_1986 j).symm, by
            rw [Ring.lie_def, core_arithmetic_eq_lem_15854, core_arithmetic_eq_lem_15854, matrix_abs_lt_lem_12]; rfl⟩
        have := sub_mem ((𝔟.mem_normalizer_iff _).1 (hn a1) _ polynomial_rings_eq_lem_3516) ((𝔟.mem_normalizer_iff _).1 (hn (hq polynomial_rings_eq_lem_4406)) _ a3)
        convert this using 1
        simp only [Ring.lie_def]
        noncomm_ring }
  refine ⟨𝔥, fun X => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨Y, a1, Y', a2, a3, polynomial_rings_le_lem_1128⟩ : ∃ Y ∈ core_arithmetic_le_lem 𝔮, ∃ Y' ∈ core_arithmetic_le_lem val_fld_1926, Y' - Y ∈ core_arithmetic_le_lem 𝔟 ∧ matrixLinearDef_1292 X = matrixLinearDef_806 Y Y' := by
      refine Submodule.span_induction (p := fun M _ => ∃ Y ∈ core_arithmetic_le_lem 𝔮, ∃ Y' ∈ core_arithmetic_le_lem val_fld_1926, Y' - Y ∈ core_arithmetic_le_lem 𝔟 ∧ M = matrixLinearDef_806 Y Y')
        ?_ ⟨0, zero_mem _, 0, zero_mem _, by simp, matrix_linear_eq_zero_lem_1142.symm⟩ ?_ ?_ h.2.2
      · rintro _ ⟨_, ⟨A, a1, A', a2, a3, -, rfl⟩, rfl⟩
        exact ⟨_, Submodule.subset_span ⟨A, a1, rfl⟩, _, Submodule.subset_span ⟨A', a2, rfl⟩,
          Submodule.subset_span ⟨_, a3, Matrix.map_sub _ Rat.cast_sub _ _⟩, matrix_linear_eq_lem_4702 A A'⟩
      · rintro _ _ _ _ ⟨A, a1, A', a2, a3, rfl⟩ ⟨B, mvpoly_poly_eq_lem_1986, B', polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, rfl⟩
        exact ⟨_, add_mem a1 mvpoly_poly_eq_lem_1986, _, add_mem a2 polynomial_rings_eq_lem_4406, add_sub_add_comm A' B' A B ▸ add_mem a3 polynomial_rings_eq_lem_3516, matrix_abs_lt_lem_58 ..⟩
      · rintro c _ _ ⟨A, a1, A', a2, a3, rfl⟩
        exact ⟨_, (core_arithmetic_le_lem 𝔮).smul_mem c a1, _, (core_arithmetic_le_lem val_fld_1926).smul_mem c a2, smul_sub c A' A ▸ (core_arithmetic_le_lem 𝔟).smul_mem c a3, matrix_abs_eq_zero_lem_8 ..⟩
    obtain ⟨T, T', rfl⟩ := core_arithmetic_eq_lem_17920 h4 h.1 polynomial_rings_le_lem_1128
    obtain ⟨rfl, rfl⟩ := matrix_linear_eq_lem_8598 ((core_arithmetic_eq_lem_20520 h4 T T' h.1).symm.trans polynomial_rings_le_lem_1128)
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := (matrix_linear_iff_lem_672 T T').1 h.1
    exact ⟨T, T', rfl, ⟨mvpoly_poly_eq_lem_1986, hP, a1⟩, ⟨polynomial_rings_eq_lem_4406, fun A hA => hP A (hq hA), a2⟩, polynomial_rings_eq_lem_4406, a3⟩
  · rintro ⟨T, T', rfl, a1, a2, a3⟩
    have hm := (matrix_linear_iff_lem_672 T T').2 ⟨a1.1, a2.1⟩
    refine ⟨hm, ?_, convex_measure_iff_lem_52.2 fun f => ⟨_, convex_measure_iff_lem_52.1 a1.2.2 f, _, convex_measure_iff_lem_52.1 a2.2.2 f,
      Matrix.map_sub f f.map_sub (matrixLinearDef_1292 T') (matrixLinearDef_1292 T) ▸ convex_measure_iff_lem_52.1 a3.2 f, fun j => ?_, by
        rw [core_arithmetic_eq_lem_20520 h4 T T' hm, core_arithmetic_eq_lem_9640 _ f.map_zero]⟩⟩
    · rintro _ ⟨A, mvpoly_poly_eq_lem_1986, A', polynomial_rings_eq_lem_4406, -, polynomial_rings_exists_lem_690, rfl⟩
      obtain ⟨c1, c, c2⟩ := hP A mvpoly_poly_eq_lem_1986
      exact ⟨matrix_linear_iff_lem_270.2 ⟨c1, (hP A' (hq polynomial_rings_eq_lem_4406)).1⟩, c, (matrix_linear_iff_lem_36 c).2 ⟨c2, fun j => (polynomial_rings_exists_lem_690 j).trans (c2 j)⟩⟩
    · have e : ∀ T ∈ absDef_574 g r, (matrixLinearDef_1292 T).map f *ᵥ low ℚ g j = f (-I) • low ℚ g j := fun T hT =>
        (convex_measure_iff_lem_120 _ _ j).2 fun y => by
          rw [Matrix.map_apply, (convex_measure_iff_lem_120 _ _ j).1 ((((h4 g r T hT).2.1 _).2 rfl).2.2 j), apply_ite f, map_zero]
      rw [e T a1.1, e T' a2.1]

theorem matrix_linear_eq_lem_3768 (hL2 : MatrixLinearNs2372.ArtinGaloisNs94) (h2 : IsMatrixLinearIffPred122) (h3 : IsMatrixLinearIffPred138) (h4 : IsDetIffPred6) : IsMatrixLinearIffPred48 := fun _ _ _ _ =>
  ⟨fun s T => ⟨matrix_linear_iff_lem_672 s T, fun c => matrix_linear_prop_lem_104 c s T, core_arithmetic_eq_lem_20520 h4 s T⟩, core_arithmetic_mem_lem_1216 hL2 h2 h3, core_arithmetic_eq_lem_22472 h4,
    fun 𝔮 𝔟 val_fld_1926 hP _ => norm_sum_le_of_compact_lem h4 𝔮 𝔟 val_fld_1926 hP⟩

end OptimalSubvarieties.ArtinGaloisNs2432
