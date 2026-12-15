import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.ComplexAnalytic.MatrixLinearNs1428PolynomialRingsNs994
set_option autoImplicit false

noncomputable section
namespace OptimalSubvarieties.MatrixLinearNs368
open Matrix Complex MatrixLinearNs2372
open scoped Kronecker ComplexOrder
variable {g G : ℕ}

section
variable {V : Type} [AddCommGroup V] [Module ℂ V] {U : Submodule ℂ V} {x : V}
theorem det_eq_lem_278 (h : x + x ∈ U) : x ∈ U := (U.smul_mem_iff two_ne_zero).1 ((two_smul ℂ x).symm ▸ h)
theorem artin_galois_prop_lem_1532 (h : x + x = 0) : x = 0 := det_eq_lem_278 (U := ⊥) h
theorem matrix_linear_mem_lem_42 [FiniteDimensional ℂ V] (f : V →ₗ[ℂ] V) (hf : ∀ y, f y = 0 → y = 0) (hU : ∀ y ∈ U, f y ∈ U) (h : f x ∈ U) :
    x ∈ U := by
  have i := (injective_iff_map_eq_zero f).2 hf
  obtain ⟨y, e⟩ := LinearMap.surjective_of_injective (f := f.restrict hU) (fun a b e => Subtype.ext (i (congrArg Subtype.val e))) ⟨_, h⟩
  exact i (congrArg Subtype.val e) ▸ y.2
end
section
variable {m n : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
theorem matrix_linear_eq_of_matrix_lem_704 {u v : Matrix n n ℂ} (h : u * v = 1 + 1) : v * u = 1 + 1 := by
  have := mul_eq_one_comm.1 (show ((2 : ℂ)⁻¹ • u) * v = 1 by rw [smul_mul_assoc, h, ← two_smul ℂ, inv_smul_smul₀ two_ne_zero])
  rwa [mul_smul_comm, inv_smul_eq_iff₀ two_ne_zero, two_smul] at this
theorem coreArithmeticDef_338 {a h : Matrix n n ℂ} {b k : Matrix m m ℂ} {ζ : Matrix m n ℂ} (h1 : h.PosDef) (h2 : (a * h).PosDef) (linear_recurrence_eq_lem_486 : k.PosDef)
    (linear_recurrence_eq_lem_500 : (b * k).PosDef) (e : ζ * a + b * ζ = 0) : ζ = 0 := by
  obtain ⟨ζ, rfl⟩ : ∃ y, ζ = k * y := ⟨_, (mul_nonsing_inv_cancel_left _ _ linear_recurrence_eq_lem_486.det_pos.ne'.isUnit).symm⟩
  have := mulVec_injective_iff_isUnit.2 ((h2.transpose.kronecker linear_recurrence_eq_lem_486).add (h1.transpose.kronecker linear_recurrence_eq_lem_500)).isUnit
    (a₁ := ζ.vec) (a₂ := 0) (by
      rw [add_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec, transpose_transpose, transpose_transpose, ← vec_add,
        ← Matrix.mul_assoc, Matrix.mul_assoc b, ← Matrix.add_mul, e, Matrix.zero_mul, mulVec_zero, vec_zero])
  rw [vec_eq_zero_iff.1 this, Matrix.mul_zero]
theorem matrix_linear_eq_zero_of_matrix_lem_82 {E : Matrix m n ℂ} {X ζ : Matrix m m ℂ} {c h : Matrix n n ℂ} (h1 : h.PosDef)
    (h2 : ((1 - c * (Eᵀ * X * E)) * h).PosDef) (h3 : ((1 - Eᵀ * X * E * c) * h).PosDef)
    (e : ζ * (1 - E * c * Eᵀ * X) + (1 - X * (E * c * Eᵀ)) * ζ = 0) : ζ = 0 := by
  have o : ((1 : Matrix m m ℂ) * 1).PosDef := (mul_one (1 : Matrix m m ℂ)).symm ▸ PosDef.one
  have a : Eᵀ * (ζ * E) = 0 := coreArithmeticDef_338 h1 h2 h1 h3 (by
    simpa [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using congrArg (Eᵀ * · * E) e)
  have b : ζ * E = 0 := coreArithmeticDef_338 h1 h2 .one o (by
    simpa [Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, a] using congrArg (· * E) e)
  rw [mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc, b] at e
  have d : Eᵀ * ζ = 0 := coreArithmeticDef_338 .one o h1 h3 (by
    simpa [Matrix.mul_add, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc] using congrArg (Eᵀ * ·) e)
  exact artin_galois_prop_lem_1532 (by simpa [sub_mul, Matrix.mul_assoc, d] using e)
end

abbrev CardStruct : AbelianHeightsNs14 G ℂ := fromBlocks 1 0 0 (-1)
def lo (G : ℕ) : ArtinGaloisNs1088 G →ₗ[ℂ] AbelianHeightsNs14 G ℂ := ⟨⟨fun X => fromBlocks 0 0 X 0, by simp [fromBlocks_add]⟩, by simp [fromBlocks_smul]⟩
section
variable {W : Submodule ℂ (AbelianHeightsNs14 G ℂ)} (matrix_linear_le_of_matrix_lem_2 : ∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) (norm_sum_eq_lem_28 : ∀ A ∈ W, CardStruct * A - A * CardStruct ∈ W)
  {a b c d X C : ArtinGaloisNs1088 G}
include norm_sum_eq_lem_28
theorem core_arithmetic_eq_lem_304 (h : fromBlocks a b c d ∈ W) : lo G c ∈ W ∧ fromBlocks 0 b 0 0 ∈ W := by
  have s : ∀ {a b c d : ArtinGaloisNs1088 G}, fromBlocks a b c d ∈ W → fromBlocks 0 b (-c) 0 ∈ W := fun h => det_eq_lem_278 (by
    simpa [fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using norm_sum_eq_lem_28 _ h)
  exact ⟨det_eq_lem_278 (by simpa [lo, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using sub_mem (s (s h)) (s h)),
    det_eq_lem_278 (by simpa [fromBlocks_add] using add_mem (s (s h)) (s h))⟩
include matrix_linear_le_of_matrix_lem_2
theorem matrix_linear_mem_lem_166 (h : fromBlocks a b c d ∈ W) (hX : lo G X ∈ W) : fromBlocks (b * X) 0 (d * X - X * a) (-(X * b)) ∈ W := by
  simpa [lo, fromBlocks_multiply, fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using matrix_linear_le_of_matrix_lem_2 _ h _ hX
theorem move (h : fromBlocks a b c d ∈ W) (hX : lo G X ∈ W) : lo G (c + d * X - X * (a + b * X)) ∈ W := by
  have u := matrix_linear_mem_lem_166 matrix_linear_le_of_matrix_lem_2 norm_sum_eq_lem_28 h hX
  have v := add_mem (core_arithmetic_eq_lem_304 norm_sum_eq_lem_28 h).1 (core_arithmetic_eq_lem_304 norm_sum_eq_lem_28 u).1
  refine det_eq_lem_278 (Eq.subst (motive := (· ∈ W)) ?_ (add_mem (add_mem v v) (core_arithmetic_eq_lem_304 norm_sum_eq_lem_28 (matrix_linear_mem_lem_166 matrix_linear_le_of_matrix_lem_2 norm_sum_eq_lem_28 u hX)).1))
  simp only [← map_add]
  congr 1; noncomm_ring
theorem matrix_linear_iff_lem_448 {H : AbelianHeightsNs14 G ℂ} (e : H * fromBlocks 1 C X 1 = fromBlocks 1 C X 1 * CardStruct)
    (IsMatrixSumEqPred2 : ∀ ζ, ζ * (1 - C * X) + (1 - X * C) * ζ = 0 → ζ = 0) (up : lo G X ∈ W → fromBlocks 0 C 0 0 ∈ W) :
    H - CardStruct ∈ W ↔ lo G X ∈ W := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, H = fromBlocks a b c d := ⟨_, _, _, _, (fromBlocks_toBlocks H).symm⟩
  have e' := e
  simp only [fromBlocks_multiply, fromBlocks_inj, mul_one, mul_zero, add_zero, zero_add, mul_neg] at e'
  obtain ⟨e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662⟩ := e'
  have u : (a + 1) * (1 - C * X) = 1 + 1 := by linear_combination (norm := noncomm_ring) e1 - e2 * X
  have v : (1 - d) * (1 - X * C) = 1 + 1 := by linear_combination (norm := noncomm_ring) matrix_linear_eq_lem_9940 * C - matrix_linear_eq_lem_662
  have u' := matrix_linear_eq_of_matrix_lem_704 u
  have v' := matrix_linear_eq_of_matrix_lem_704 v
  refine ⟨fun h => ?_, fun h => ?_⟩
  · replace h : fromBlocks (a - 1) b c (d + 1) ∈ W := by simpa [fromBlocks_add, sub_eq_add_neg, fromBlocks_neg] using h
    refine matrix_linear_mem_lem_42 (U := W.comap (lo G)) (LinearMap.mulLeft ℂ (1 - d) + LinearMap.mulRight ℂ (a + 1)) (fun y z => IsMatrixSumEqPred2 y (artin_galois_prop_lem_1532 ?_))
      (fun y z => ?_) ?_
    · replace z : (1 - d) * y + y * (a + 1) = 0 := z
      linear_combination (norm := noncomm_ring) (1 - X * C) * z * (1 - C * X) - v' * y * (1 - C * X) - (1 - X * C) * y * u
    · have := sub_mem (add_mem (add_mem z z) (add_mem z z)) (show _ ∈ W.comap (lo G) from (core_arithmetic_eq_lem_304 norm_sum_eq_lem_28 (matrix_linear_mem_lem_166 matrix_linear_le_of_matrix_lem_2 norm_sum_eq_lem_28 h z)).1)
      exact Set.mem_of_eq_of_mem (s := W.comap (lo G)) (show (1 - d) * y + y * (a + 1) = _ by noncomm_ring) this
    · have : c ∈ W.comap (lo G) := (core_arithmetic_eq_lem_304 norm_sum_eq_lem_28 h).1
      refine Set.mem_of_eq_of_mem (s := W.comap (lo G)) (show (1 - d) * X + X * (a + 1) = _ from sub_eq_zero.1 (artin_galois_prop_lem_1532 ?_))
        (add_mem this this)
      linear_combination (norm := noncomm_ring) (1 - d) * X * u' - v * X * (a + 1) - matrix_linear_eq_lem_9940 - matrix_linear_eq_lem_9940 - matrix_linear_eq_lem_9940 - matrix_linear_eq_lem_9940
  · obtain ⟨Y, hY⟩ : ∃ Y : AbelianHeightsNs14 G ℂ, Y = fromBlocks 0 C X 0 := ⟨_, rfl⟩
    have sumDef_200 : Y ∈ W := by simpa [hY, lo, fromBlocks_add] using add_mem h (up h)
    have core_arithmetic_le_lem_1694 : Y * CardStruct = -(CardStruct * Y) := by simp [hY, fromBlocks_multiply, fromBlocks_neg]
    have y2 : (1 - Y * Y) * fromBlocks (a + 1) 0 0 (1 - d) = 1 + 1 := by
      rw [hY, ← fromBlocks_one, sub_eq_add_neg]
      simp [fromBlocks_multiply, fromBlocks_add, fromBlocks_neg, ← sub_eq_add_neg, u', v', -fromBlocks_one]
    rw [show fromBlocks 1 C X 1 = 1 + Y by rw [hY, ← fromBlocks_one, fromBlocks_add]; simp] at e
    generalize fromBlocks a b c d = H, fromBlocks (a + 1) 0 0 (1 - d) = R at *
    refine (matrix_linear_mem_lem_42 (U := W ⊓ LinearMap.ker (LinearMap.mulLeft ℂ Y + LinearMap.mulRight ℂ Y)) (LinearMap.mulRight ℂ (1 + Y))
      (fun y (z : y * (1 + Y) = 0) => artin_galois_prop_lem_1532 ?_) (fun y ⟨z, (w : Y * y + y * Y = 0)⟩ => ⟨det_eq_lem_278 ?_, ?_⟩) ⟨?_, ?_⟩).1
    · linear_combination (norm := noncomm_ring) z * (1 - Y) * R - y * y2
    · exact Set.mem_of_eq_of_mem (s := W) (show y * (1 + Y) + y * (1 + Y) = _ by linear_combination (norm := noncomm_ring) w)
        (add_mem (add_mem z z) (matrix_linear_le_of_matrix_lem_2 _ z _ sumDef_200))
    · show Y * (y * (1 + Y)) + y * (1 + Y) * Y = 0
      linear_combination (norm := noncomm_ring) w * (1 + Y)
    · exact Set.mem_of_eq_of_mem (s := W) (show (H - CardStruct) * (1 + Y) = _ by linear_combination (norm := noncomm_ring) e)
        (neg_mem (norm_sum_eq_lem_28 _ sumDef_200))
    · show Y * ((H - CardStruct) * (1 + Y)) + (H - CardStruct) * (1 + Y) * Y = 0
      linear_combination (norm := noncomm_ring) Y * e + e * Y + Y * core_arithmetic_le_lem_1694 - core_arithmetic_le_lem_1694 * Y
end

abbrev sum_iff_lem {n : Type} [Fintype n] [DecidableEq n] : Matrix n n ℂ →+* Matrix n n ℂ := (starRingEnd ℂ).mapMatrix
theorem matrix_linear_eq_lem_11950 (A : ArtinGaloisNs1088 G) : sum_iff_lem (sum_iff_lem A) = A := by ext; simp
theorem matrix_linear_eq_lem_10652 (a b c d : ArtinGaloisNs1088 G) : sum_iff_lem (fromBlocks a b c d) = fromBlocks (sum_iff_lem a) (sum_iff_lem b) (sum_iff_lem c) (sum_iff_lem d) := fromBlocks_map _ _ _ _ _
def matrix_linear_exists_lem (e T : ArtinGaloisNs1088 G) : AbelianHeightsNs14 G ℂ := fromBlocks T (sum_iff_lem T * e + (1 - e)) 1 e
def ev (T : ArtinGaloisNs1088 G) : AbelianHeightsNs14 G ℂ →ₗ[ℂ] ArtinGaloisNs1088 G :=
  ⟨⟨fun A => matrixDef_792 T * A * matrixDef_106 T, by simp [Matrix.mul_add, Matrix.add_mul]⟩, by simp⟩
def val_lt_lem_128 (F : AbelianHeightsNs14 G ℂ) : AbelianHeightsNs14 G ℂ →ₗ[ℂ] AbelianHeightsNs14 G ℂ := LinearMap.mulRight ℂ F⁻¹ ∘ₗ LinearMap.mulLeft ℂ F
theorem core_arithmetic_eq_lem_9248 {F A B : AbelianHeightsNs14 G ℂ} (u : IsUnit F.det) (h : B * F = F * A) : val_lt_lem_128 F A = B :=
  (congrArg (· * F⁻¹) h.symm).trans (mul_nonsing_inv_cancel_right _ _ u)
theorem matrix_eq_lem_942 {F : AbelianHeightsNs14 G ℂ} (u : IsUnit F.det) (A : AbelianHeightsNs14 G ℂ) : val_lt_lem_128 F A * F = F * A := nonsing_inv_mul_cancel_right _ _ u
theorem det_exists_lem_22 {F : AbelianHeightsNs14 G ℂ} (u : IsUnit F.det) (A B : AbelianHeightsNs14 G ℂ) : val_lt_lem_128 F (A * B - B * A) = val_lt_lem_128 F A * val_lt_lem_128 F B - val_lt_lem_128 F B * val_lt_lem_128 F A :=
  core_arithmetic_eq_lem_9248 u (by simp only [sub_mul, mul_sub, mul_assoc, matrix_eq_lem_942 u]; simp only [← mul_assoc, matrix_eq_lem_942 u])
theorem artin_galois_exists_lem_84 {F : AbelianHeightsNs14 G ℂ} (u : IsUnit F.det) (B : AbelianHeightsNs14 G ℂ) : ∃ a b c d, val_lt_lem_128 F (fromBlocks a b c d) = B :=
  ⟨_, _, _, _, (congrArg _ (fromBlocks_toBlocks (F⁻¹ * (B * F)))).trans (core_arithmetic_eq_lem_9248 u (mul_nonsing_inv_cancel_left _ _ u).symm)⟩
section
variable {e T T' X : ArtinGaloisNs1088 G} (u : IsUnit (matrix_linear_exists_lem e T).det) (rel : (T' - T) * (1 + e * X) = (1 - e - (T - sum_iff_lem T) * e) * X)
include u rel
omit u in
theorem matrix_linear_eq_lem_10954 : matrixDef_106 T' * (1 + e * X) = matrix_linear_exists_lem e T * fromRows (1 : ArtinGaloisNs1088 G) X := by
  rw [matrixDef_106, matrix_linear_exists_lem, fromRows_mul, fromBlocks_mul_fromRows, mul_one, one_mul, one_mul]
  congr 1; linear_combination (norm := noncomm_ring) rel
theorem matrix_linear_eq_of_mvpoly_poly_lem_364 (a b c d : ArtinGaloisNs1088 G) : ev T' (val_lt_lem_128 (matrix_linear_exists_lem e T) (fromBlocks a b c d)) * (1 + e * X) =
    (1 - e - (T' - sum_iff_lem T) * e) * (c + d * X - X * (a + b * X)) := by
  change matrixDef_792 T' * val_lt_lem_128 (matrix_linear_exists_lem e T) (fromBlocks a b c d) * matrixDef_106 T' * (1 + e * X) = _
  rw [Matrix.mul_assoc, matrix_linear_eq_lem_10954 rel, Matrix.mul_assoc, ← Matrix.mul_assoc _ (matrix_linear_exists_lem e T), matrix_eq_lem_942 u, Matrix.mul_assoc, fromBlocks_mul_fromRows,
    matrix_linear_exists_lem, fromBlocks_mul_fromRows, matrixDef_792, fromCols_mul_fromRows]
  linear_combination (norm := noncomm_ring) -rel * (a + b * X)
variable {W : Submodule ℂ (AbelianHeightsNs14 G ℂ)} (matrix_linear_le_of_matrix_lem_2 : ∀ A ∈ W, ∀ B ∈ W, A * B - B * A ∈ W) {H H' : AbelianHeightsNs14 G ℂ}
  (hH : H * matrix_linear_exists_lem e T = matrix_linear_exists_lem e T * CardStruct) (norm_sum_eq_lem_28 : ∀ A ∈ W, H * A - A * H ∈ W)
include matrix_linear_le_of_matrix_lem_2 hH norm_sum_eq_lem_28
theorem poly_iff_lem_26 (hX : val_lt_lem_128 (matrix_linear_exists_lem e T) (lo G X) ∈ W) (k : IsUnit (1 + e * X)) (Z : ArtinGaloisNs1088 G) : Z ∈ W.map (ev T') ↔
    ∃ ζ, val_lt_lem_128 (matrix_linear_exists_lem e T) (lo G ζ) ∈ W ∧ Z * (1 + e * X) = (1 - e - (T' - sum_iff_lem T) * e) * ζ := by
  refine ⟨?_, fun ⟨ζ, a, b⟩ => ⟨_, a, k.mul_left_injective ((matrix_linear_eq_of_mvpoly_poly_lem_364 u rel 0 0 ζ 0).trans (by simpa using b.symm))⟩⟩
  rintro ⟨A, hA, rfl⟩
  obtain ⟨a, b, c, d, rfl⟩ := artin_galois_exists_lem_84 u A
  exact ⟨_, move (W := W.comap (val_lt_lem_128 _)) (fun A p B q => Set.mem_of_eq_of_mem (s := W) (det_exists_lem_22 u A B) (matrix_linear_le_of_matrix_lem_2 _ p _ q))
    (fun A p => Set.mem_of_eq_of_mem (s := W) (det_exists_lem_22 u _ A) ((core_arithmetic_eq_lem_9248 u hH).symm ▸ norm_sum_eq_lem_28 _ p)) hA hX, matrix_linear_eq_of_mvpoly_poly_lem_364 u rel a b c d⟩
theorem matrix_linear_prop_of_mvpoly_poly_lem_16 (complexAnalyticDef_42 : e * e = e) (ce : sum_iff_lem e = e) (coreArithmeticDef_1054 : ∀ A ∈ W, sum_iff_lem A ∈ W) (h_lt_hyp_1960 : H' * matrix_linear_exists_lem e T' = matrix_linear_exists_lem e T' * CardStruct)
    (IsMatrixSumEqPred2 : ∀ ζ, ζ * (1 - e * sum_iff_lem X * e * X) + (1 - X * (e * sum_iff_lem X * e)) * ζ = 0 → ζ = 0) :
    H' - H ∈ W ↔ val_lt_lem_128 (matrix_linear_exists_lem e T) (lo G X) ∈ W := by
  have r := congrArg sum_iff_lem rel
  simp only [map_mul, map_sub, map_add, map_one, ce, matrix_linear_eq_lem_11950] at r
  have f : matrix_linear_exists_lem e T * fromBlocks 1 (e * sum_iff_lem X * e) X 1 =
      matrix_linear_exists_lem e T' * fromBlocks (1 + e * X) 0 0 (1 + e * sum_iff_lem X * e - (1 - e) * sum_iff_lem X * e) := by
    simp only [matrix_linear_exists_lem, fromBlocks_multiply, fromBlocks_inj]
    exact ⟨by linear_combination (norm := noncomm_ring) -rel,
      by linear_combination (norm := noncomm_ring) -r * e + (1 - sum_iff_lem T') * complexAnalyticDef_42 * sum_iff_lem X * e + (1 - sum_iff_lem T') * complexAnalyticDef_42 * sum_iff_lem X * e,
      by noncomm_ring, by linear_combination (norm := noncomm_ring) -complexAnalyticDef_42 * sum_iff_lem X * e - complexAnalyticDef_42 * sum_iff_lem X * e⟩
  have i := ((isUnit_iff_isUnit_det _).2 u).mul_right_injective
  have n' : ∀ A ∈ W.comap (val_lt_lem_128 (matrix_linear_exists_lem e T)), CardStruct * A - A * CardStruct ∈ W.comap (val_lt_lem_128 (matrix_linear_exists_lem e T)) :=
    fun A p => Set.mem_of_eq_of_mem (s := W) (det_exists_lem_22 u _ A) ((core_arithmetic_eq_lem_9248 u hH).symm ▸ norm_sum_eq_lem_28 _ p)
  obtain ⟨a, b, c, d, rfl⟩ := artin_galois_exists_lem_84 u H'
  rw [← core_arithmetic_eq_lem_9248 u hH, ← map_sub]
  refine matrix_linear_iff_lem_448 (W := W.comap (val_lt_lem_128 _)) (fun A p B q => Set.mem_of_eq_of_mem (s := W) (det_exists_lem_22 u A B) (matrix_linear_le_of_matrix_lem_2 _ p _ q)) n' (i ?_) IsMatrixSumEqPred2
    fun h => ?_
  · beta_reduce
    rw [← mul_assoc, ← matrix_eq_lem_942 u, mul_assoc, f, ← mul_assoc, h_lt_hyp_1960, ← mul_assoc, f, mul_assoc (matrix_linear_exists_lem e T'), mul_assoc (matrix_linear_exists_lem e T')]
    simp [fromBlocks_multiply]
  · obtain ⟨p, q, s, t, w⟩ := artin_galois_exists_lem_84 u (sum_iff_lem (val_lt_lem_128 (matrix_linear_exists_lem e T) (lo G X)))
    have z : fromBlocks p q s t * fromBlocks 0 0 0 1 = fromBlocks 0 (e * sum_iff_lem X * e) 0 ((1 - e) * sum_iff_lem X * e) := i (by
      have : matrix_linear_exists_lem e T * fromBlocks 0 0 0 1 = sum_iff_lem (matrix_linear_exists_lem e T) * fromBlocks 0 e 0 (1 - e) := by
        simp only [matrix_linear_exists_lem, matrix_linear_eq_lem_10652, fromBlocks_multiply, fromBlocks_inj, map_mul, map_sub, map_add, map_one, ce, matrix_linear_eq_lem_11950]
        exact ⟨by simp, by linear_combination (norm := noncomm_ring) (T - 1) * complexAnalyticDef_42, by simp,
          by linear_combination (norm := noncomm_ring) complexAnalyticDef_42⟩
      beta_reduce
      rw [← mul_assoc, ← matrix_eq_lem_942 u, w, mul_assoc, this, ← mul_assoc, ← map_mul, matrix_eq_lem_942 u]
      simp only [matrix_linear_exists_lem, lo, LinearMap.coe_mk, AddHom.coe_mk, matrix_linear_eq_lem_10652, fromBlocks_multiply, fromBlocks_inj, map_mul, map_sub, map_add,
        map_one, map_zero, ce, matrix_linear_eq_lem_11950]
      exact ⟨by simp, by linear_combination (norm := noncomm_ring) (sum_iff_lem T - 1) * complexAnalyticDef_42 * sum_iff_lem X * e, by simp,
        by linear_combination (norm := noncomm_ring) complexAnalyticDef_42 * sum_iff_lem X * e⟩)
    simp only [fromBlocks_multiply, fromBlocks_inj, mul_zero, zero_add, mul_one] at z
    exact z.2.1 ▸ (core_arithmetic_eq_lem_304 n' (show val_lt_lem_128 _ (fromBlocks p q s t) ∈ W from w.symm ▸ coreArithmeticDef_1054 _ h)).2
end

end OptimalSubvarieties.MatrixLinearNs368
