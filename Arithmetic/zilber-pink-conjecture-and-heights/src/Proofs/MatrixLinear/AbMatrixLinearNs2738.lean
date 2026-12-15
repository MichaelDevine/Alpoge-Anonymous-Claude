import Proofs.MatrixLinear.MatrixLinearNs1216MatrixLinearNs2678
import Proofs.MatrixLinear.MatrixLinearNs160CardAbsLe
import Proofs.MatrixLinear.GSubmoduleMem328
import Proofs.MatrixLinear.ComplexAnalyticNs108MatrixLinearEq

set_option autoImplicit false
noncomputable section
namespace PureShimura.MatrixLinearNs1216.Ab
open Matrix PureShimura.L PureShimura.PolynomialRingsNs280 PureShimura.MatrixLinearNs806.MatrixLinearNs160 Filter
open PureShimura.WittSubspaceNs26 (matrix_linear_eq_of_matrix_lem_974)
open MatrixLinearNs2372 (matrixMatrixDef_80)
open MatrixLinearNs2372.ComplexAnalyticNs108 (AbelianHeightsNs314 CoreArithmeticNs1746)
open MatrixLinearNs2372.ComplexAnalyticNs108.G (artin_galois_le_lem_50 norm_le_lem_362 artin_galois_le_lem_500 matrix_eq_lem_1328 matrix_eq_lem_958 matrix_iff_lem_2 core_arithmetic_le_lem_288 card_abs_le_of_matrix_lem_26 matrix_linear_eq_of_matrix_lem_1126 matrix_linear_lt_of_matrix_lem_10 matrix_linear_eq_of_matrix_lem_1168 matrixLinearDef_486 card_le_of_matrix_lem_12 matrix_eq_lem_2762
  matrix_eq_lem_998)
variable {n : ℕ} {D : PolynomialRingsNs280}

section
variable {X R : Type} [NormedField R] (w : X → ℝ → Prop) (m : X → ℝ)
def MatrixLinearNs2738 (A : X → CoreArithmeticNs1920 n R) : Prop := ∃ c : ℕ, ∀ x B, 2 ≤ B → w x B → AbelianHeightsNs314 (B ^ c * |m x|) (A x)
variable {w m} {A A' : X → CoreArithmeticNs1920 n R}
theorem MatrixLinearNs2738.convexMeasureDef_16 (K : ℝ) (c : ℕ) (h : ∀ x B, 2 ≤ B → w x B → AbelianHeightsNs314 (K * B ^ c * |m x|) (A x)) : MatrixLinearNs2738 w m A :=
  (core_arithmetic_le_lem_288 K c).imp fun _ k x B b p => artin_galois_le_lem_50 (h x B b p) (mul_le_mul_of_nonneg_right (k B b) (abs_nonneg _))
theorem MatrixLinearNs2738.ev : MatrixLinearNs2738 w m A → ∀ᶠ c : ℕ in atTop, ∀ x B, 2 ≤ B → w x B → AbelianHeightsNs314 (B ^ c * |m x|) (A x) := fun ⟨c, h⟩ =>
  (eventually_ge_atTop c).mono fun _ l x B b p => artin_galois_le_lem_50 (h x B b p)
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (one_le_two.trans b) l) (abs_nonneg _))
theorem MatrixLinearNs2738.core_arithmetic_mem_lem_6 : MatrixLinearNs2738 w 1 A → MatrixLinearNs2738 w m A' → MatrixLinearNs2738 w m fun x => A x * A' x := fun ⟨c, h⟩ ⟨c', h'⟩ =>
  .convexMeasureDef_16 (Fintype.card (Fin n)) (c + c') fun x B b p => artin_galois_le_lem_50 (norm_le_lem_362 (h x B b p) (h' x B b p))
    (le_of_eq (by rw [Pi.one_apply, abs_one]; ring))
theorem MatrixLinearNs2738.r : MatrixLinearNs2738 w m A → MatrixLinearNs2738 w 1 A' → MatrixLinearNs2738 w m fun x => A x * A' x := fun ⟨c, h⟩ ⟨c', h'⟩ =>
  .convexMeasureDef_16 (Fintype.card (Fin n)) (c + c') fun x B b p => artin_galois_le_lem_50 (norm_le_lem_362 (h x B b p) (h' x B b p))
    (le_of_eq (by rw [Pi.one_apply, abs_one]; ring))
theorem MatrixLinearNs2738.add (h : MatrixLinearNs2738 w m A) (k : MatrixLinearNs2738 w m A') : MatrixLinearNs2738 w m fun x => A x + A' x := (h.ev.and k.ev).exists.elim fun c e =>
  .convexMeasureDef_16 2 c fun x B b p => artin_galois_le_lem_50 (artin_galois_le_lem_500 (e.1 x B b p) (e.2 x B b p)) (le_of_eq (by ring))
theorem MatrixLinearNs2738.mvpoly_poly_eq_lem_14 (h : MatrixLinearNs2738 w m A) : MatrixLinearNs2738 w m fun x => -A x := h.imp fun _ e x B b p => matrix_eq_lem_1328 (e x B b p)
theorem MatrixLinearNs2738.mvpoly_poly_eq_lem_4 (h : MatrixLinearNs2738 w m A) : MatrixLinearNs2738 w m fun x => (A x)ᵀ := h.imp fun _ e x B b p => matrix_eq_lem_958 (e x B b p)
theorem MatrixLinearNs2738.core_arithmetic_prop_lem_12 (h : MatrixLinearNs2738 w m A) (k : MatrixLinearNs2738 w m A') : MatrixLinearNs2738 w m fun x => A x - A' x := by
  simpa only [sub_eq_add_neg] using h.add k.mvpoly_poly_eq_lem_14
theorem MatrixLinearNs2738.smul (r : R) : MatrixLinearNs2738 w m A → MatrixLinearNs2738 w m fun x => r • A x := fun ⟨c, h⟩ => .convexMeasureDef_16 ‖r‖ c fun x B b p i j =>
  (norm_mul_le r _).trans ((mul_le_mul_of_nonneg_left (h x B b p i j) (norm_nonneg r)).trans_eq (mul_assoc _ _ _).symm)
theorem MatrixLinearNs2738.const (C : CoreArithmeticNs1920 n R) : MatrixLinearNs2738 w 1 fun _ => C := (Finite.exists_le fun p : Fin n × Fin n => ‖C p.1 p.2‖).elim fun K h =>
  .convexMeasureDef_16 K 0 fun _ _ _ _ i j => (h (i, j)).trans_eq (by simp)
theorem MatrixLinearNs2738.polynomialRingsDef_42 (h : ∀ x B, w x B → AbelianHeightsNs314 B (A x)) : MatrixLinearNs2738 w 1 A := ⟨1, fun x B _ p => artin_galois_le_lem_50 (h x B p) (by simp)⟩
theorem MatrixLinearNs2738.wt (h : ∀ x B, w x B → AbelianHeightsNs314 (m x) (A x)) : MatrixLinearNs2738 w m A :=
  ⟨0, fun x B _ p => artin_galois_le_lem_50 (h x B p) (by rw [pow_zero, one_mul]; exact le_abs_self _)⟩
theorem MatrixLinearNs2738.matrix_linear_eventually_lem_2 {v : X → IsPolynomialRingsEqPred490 D.n R} (K : ℝ) (h : ∀ x B, 2 ≤ B → w x B → ‖v x‖ ≤ K * B) : MatrixLinearNs2738 w 1 fun x => ad D.L R (v x) := by
  obtain ⟨C, hC⟩ := Finite.exists_le fun p : Fin D.n × Fin D.n × Fin D.n => ‖(D.L.c p.1 p.2.1 p.2.2 : R)‖
  refine .convexMeasureDef_16 (D.n * (K * C)) 1 fun x B b p i j => ?_
  rw [ad, Matrix.sum_apply]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (K * B * C) fun l _ => (norm_mul_le (v x l) _).trans
    (mul_le_mul ((norm_le_pi_norm _ l).trans (h x B b p)) (hC (l, i, j)) (norm_nonneg _)
      ((norm_nonneg _).trans (h x B b p)))).trans_eq ?_)
  rw [Finset.card_fin, nsmul_eq_mul, Pi.one_apply, abs_one]
  ring
end

theorem matrix_eq_lem_284 (a b : CoreArithmeticNs1920 n ℤ) : submoduleDef_244 (a * b) = submoduleDef_244 a * submoduleDef_244 b := Matrix.map_mul (f := Int.castRingHom ℝ)
theorem core_arithmetic_eq_lem_23364 (a b : CoreArithmeticNs1920 n ℤ) : submoduleDef_244 (a - b) = submoduleDef_244 a - submoduleDef_244 b := Matrix.ext fun _ _ => Int.cast_sub _ _
theorem matrix_eq_lem_2916 : submoduleDef_244 (1 : CoreArithmeticNs1920 n ℤ) = 1 := Matrix.map_one _ Int.cast_zero Int.cast_one
theorem submodule_mem_lem_328 {Λ : Set (CoreArithmeticNs1920 n ℤ)} {y : CoreArithmeticNs1920 n ℤ} (h : y ∈ Λ) : submoduleDef_244 y ∈ submoduleDef_294 Λ := Submodule.subset_span ⟨y, h, rfl⟩
theorem matrix_linear_mem_of_submodule_lem_68 {W : Type} [AddCommGroup W] [Module ℝ W] {Λ : Set (CoreArithmeticNs1920 n ℤ)} (f : CoreArithmeticNs1920 n ℝ →ₗ[ℝ] W) (U : Submodule ℝ W)
    (h : ∀ y ∈ Λ, f (submoduleDef_244 y) ∈ U) : ∀ y ∈ submoduleDef_294 Λ, f y ∈ U := fun _ hy =>
  (Submodule.span_le (p := U.comap f)).2 (by rintro _ ⟨z, hz, rfl⟩; exact h z hz) hy
theorem matrix_linear_mem_lem_2478 {Λ : Set (CoreArithmeticNs1920 n ℤ)} {P Q : CoreArithmeticNs1920 n ℤ} (h : ∀ y ∈ Λ, P * y * Q ∈ Λ) : ∀ y ∈ submoduleDef_294 Λ, submoduleDef_244 P * y * submoduleDef_244 Q ∈ submoduleDef_294 Λ :=
  matrix_linear_mem_of_submodule_lem_68 (LinearMap.mulRight ℝ (submoduleDef_244 Q) ∘ₗ LinearMap.mulLeft ℝ (submoduleDef_244 P)) _ fun y hy => by
    have := submodule_mem_lem_328 (h y hy)
    rwa [matrix_eq_lem_284, matrix_eq_lem_284] at this
theorem submodule_eq_lem_40 {ι : Type} (x : ι → CoreArithmeticNs1920 n ℤ) : submoduleDef_294 (Set.range x) = Submodule.span ℝ (Set.range fun i => submoduleDef_244 (x i)) := by
  rw [submoduleDef_294, ← Set.range_comp]; rfl
theorem core_arithmetic_eq_lem_20202 (a b : IsPolynomialRingsEqPred490 D.n ℝ) (z : CoreArithmeticNs1920 D.n ℝ) : complexAnalyticDef_62 a b z = ad D.L ℝ a * z - z * ad D.L ℝ b := rfl
theorem core_arithmetic_eq_zero_lem_842 (a b a' b' : IsPolynomialRingsEqPred490 D.n ℝ) (z : CoreArithmeticNs1920 D.n ℝ) : complexAnalyticDef_62 (a - a') (b - b') z + complexAnalyticDef_62 a' b' z = complexAnalyticDef_62 a b z := by
  simp only [core_arithmetic_eq_lem_20202, matrix_linear_eq_lem_7996]; noncomm_ring

variable {U : MatrixLinearNs1520 D.n} {y : IsPolynomialRingsEqPred490 D.n ℝ} {N : ℕ} {v : CoreArithmeticNs1920 D.n ℤ} {γ : matrixLinearDef_768 D.n}
theorem det_eq_lem_170 : IsUnit (matrix_linear_mem_lem_2370 D.L ℝ).det := (det_ne_zero_lem_14 D.mem).isUnit
theorem matrix_linear_eq_lem_5840 (h : y ∈ D.X) : (D.exp_norm_exists_lem_6 y)⁻¹ = -(matrixDef_210 D.L y * (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹) := inv_eq_right_inv (by
  change -(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y) * _ = 1
  rw [neg_mul_neg, mul_assoc, ← mul_assoc (matrixDef_210 D.L y), matrix_linear_eq_lem_4560 (WittSubspaceNs26.matrix_mem_lem_114 h).1, one_mul, mul_nonsing_inv _ det_eq_lem_170])
theorem polynomialRingsDef_1072 (p : D.MatrixLinearNs80 U N v) (o : D.ArtinGaloisNs1668 U y) : matrixMatrixDef_80 v * matrixMatrixDef_80 v = (N : ℝ) • matrixMatrixDef_80 v := Matrix.ext_of_mulVec_single fun i => by
  rw [← mulVec_mulVec, core_arithmetic_ne_zero_lem_70 p o (submoduleAbsDef_2 p _), smul_mulVec]
theorem matrix_linear_iff_lem_208 (p : D.MatrixLinearNs80 U N v) (o : D.ArtinGaloisNs1668 U y) (x : IsPolynomialRingsEqPred490 D.n ℝ) :
    complexAnalyticDef_62 x x (submoduleDef_244 v) = 0 ↔ ∀ a ∈ U, ad D.L ℝ x *ᵥ matrix_linear_prop_of_prime_lem_26 a ∈ matrixLinearDef_666 U := by
  rw [core_arithmetic_eq_lem_20202, sub_eq_zero]
  change _ * matrixMatrixDef_80 v = matrixMatrixDef_80 v * _ ↔ _
  refine ⟨fun e a m => ((matrixLinearDef_666 U).smul_mem_iff (tensorLiouvilleDef_20 p).ne').1 ?_, fun h => ((isUnit_iff_isUnit_det _).2 det_eq_lem_170).mul_left_cancel
    (mvpoly_poly_coeff_eq_lem_76 fun u w => mul_left_cancel₀ (tensorLiouvilleDef_20 p).ne' ?_)⟩
  · rw [← mulVec_smul, ← core_arithmetic_ne_zero_lem_70 p o (submodule_iff_lem_144 m), mulVec_mulVec, e, ← mulVec_mulVec]
    exact submoduleAbsDef_2 p _
  · have s := fun w => matrix_linear_mem_of_submodule_lem_232 h _ (submoduleAbsDef_2 p w)
    simp only [← mulVec_mulVec]
    rw [← core_arithmetic_eq_lem_192 p u (s w), ← core_arithmetic_eq_lem_192 p u (submoduleAbsDef_2 p _), matrix_linear_eq_lem_2948 _ (matrixMatrixDef_80 v *ᵥ ad D.L ℝ x *ᵥ w), core_arithmetic_eq_lem_192 p _ (submoduleAbsDef_2 p u), matrix_eq_lem_1636 x w, mul_neg,
      ← core_arithmetic_eq_lem_192 p w (s u), ← matrix_eq_lem_1636, matrix_linear_eq_lem_2948]
theorem matrix_linear_eq_lem_64 (h : IsMatrixLinearEqPred634 D.L D.y₀ γ) (p : D.MatrixLinearNs80 U N v) : D.MatrixLinearNs80 (U.map (submoduleDef_162 γ).mulVecLin) N (γ.1 * v * γ⁻¹.1) := by
  refine ⟨p.1, fun a => ?_⟩
  obtain ⟨hb, o⟩ := p.2 (γ⁻¹.1 *ᵥ a)
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  generalize v *ᵥ γ⁻¹.1 *ᵥ a = b at hb o ⊢
  refine ⟨⟨_, hb, (matrix_linear_eq_of_matrix_lem_974 _ _).symm⟩, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  have e : (N : ℚ) • submoduleDef_248 a - submoduleDef_248 (γ.1 *ᵥ b) = artinGaloisDef_1108 ℚ γ *ᵥ ((N : ℚ) • submoduleDef_248 (γ⁻¹.1 *ᵥ a) - submoduleDef_248 b) := by
    rw [mulVec_sub, mulVec_smul, matrix_linear_eq_of_matrix_lem_974, matrix_linear_eq_of_matrix_lem_974, mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).1, one_mulVec]
  rw [e, ← o u hu, ← vecMul_transpose, ← dotProduct_mulVec]
  change _ ⬝ᵥ _ *ᵥ _ *ᵥ artinGaloisDef_1108 ℚ γ *ᵥ u = _
  rw [mulVec_mulVec, mulVec_mulVec, det_ne_zero_lem_166 h]

theorem matrix_linear_iff_of_submodule_lem_24 (lv : F.CanonicalHeights) : MatrixStruct20 := fun D => by
  have a : MatrixLinearNs2738 (fun (y : IsPolynomialRingsEqPred490 D.n ℝ) B => ‖y‖ ≤ B) 1 fun y => ad D.L ℝ y := .matrix_linear_eventually_lem_2 1 fun _ _ _ h => by rwa [one_mul]
  have t : MatrixLinearNs2738 (fun (y : IsPolynomialRingsEqPred490 D.n ℝ) B => ‖y‖ ≤ B) 1 fun y => matrixDef_210 D.L y := by
    simp only [matrixDef_210, pow_two]
    exact (MatrixLinearNs2738.const 1).add ((a.core_arithmetic_mem_lem_6 a).smul 2)
  obtain ⟨c, h, h'⟩ := (((MatrixLinearNs2738.const (matrix_linear_mem_lem_2370 D.L ℝ)).core_arithmetic_mem_lem_6 t).mvpoly_poly_eq_lem_14.ev.and (t.core_arithmetic_mem_lem_6 (.const (matrix_linear_mem_lem_2370 D.L ℝ)⁻¹)).mvpoly_poly_eq_lem_14.ev).exists
  obtain ⟨k, hk⟩ := core_arithmetic_le_lem_288 (Fintype.card (Fin D.n)) (c * 2)
  refine ⟨k, fun U y N v o p => ⟨fun B b q => ?_, matrix_linear_iff_lem_208 p o, fun γ m => matrix_linear_eq_lem_64 (((lv D 3).1 γ).1 m).1 p⟩⟩
  refine artin_galois_le_lem_50 (matrix_iff_lem_2.1 ((card_le_of_matrix_lem_12 (WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 o.1) (tensorLiouvilleDef_20 p) (matrix_linear_le_lem_512 p o) (polynomialRingsDef_1072 p o)).2 _ (h y B b q)
    (by rw [matrix_linear_eq_lem_5840 o.1]; exact h' y B b q))) (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hk B b) (tensorLiouvilleDef_20 p).le))
  rw [Pi.one_apply, abs_one]
  ring

theorem matrix_zmod_eq_zero_lem_2 {l : ℕ} {a b : CoreArithmeticNs1920 n ℤ} (h : Commute (H.matrix_linear_exists_lem_470 l a) (H.matrix_linear_exists_lem_470 l b)) : CoreArithmeticNs1746 l (a * b - b * a) := fun i j =>
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).1 (congrFun₂ (show (Int.castRingHom (ZMod l)).mapMatrix (a * b - b * a) = 0 by
    rw [map_sub, map_mul, map_mul]; exact sub_eq_zero.2 h) i j)
theorem sum_eq_lem_32 {W : CoreArithmeticNs1920 D.n ℝ} {δ : ℝ} (e : W * matrix_linear_mem_lem_2370 D.L ℝ = δ • 1) (h : y ∈ D.X) (u w : CoreArithmeticNs1920 D.n ℝ) :
    matrixLinearDef_486 W (matrix_linear_mem_lem_2370 D.L ℝ) u (matrixDef_210 D.L y * w * matrixDef_210 D.L y) = δ * (u * (D.exp_norm_exists_lem_6 y)⁻¹ * wᵀ * D.exp_norm_exists_lem_6 y).trace := by
  have s1 : (matrixDef_210 D.L y)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ = -D.exp_norm_exists_lem_6 y := by
    rw [← IsMatrixSumEqPred2 h]
    change _ = -(-(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y))ᵀ
    rw [transpose_neg, neg_neg, transpose_mul, matrix_eq_zero_lem_248]
  have s2 : W * (matrixDef_210 D.L y)ᵀ = -(δ • (D.exp_norm_exists_lem_6 y)⁻¹) := by
    rw [← mul_nonsing_inv_cancel_right _ (matrixDef_210 D.L y)ᵀ det_eq_lem_170, s1, matrix_linear_eq_lem_5840 h, smul_neg, neg_neg]
    change _ * (-(-(matrix_linear_mem_lem_2370 D.L ℝ * matrixDef_210 D.L y)) * _) = _
    rw [neg_neg, ← mul_assoc, ← mul_assoc, e, smul_mul_assoc, one_mul, smul_mul_assoc]
  rw [MatrixLinearNs2372.ComplexAnalyticNs108.G.matrix_eq_lem_1482, show u * W * (matrixDef_210 D.L y * w * matrixDef_210 D.L y)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ =
    u * (W * (matrixDef_210 D.L y)ᵀ) * wᵀ * ((matrixDef_210 D.L y)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ) by simp only [transpose_mul, mul_assoc], s1, s2]
  simp only [mul_neg, neg_mul, neg_neg, mul_smul_comm, smul_mul_assoc, trace_smul, smul_eq_mul]
theorem matrix_linear_mem_lem_1356 {Λ : Set (CoreArithmeticNs1920 D.n ℤ)} (h : y ∈ D.X) (st : Stab (complexAnalyticDef_62 y y) Λ) {z : CoreArithmeticNs1920 D.n ℝ} (m : z ∈ submoduleDef_294 Λ) :
    matrixDef_210 D.L y * z * matrixDef_210 D.L y ∈ submoduleDef_294 Λ := by
  have k := (WittSubspaceNs26.matrix_mem_lem_114 h).1
  have a := st _ (st _ m)
  refine ((submoduleDef_294 Λ).smul_mem_iff (show ((3 : ℕ) : ℝ) ≠ 0 by norm_num)).1 ?_
  rw [Nat.cast_smul_eq_nsmul]
  convert add_mem (nsmul_mem m 3) (nsmul_mem (add_mem (st _ (st _ a)) (nsmul_mem a 4)) 2) using 1
  simp only [core_arithmetic_eq_lem_20202, matrixDef_210, two_smul ℝ]
  generalize ad D.L ℝ y = A at k
  linear_combination (norm := noncomm_ring) 8 * k * z * A + 8 * A * z * k - 2 * A * k * z - 2 * z * A * k

theorem matrix_linear_eq_lem_8946 : IsLinIndepExistsPred6 := fun D => by
  let W := (matrix_linear_mem_lem_2370 D.L ℤ).det • (matrix_linear_mem_lem_2370 D.L ℤ).adjugate
  obtain ⟨e, he⟩ := (((MatrixLinearNs2738.polynomialRingsDef_42 (w := fun (p : CoreArithmeticNs1920 D.n ℝ × CoreArithmeticNs1920 D.n ℝ) B => AbelianHeightsNs314 B p.1 ∧ AbelianHeightsNs314 B p.2) fun _ _ => And.left).core_arithmetic_mem_lem_6
    (.const (submoduleDef_244 W))).core_arithmetic_mem_lem_6 (MatrixLinearNs2738.polynomialRingsDef_42 fun _ _ => And.right).mvpoly_poly_eq_lem_4).core_arithmetic_mem_lem_6 (.const (matrix_linear_mem_lem_2370 D.L ℝ))
  obtain ⟨c, hc⟩ := core_arithmetic_le_lem_288 ((D.n * D.n : ℕ) * ((D.n * D.n).factorial * ((D.n : ℝ) + 1) ^ (D.n * D.n))) (2 + e * (D.n * D.n))
  have δ0 : 0 < ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℝ) ^ 2 := sq_pos_iff.2 ((Int.cast_det _).trans_ne (det_ne_zero_lem_14 (R := ℝ) D.mem))
  have h_step_hyp_40694 : submoduleDef_244 W * matrix_linear_mem_lem_2370 D.L ℝ = ((matrix_linear_mem_lem_2370 D.L ℤ).det : ℝ) ^ 2 • 1 := (matrix_eq_lem_284 W (matrix_linear_mem_lem_2370 D.L ℤ)).symm.trans (by
    rw [smul_mul_assoc, adjugate_mul, sq, mul_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, ← matrix_eq_lem_2916]
    exact (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _).trans (congrArg _ (map_zsmul (Int.castRingHom ℝ).mapMatrix _ _)))
  have complexAnalyticDef_134 : ∀ a b, ((a * W * bᵀ * matrix_linear_mem_lem_2370 D.L ℤ).trace : ℤ) = matrixLinearDef_486 (submoduleDef_244 W) (matrix_linear_mem_lem_2370 D.L ℝ) (submoduleDef_244 a) (submoduleDef_244 b) := fun a b => by
    rw [← card_abs_le_lem_106]
    change (submoduleDef_244 _).trace = _
    rw [matrix_eq_lem_284, matrix_eq_lem_284, matrix_eq_lem_284]
    rfl
  refine ⟨c, fun U y N v n x B o p hB hN hx li st => ?_⟩
  have hH := WittSubspaceNs26.matrix_linear_eq_zero_lem_1240 o.1
  have witt_subspace_eq_lem_336 := sum_eq_lem_32 h_step_hyp_40694 o.1
  have c0 : Commute (ad D.L ℝ y) (submoduleDef_244 v) := sub_eq_zero.1 ((matrix_linear_iff_lem_208 p o y).2 o.2.2)
  have c1 : matrixDef_210 D.L y * submoduleDef_244 v = submoduleDef_244 v * matrixDef_210 D.L y := (Commute.one_left _).add_left ((c0.pow_left 2).smul_left (2 : ℝ))
  let φ : Module.End ℝ (CoreArithmeticNs1920 D.n ℝ) := LinearMap.mulRight ℝ (submoduleDef_244 v) - LinearMap.mulLeft ℝ (submoduleDef_244 v)
  have hφ : ∀ z, φ (submoduleDef_244 z) = submoduleDef_244 (z * v - v * z) := fun z => by rw [core_arithmetic_eq_lem_23364, matrix_eq_lem_284, matrix_eq_lem_284]; rfl
  let CombinatoricsGraphNs1094 : Matrix (Fin n) (Fin n) ℤ := of fun i j => (x i * W * (x j)ᵀ * matrix_linear_mem_lem_2370 D.L ℤ).trace
  let h_matrix_hyp_2 : Matrix (Fin n) (Fin n) ℤ := of fun i j => ((x i * v - v * x i) * W * (x j * v - v * x j)ᵀ * matrix_linear_mem_lem_2370 D.L ℤ).trace
  have := MatrixLinearNs2372.ComplexAnalyticNs108.polynomial_rings_prop_of_mvpoly_poly_lem_702 _ (matrixLinearDef_486 (submoduleDef_244 W) (matrix_linear_mem_lem_2370 D.L ℝ)) (LinearMap.mulRight ℝ (matrixDef_210 D.L y) ∘ₗ LinearMap.mulLeft ℝ (matrixDef_210 D.L y)) φ n
    (fun i => submoduleDef_244 (x i)) (N ^ 2) ((Int.castRingHom ℝ).mapMatrix CombinatoricsGraphNs1094) ((Int.castRingHom ℝ).mapMatrix h_matrix_hyp_2)
    (fun u w => (witt_subspace_eq_lem_336 u w).trans ((congrArg _ (matrix_linear_eq_of_matrix_lem_1168 (matrix_linear_eq_of_matrix_lem_1126 hH.inv.posSemidef) (IsMatrixSumEqPred2 o.1) _ _)).trans (witt_subspace_eq_lem_336 w u).symm))
    (fun u hu => (mul_pos δ0 (matrix_linear_lt_of_matrix_lem_10 hH.inv hH hu)).trans_eq (witt_subspace_eq_lem_336 u u).symm)
    (LinearMap.ext fun z => by
      change matrixDef_210 D.L y * (z * submoduleDef_244 v - submoduleDef_244 v * z) * matrixDef_210 D.L y =
        matrixDef_210 D.L y * z * matrixDef_210 D.L y * submoduleDef_244 v - submoduleDef_244 v * (matrixDef_210 D.L y * z * matrixDef_210 D.L y)
      linear_combination (norm := noncomm_ring) -(matrixDef_210 D.L y * z * c1) - c1 * z * matrixDef_210 D.L y)
    (fun u => (witt_subspace_eq_lem_336 _ _).trans_le ((mul_le_mul_of_nonneg_left ((card_le_of_matrix_lem_12 hH (tensorLiouvilleDef_20 p) (matrix_linear_le_lem_512 p o) (polynomialRingsDef_1072 p o)).1 u) δ0.le).trans_eq
      ((mul_left_comm _ _ _).trans (congrArg _ (witt_subspace_eq_lem_336 u u).symm)))) li
    (fun i => submodule_eq_lem_40 x ▸ matrix_linear_mem_lem_1356 o.1 st (submodule_mem_lem_328 ⟨i, rfl⟩)) (fun i j => ⟨complexAnalyticDef_134 _ _, by rw [hφ, hφ]; exact complexAnalyticDef_134 _ _⟩)
  rcases this with h | ⟨h1, h2⟩
  · exact Or.inl fun z hz => sub_eq_zero.1 (matrix_linear_mem_of_submodule_lem_68 φ ⊥ (by rintro _ ⟨i, rfl⟩; exact h i) z hz)
  have e' : (((Int.castRingHom ℝ).mapMatrix CombinatoricsGraphNs1094).adjugate * (Int.castRingHom ℝ).mapMatrix h_matrix_hyp_2).trace =
      ((CombinatoricsGraphNs1094.adjugate * h_matrix_hyp_2).trace : ℤ) := by
    rw [← RingHom.map_adjugate, ← map_mul]; simp [trace]
  rw [e'] at h1 h2
  refine Or.inr ⟨(CombinatoricsGraphNs1094.adjugate * h_matrix_hyp_2).trace.natAbs, Int.natAbs_pos.2 (by exact_mod_cast h1), ?_, fun l hl => ?_⟩
  · rw [Nat.cast_natAbs, Int.cast_abs]
    refine h2.trans (le_trans ?_ (hc B hB))
    have hn : n ≤ D.n * D.n := by
      have := li.fintype_card_le_finrank
      rwa [Module.finrank_matrix, Module.finrank_self, mul_one, Fintype.card_fin, Fintype.card_fin] at this
    have mvpoly_poly_eq_lem_1986 : 1 ≤ B ^ e := one_le_pow₀ (by linarith)
    have hG : ∀ i j, |(Int.castRingHom ℝ).mapMatrix CombinatoricsGraphNs1094 i j| ≤ ((D.n : ℝ) + 1) * B ^ e := fun i j => by
      have := card_abs_le_of_matrix_lem_26 (he (submoduleDef_244 (x i), submoduleDef_244 (x j)) B hB ⟨matrix_iff_lem_2.2 (hx i), matrix_iff_lem_2.2 (hx j)⟩)
      rw [Pi.one_apply, abs_one, Fintype.card_fin] at this
      exact ((congrArg abs (complexAnalyticDef_134 (x i) (x j))).trans_le this).trans (by linarith)
    have hd := Matrix.det_le (abv := AbsoluteValue.abs) hG
    rw [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at hd
    have o : 1 ≤ ((D.n : ℝ) + 1) * B ^ e := one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_left D.n.cast_nonneg) mvpoly_poly_eq_lem_1986
    calc _ ≤ ((D.n * D.n : ℕ) : ℝ) * B ^ 2 * ((D.n * D.n).factorial * (((D.n : ℝ) + 1) * B ^ e) ^ (D.n * D.n)) := by
          gcongr
          refine hd.trans ?_
          gcongr
      _ = _ := by rw [mul_pow, ← pow_mul, pow_add]; ring
  · have t : ∀ {m} {A : CoreArithmeticNs1920 m ℤ}, CoreArithmeticNs1746 l A → (l : ℤ) ∣ A.trace := fun h => Finset.dvd_sum fun q _ => h q q
    exact Int.natCast_dvd.1 (t (matrix_eq_lem_2762 _ fun i j =>
      t (matrix_eq_lem_998 (matrix_eq_lem_998 (matrix_eq_lem_998 (matrix_zmod_eq_zero_lem_2 (hl i)) W) (x j * v - v * x j)ᵀ) (matrix_linear_mem_lem_2370 D.L ℤ))))

end PureShimura.MatrixLinearNs1216.Ab
