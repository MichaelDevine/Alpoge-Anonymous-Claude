import Proofs.LinearRecurrence.PureShimuraSubmodule162
import Proofs.TensorLiouville.NMatrixLinearLe

set_option autoImplicit false
noncomputable section
namespace PureShimura.ArtinGaloisNs2422
open Matrix Complex PureShimura.PolynomialRingsNs280

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) {R S : Type} [CommRing R] [CommRing S]
def matrixDef_478 (R : Type) [CommRing R] : IsPolynomialRingsEqPred490 n R →ₗ[R] CoreArithmeticNs1920 n R := Fintype.linearCombination R fun i => (L.c i).map Int.cast
theorem matrix_linear_eq_lem_7480 (x y : IsPolynomialRingsEqPred490 n R) : ad L R (x + y) = ad L R x + ad L R y := map_add (matrixDef_478 L R) x y
theorem matrix_linear_eq_lem_7996 (x y : IsPolynomialRingsEqPred490 n R) : ad L R (x - y) = ad L R x - ad L R y := map_sub (matrixDef_478 L R) x y
theorem matrix_linear_eq_zero_lem_1314 (c : R) (x : IsPolynomialRingsEqPred490 n R) : ad L R (c • x) = c • ad L R x := map_smul (matrixDef_478 L R) c x
theorem matrix_linear_eq_zero_lem_210 : ad L R 0 = 0 := map_zero (matrixDef_478 L R)
theorem matrix_sum_eq_lem_132 (φ : R →+* S) (x : IsPolynomialRingsEqPred490 n R) : (ad L R x).map φ = ad L S (φ ∘ x) := by
  ext i j; simp [ad, Matrix.sum_apply]
theorem matrix_linear_eq_lem_8840 (φ : R →+* S) (x y : IsPolynomialRingsEqPred490 n R) : ad L S (φ ∘ x) *ᵥ (φ ∘ y) = φ ∘ (ad L R x *ᵥ y) :=
  funext fun i => by rw [← matrix_sum_eq_lem_132]; exact (φ.map_mulVec _ _ i).symm
theorem det_sum_eq_of_matrix_lem (x y : IsPolynomialRingsEqPred490 n R) : ad L R x *ᵥ y = -(ad L R y *ᵥ x) := by
  ext k
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Finset.sum_mul,
    Pi.neg_apply, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [L.alt i j k]; push_cast; ring
theorem matrix_linear_eq_lem_128 (x y : IsPolynomialRingsEqPred490 n R) : ad L R (ad L R x *ᵥ y) = ad L R x * ad L R y - ad L R y * ad L R x := by
  have h : ∀ i j, (L.c i).map (Int.cast : ℤ → R) * (L.c j).map Int.cast - (L.c j).map Int.cast * (L.c i).map Int.cast =
      ∑ k, (L.c i k j : R) • (L.c k).map Int.cast := fun i j => by
    have := congrArg (Int.castRingHom R).mapMatrix (L.jac i j)
    simp only [map_sub, map_mul, map_sum, map_zsmul] at this
    simp only [Int.cast_smul_eq_zsmul]
    exact this
  have e : ∀ x y : IsPolynomialRingsEqPred490 n R, ad L R x * ad L R y = ∑ i, ∑ j, (x i * y j) • ((L.c i).map Int.cast * (L.c j).map Int.cast) :=
    fun x y => by simp only [ad, Finset.sum_mul_sum, smul_mul_smul_comm]
  rw [e, e, Finset.sum_comm (f := fun i j => (y i * x j) • _)]
  simp only [mul_comm (y _), ← Finset.sum_sub_distrib, ← smul_sub, h, Finset.smul_sum, smul_smul]
  simp only [ad, mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, Finset.sum_mul,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine (Finset.sum_congr rfl fun j _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  simp only [mul_right_comm]

theorem matrix_linear_mem_lem_1346 {U U' : MatrixLinearNs1520 n} {W : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)} (h : ∀ a ∈ U, ∀ b ∈ U', matrix_linear_prop_of_prime_lem_26 (ad L ℚ a *ᵥ b) ∈ W) {x y : IsPolynomialRingsEqPred490 n ℝ}
    (hx : x ∈ matrixLinearDef_666 U) (hy : y ∈ matrixLinearDef_666 U') : ad L ℝ x *ᵥ y ∈ W :=
  by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, rfl⟩ := hx
    refine (Submodule.span_le (p := W.comap (ad L ℝ (matrix_linear_prop_of_prime_lem_26 a)).mulVecLin)).2 ?_ hy
    rintro _ ⟨b, hb, rfl⟩
    have e : ad L ℝ (matrix_linear_prop_of_prime_lem_26 a) *ᵥ matrix_linear_prop_of_prime_lem_26 b = matrix_linear_prop_of_prime_lem_26 (ad L ℚ a *ᵥ b) := matrix_linear_eq_lem_8840 L (Rat.castHom ℝ) a b
    rw [SetLike.mem_coe, Submodule.mem_comap, mulVecLin_apply, e]
    exact h a ha b hb
  | zero => rw [matrix_linear_eq_zero_lem_210, zero_mulVec]; exact zero_mem _
  | add _ _ _ _ a b => rw [matrix_linear_eq_lem_7480, add_mulVec]; exact add_mem a b
  | smul _ _ _ a => rw [matrix_linear_eq_zero_lem_1314, smul_mulVec]; exact W.smul_mem _ a
theorem submodule_iff_lem_134 {U U' : MatrixLinearNs1520 n} (h : U ≤ U') : matrixLinearDef_666 U ≤ matrixLinearDef_666 U' := Submodule.span_mono (Set.image_mono h)
theorem submodule_iff_lem_144 {U : MatrixLinearNs1520 n} {x : IsPolynomialRingsEqPred490 n ℚ} (h : x ∈ U) : matrix_linear_prop_of_prime_lem_26 x ∈ matrixLinearDef_666 U := Submodule.subset_span ⟨x, h, rfl⟩
end

variable {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {x y : IsPolynomialRingsEqPred490 D.n ℝ} {u ξ η : IsPolynomialRingsEqPred490 D.n ℂ} {a b : ℂ} {N : ℕ} {v : CoreArithmeticNs1920 D.n ℤ}

theorem artin_galois_iff_lem_332 (h : y ∈ D.X) : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ h
theorem matrix_linear_exists_lem_634 (h : D.ConvexMeasureNs1540 U y) : D.ArtinGaloisNs1668 U y :=
  ⟨h.1, h.2.1, fun _ hx => matrix_linear_mem_lem_1346 D.L (fun a u b w => submodule_iff_lem_144 (h.2.1 a u b w)) h.2.2 (submodule_iff_lem_144 hx)⟩
theorem matrix_linear_mem_lem_1070 (h : D.ArtinGaloisNs1668 U y) (hx : x ∈ matrixLinearDef_666 U) : ad D.L ℝ y *ᵥ x ∈ matrixLinearDef_666 U :=
  (Submodule.span_le (p := (matrixLinearDef_666 U).comap (ad D.L ℝ y).mulVecLin)).2 (Set.forall_mem_image.2 h.2.2) hx

theorem artin_galois_iff_lem_678 (core_arithmetic_le_lem_6338 : F.MatrixLinearNs992) (val_fld_3436 : F.MatrixLinearNs2856) (h : D.ConvexMeasureNs1540 U y) (hx : D.ArtinGaloisNs1668 U x) : x ∈ D.submoduleAbsDef U y := by
  have n1 := matrix_linear_exists_lem_634 h
  have polynomial_rings_not_lem_24 := (core_arithmetic_le_lem_6338 D U y n1).2.2.2.1
  obtain ⟨a, a1, a2⟩ := (core_arithmetic_le_lem_6338 D U x hx).2.2.1
  have z : ∀ a ∈ U, ∀ b ∈ D.cen U, ad D.L ℚ a *ᵥ b = 0 := fun a u b w =>
    (Submodule.mem_iInf _).1 ((Submodule.mem_iInf _).1 w a) u
  have s : matrixLinearDef_666 (U ⊔ D.cen U) ≤ matrixLinearDef_666 U ⊔ matrixLinearDef_666 (D.cen U) := Submodule.span_le.2 (Set.forall_mem_image.2 fun c w => by
    obtain ⟨p, p1, q, witt_subspace_eq_lem_336, rfl⟩ := Submodule.mem_sup.1 w
    exact Submodule.mem_sup.2 ⟨_, submodule_iff_lem_144 p1, _, submodule_iff_lem_144 witt_subspace_eq_lem_336, funext fun i => (Rat.cast_add _ _).symm⟩)
  refine (((val_fld_3436 D U y n1).2.1 (U ⊔ D.cen U) ⟨h.1, fun c w c' w' => ?_, fun c w => ?_⟩ fun c w =>
    ⟨w.1, submodule_iff_lem_134 le_sup_left w.2⟩).2 (Nat.div_le_div_right (Submodule.finrank_mono fun c w => ⟨?_, w.2⟩))).ge ⟨hx.1, ?_⟩
  · obtain ⟨p, p1, q, witt_subspace_eq_lem_336, rfl⟩ := Submodule.mem_sup.1 w
    obtain ⟨p', p2, q', core_arithmetic_exists_lem_182, rfl⟩ := Submodule.mem_sup.1 w'
    rw [matrix_linear_eq_lem_7480, add_mulVec, mulVec_add, mulVec_add, z p p1 q' core_arithmetic_exists_lem_182, det_sum_eq_of_matrix_lem _ q p', z p' p2 q witt_subspace_eq_lem_336, neg_zero, add_zero, zero_add]
    exact Submodule.add_mem_sup (h.2.1 p p1 p' p2) (polynomial_rings_not_lem_24.2.1 q witt_subspace_eq_lem_336 q' core_arithmetic_exists_lem_182)
  · obtain ⟨p, p1, q, witt_subspace_eq_lem_336, e⟩ := Submodule.mem_sup.1 (s (submodule_iff_lem_144 w))
    rw [← e, mulVec_add]
    exact add_mem (submodule_iff_lem_134 le_sup_left (matrix_linear_mem_lem_1070 n1 p1)) (submodule_iff_lem_134 le_sup_right (matrix_linear_mem_lem_1070 polynomial_rings_not_lem_24 witt_subspace_eq_lem_336))
  · obtain ⟨p, p1, q, witt_subspace_eq_lem_336, e⟩ := Submodule.mem_sup.1 (s w.1)
    obtain ⟨t, rfl⟩ := w.2
    have core_arithmetic_exists_lem_182 : ad D.L ℝ y *ᵥ q = 0 := matrix_linear_mem_lem_1346 D.L (W := ⊥) (fun a u b w => by
      rw [z a u b w]; exact funext fun _ => Rat.cast_zero) h.2.2 witt_subspace_eq_lem_336
    have := congrArg (fun c => ad D.L ℝ y *ᵥ (ad D.L ℝ y *ᵥ c)) e
    simp only [mulVec_add, core_arithmetic_exists_lem_182, add_zero, mulVecLin_apply] at this
    rw [mulVec_mulVec t, mulVec_mulVec t, ← pow_three, (artin_galois_iff_lem_332 h.1).1, neg_mulVec] at this
    exact neg_mem_iff.1 (this ▸ matrix_linear_mem_lem_1070 n1 (matrix_linear_mem_lem_1070 n1 p1))
  · rw [← sub_add_sub_cancel x a y]
    exact add_mem (submodule_iff_lem_134 le_sup_right a2) (submodule_iff_lem_134 le_sup_left (sub_mem a1 h.2.2))

def computable_eq_lem_48 (N : ℕ) (v : CoreArithmeticNs1920 D.n ℂ) : CoreArithmeticNs1920 D.n ℂ := (N : ℂ) • 1 - v

theorem suppSumDef (v : CoreArithmeticNs1920 D.n ℤ) {R : Type} [CommRing R] (x : IsPolynomialRingsEqPred490 D.n R) :
    v.map Int.cast *ᵥ x = ∑ j, x j • fun i => (((v *ᵥ Pi.single j 1) i : ℤ) : R) := by
  ext i; simp [mulVec, dotProduct, Pi.single_apply, mul_comm]

theorem submodule_ne_zero_lem_28 (h : D.MatrixLinearNs80 U N v) (e : computable_eq_lem_48 N (v.map Int.cast) *ᵥ ξ = 0) : ξ ∈ core_arithmetic_le_lem U := by
  rw [computable_eq_lem_48, sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero, suppSumDef] at e
  rw [← (core_arithmetic_le_lem U).smul_mem_iff (show (N : ℂ) ≠ 0 from Nat.cast_ne_zero.2 h.1.ne'), e]
  exact sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span 
    ⟨_, (h.2 (Pi.single j 1)).1, funext fun i => by simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, submoduleDef_248]⟩)

theorem matrix_linear_exists_lem_74 (h : D.MatrixLinearNs80 U N v) (hy : D.ArtinGaloisNs1668 U y) (hx : x ∈ matrixLinearDef_666 U) : computable_eq_lem_48 N (v.map Int.cast) *ᵥ mvpoly_poly_eq_lem_10 x = 0 := by
  obtain ⟨r, hr⟩ : ∃ r, r = (N : ℝ) • x - v.map Int.cast *ᵥ x := ⟨_, rfl⟩
  have r1 : r ∈ matrixLinearDef_666 U := by
    rw [hr, suppSumDef]
    exact sub_mem (Submodule.smul_mem _ _ hx) (sum_mem fun j _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, (h.2 (Pi.single j 1)).1, funext fun i => by simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248]⟩))
  have r2 : ∀ z ∈ matrixLinearDef_666 U, r ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ z = 0 := fun z hz => (Submodule.span_le (p := LinearMap.ker
    ((dotProductBilin ℝ ℝ r).comp (matrix_linear_mem_lem_2370 D.L ℝ).mulVecLin))).2 (Set.forall_mem_image.2 fun c w => by
      have e : r = ∑ j, x j • matrix_linear_prop_of_prime_lem_26 ((N : ℚ) • submoduleDef_248 (Pi.single j 1) - submoduleDef_248 (v *ᵥ Pi.single j 1)) := by
        rw [hr, suppSumDef]; ext i; simp [matrix_linear_prop_of_prime_lem_26, submoduleDef_248, mul_sub, Pi.single_apply, apply_ite (Rat.cast : ℚ → ℝ), mul_comm]
      change r ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 c = 0
      rw [e, sum_dotProduct]
      refine Finset.sum_eq_zero fun j _ => (smul_dotProduct _ _ _).trans (smul_eq_zero_of_right _ ?_)
      have := (h.2 (Pi.single j 1)).2 c w
      generalize (N : ℚ) • submoduleDef_248 (Pi.single j 1) - submoduleDef_248 (v *ᵥ Pi.single j 1) = t at this ⊢
      simp only [dotProduct, mulVec, matrix_linear_prop_of_prime_lem_26, matrix_linear_mem_lem_2370, of_apply] at this ⊢
      exact_mod_cast this) hz
  have abelianHeightsDef_526 : r = 0 := by_contra fun e => ((artin_galois_iff_lem_332 hy.1).2.dotProduct_mulVec_pos e).ne' (by
    rw [neg_mulVec, ← mulVec_mulVec, dotProduct_neg, star_trivial, r2 _, neg_zero]
    rw [add_mulVec, one_mulVec, smul_mulVec, sq, ← mulVec_mulVec]
    exact add_mem r1 (Submodule.smul_mem _ _ (matrix_linear_mem_lem_1070 hy (matrix_linear_mem_lem_1070 hy r1))))
  rw [computable_eq_lem_48, sub_mulVec, smul_mulVec, one_mulVec]
  ext i
  have := congrFun (hr.symm.trans abelianHeightsDef_526) i
  simp only [mulVec, dotProduct, mvpoly_poly_eq_lem_10, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_apply, Pi.zero_apply] at this ⊢
  exact_mod_cast this

theorem matrix_eq_lem_994 (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.artinGaloisDef_152 y = ofRealHom.mapMatrix (ad D.L ℝ y) := (matrix_sum_eq_lem_132 D.L ofRealHom y).symm

theorem matrix_linear_eq_lem_3054 (artinGaloisDef_260 : PureShimura.N.IsArtinGaloisExistsPred448) (hx : x ∈ D.X) (h : D.WittSubspacePointsNs4 (v.map Int.cast) x) :
    computable_eq_lem_48 N (v.map Int.cast) * D.artinGaloisDef_152 x = D.artinGaloisDef_152 x * computable_eq_lem_48 N (v.map Int.cast) := by
  have e : ofRealHom.mapMatrix (v.map (Int.cast : ℤ → ℝ)) = v.map Int.cast := by ext i j; simp
  have := congrArg ofRealHom.mapMatrix (((artinGaloisDef_260 D).2.2 x hx).2.2.1 (v.map Int.cast) ((congrArg (D.WittSubspacePointsNs4 · x) e).mpr h))
  rw [map_mul, map_mul, e, ← matrix_eq_lem_994] at this
  rw [computable_eq_lem_48, sub_mul, mul_sub, this, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]

def ConvexMeasureNs1494 (y : IsPolynomialRingsEqPred490 D.n ℝ) (a : ℂ) (u : IsPolynomialRingsEqPred490 D.n ℂ) : Prop := D.artinGaloisDef_152 y *ᵥ u = a • u

theorem convexMeasureDef_696 (h : y ∈ D.X) : D.artinGaloisDef_152 y * (D.artinGaloisDef_152 y * D.artinGaloisDef_152 y) = -D.artinGaloisDef_152 y := by
  rw [← pow_three, matrix_eq_lem_994, ← map_pow, (artin_galois_iff_lem_332 h).1, map_neg]
theorem matrix_linear_eq_lem_12860 (h : y ∈ D.X) : D.artinGaloisDef_152 y * D.pm y = -I • D.pm y ∧ D.pm y * D.artinGaloisDef_152 y = -I • D.pm y ∧
    D.artinGaloisDef_152 y * D.mvpoly_poly_coeff_ne_zero_lem y = I • D.mvpoly_poly_coeff_ne_zero_lem y := by
  simp only [pm, mvpoly_poly_coeff_ne_zero_lem, sq, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_add, mul_neg, mul_assoc, convexMeasureDef_696 h]
  refine ⟨?_, ?_, ?_⟩ <;> match_scalars <;> first | ring1 | linear_combination (1 / 2) * I_mul_I
theorem matrix_linear_mem_lem_204 (h : y ∈ D.X) (u : IsPolynomialRingsEqPred490 D.n ℂ) : ConvexMeasureNs1494 y (-I) (D.pm y *ᵥ u) := by
  rw [ConvexMeasureNs1494, mulVec_mulVec, (matrix_linear_eq_lem_12860 h).1, smul_mulVec]
theorem matrix_linear_eq_lem_9022 (h : y ∈ D.X) (u : IsPolynomialRingsEqPred490 D.n ℂ) : ConvexMeasureNs1494 y I (D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ u) := by
  rw [ConvexMeasureNs1494, mulVec_mulVec, (matrix_linear_eq_lem_12860 h).2.2, smul_mulVec]
theorem ConvexMeasureNs1494.smul (h : ConvexMeasureNs1494 y a u) (c : ℂ) : ConvexMeasureNs1494 y a (c • u) := by rw [ConvexMeasureNs1494, mulVec_smul, h, smul_comm]
theorem ConvexMeasureNs1494.mvpoly_poly_eq_lem_14 (h : ConvexMeasureNs1494 y a u) : ConvexMeasureNs1494 y a (-u) := by rw [ConvexMeasureNs1494, mulVec_neg, h, smul_neg]
theorem ConvexMeasureNs1494.pm (h : ConvexMeasureNs1494 y a u) (e : I * a = a * a) : D.pm y *ᵥ u = 0 := by
  rw [PolynomialRingsNs280.pm, smul_mulVec, sub_mulVec, smul_mulVec, sq, ← mulVec_mulVec, h, mulVec_smul, h, smul_smul, smul_smul, e,
    sub_self, smul_zero]
theorem ConvexMeasureNs1494.shift (h : ConvexMeasureNs1494 y a ξ) : D.artinGaloisDef_152 y * ad D.L ℂ ξ = ad D.L ℂ ξ * D.artinGaloisDef_152 y + a • ad D.L ℂ ξ := by
  rw [← matrix_linear_eq_zero_lem_1314, ← h, artinGaloisDef_152, matrix_linear_eq_lem_128, add_sub_cancel]
theorem ConvexMeasureNs1494.matrix_linear_le_of_matrix_lem_2 (h : ConvexMeasureNs1494 y a ξ) (h' : ConvexMeasureNs1494 y b u) : ConvexMeasureNs1494 y (a + b) (ad D.L ℂ ξ *ᵥ u) := by
  rw [ConvexMeasureNs1494, mulVec_mulVec, h.shift, add_mulVec, ← mulVec_mulVec, h', mulVec_smul, smul_mulVec, add_smul, add_comm]
theorem ConvexMeasureNs1494.mvpoly_poly_eq_lem_20 (hy : y ∈ D.X) (k : ℤ) (h : ConvexMeasureNs1494 y a u) (e : a = k * I) (e' : k - k ^ 3 ≠ 0) : u = 0 := by
  have := congrArg (· *ᵥ u) (convexMeasureDef_696 hy)
  simp only [← mulVec_mulVec, neg_mulVec, show D.artinGaloisDef_152 y *ᵥ u = a • u from h, mulVec_smul, smul_smul] at this
  rw [eq_neg_iff_add_eq_zero, ← add_smul] at this
  refine (smul_eq_zero.1 this).resolve_left fun z => mul_ne_zero (Int.cast_ne_zero.2 e') I_ne_zero ?_
  rw [e] at z
  push_cast
  linear_combination z - k ^ 3 * I * I_mul_I
theorem matrix_linear_eq_zero_lem_1424 (y : IsPolynomialRingsEqPred490 D.n ℝ) : ConvexMeasureNs1494 y 0 (mvpoly_poly_eq_lem_10 y) :=
  (self_eq_neg.1 (det_sum_eq_of_matrix_lem D.L (mvpoly_poly_eq_lem_10 y) (mvpoly_poly_eq_lem_10 y))).trans (zero_smul ℂ (mvpoly_poly_eq_lem_10 y)).symm

theorem det_eq_lem_342 (hy : y ∈ D.X) {ζ : IsPolynomialRingsEqPred490 D.n ℂ} (h1 : ConvexMeasureNs1494 y (-I) ξ) (h2 : ConvexMeasureNs1494 y (-I) η) (h3 : ConvexMeasureNs1494 y (-I) ζ) :
    ad D.L ℂ ξ * (ad D.L ℂ η * ad D.L ℂ ζ) = 0 := ext_iff_mulVec.2 fun u => by
  have h0 : ConvexMeasureNs1494 y 0 ((1 + D.artinGaloisDef_152 y * D.artinGaloisDef_152 y) *ᵥ u) := by
    rw [ConvexMeasureNs1494, mulVec_mulVec, mul_add, convexMeasureDef_696 hy, mul_one, add_neg_cancel, zero_mulVec, zero_smul]
  have e : u = (1 + D.artinGaloisDef_152 y * D.artinGaloisDef_152 y) *ᵥ u + D.pm y *ᵥ u + D.mvpoly_poly_coeff_ne_zero_lem y *ᵥ u := by
    rw [← add_mulVec, ← add_mulVec, show 1 + D.artinGaloisDef_152 y * D.artinGaloisDef_152 y + D.pm y + D.mvpoly_poly_coeff_ne_zero_lem y = 1 by rw [PolynomialRingsNs280.pm, mvpoly_poly_coeff_ne_zero_lem, sq]; module,
      one_mulVec]
  rw [zero_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, e]
  simp only [mulVec_add]
  rw [(h1.matrix_linear_le_of_matrix_lem_2 (h2.matrix_linear_le_of_matrix_lem_2 (h3.matrix_linear_le_of_matrix_lem_2 h0))).mvpoly_poly_eq_lem_20 hy (-3) (by push_cast; ring) (by norm_num),
    (h1.matrix_linear_le_of_matrix_lem_2 (h2.matrix_linear_le_of_matrix_lem_2 (h3.matrix_linear_le_of_matrix_lem_2 (matrix_linear_mem_lem_204 hy u)))).mvpoly_poly_eq_lem_20 hy (-4) (by push_cast; ring) (by norm_num),
    (h1.matrix_linear_le_of_matrix_lem_2 (h2.matrix_linear_le_of_matrix_lem_2 (h3.matrix_linear_le_of_matrix_lem_2 (matrix_linear_eq_lem_9022 hy u)))).mvpoly_poly_eq_lem_20 hy (-2) (by push_cast; ring) (by norm_num), add_zero, add_zero]

theorem matrix_linear_eq_lem_9142 (hy : y ∈ D.X) (h1 : ConvexMeasureNs1494 y (-I) ξ) (h2 : ConvexMeasureNs1494 y (-I) η) : D.e2 (ξ + η) = D.e2 ξ * D.e2 η := by
  have c := matrix_linear_eq_lem_128 D.L η ξ
  rw [(h2.matrix_linear_le_of_matrix_lem_2 h1).mvpoly_poly_eq_lem_20 hy (-2) (by push_cast; ring) (by norm_num), matrix_linear_eq_zero_lem_210, eq_comm, sub_eq_zero] at c
  simp only [e2, matrix_linear_eq_lem_7480, sq, add_mul, mul_add, mul_one, one_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, c,
    det_eq_lem_342 hy h1 h1 h2, det_eq_lem_342 hy h1 h2 h2, mul_zero, smul_zero]
  module
theorem core_arithmetic_eq_zero_lem_140 (hy : y ∈ D.X) (h : ConvexMeasureNs1494 y (-I) ξ) : D.e2 (-ξ) * D.e2 ξ = 1 ∧ D.e2 ξ * D.e2 (-ξ) = 1 := by
  rw [← matrix_linear_eq_lem_9142 hy h.mvpoly_poly_eq_lem_14 h, ← matrix_linear_eq_lem_9142 hy h h.mvpoly_poly_eq_lem_14, neg_add_cancel, add_neg_cancel]
  simp [e2, matrix_linear_eq_zero_lem_210]
theorem matrix_linear_eq_lem_286 (ξ u : IsPolynomialRingsEqPred490 D.n ℂ) :
    D.e2 ξ *ᵥ u = u + ad D.L ℂ ξ *ᵥ u + (2 : ℂ)⁻¹ • ad D.L ℂ ξ *ᵥ (ad D.L ℂ ξ *ᵥ u) := by
  rw [e2, add_mulVec, add_mulVec, one_mulVec, smul_mulVec, sq, mulVec_mulVec]
theorem matrix_linear_eq_lem_8168 (h : ConvexMeasureNs1494 y (-I) ξ) : D.e2 ξ *ᵥ mvpoly_poly_eq_lem_10 y = mvpoly_poly_eq_lem_10 y + I • ξ := by
  have e : ad D.L ℂ ξ *ᵥ mvpoly_poly_eq_lem_10 y = I • ξ := (det_sum_eq_of_matrix_lem _ _ _).trans ((congrArg Neg.neg h).trans (by rw [neg_smul, neg_neg]))
  rw [matrix_linear_eq_lem_286, e, mulVec_smul, self_eq_neg.1 (det_sum_eq_of_matrix_lem D.L ξ ξ), smul_zero, smul_zero, add_zero]

end PureShimura.ArtinGaloisNs2422
