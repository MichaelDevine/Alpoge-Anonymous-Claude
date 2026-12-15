import Mathlib
import Proofs.MatrixLinear.BinaryPolynomialCoreArithmeticNs226
set_option autoImplicit false
noncomputable section
namespace PureShimura.BinaryPolynomial
open Matrix
open _root_.PureShimura.Lie (matrix_linear_le_of_matrix_lem_2)

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (R : Type) [CommRing R]

theorem matrix_linear_eq_lem_11692 (x x' : IsPolynomialRingsEqPred490 n R) : ad L R (x + x') = ad L R x + ad L R x' := by
  simp only [ad, Pi.add_apply, add_smul, Finset.sum_add_distrib]

theorem sum_eq_lem_74 (a : R) (x : IsPolynomialRingsEqPred490 n R) : ad L R (a • x) = a • ad L R x := by
  simp only [ad, Pi.smul_apply, smul_eq_mul, Finset.smul_sum, mul_smul]

theorem matrix_sum_eq_lem_56 (x : IsPolynomialRingsEqPred490 n R) (k j : Fin n) : ad L R x k j = ∑ i, x i * (L.c i k j : R) := by
  simp [ad, Matrix.sum_apply]

theorem sum_eq_lem_1710 (i j : Fin n) : (L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R) -
    (L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R) =
    ∑ k, (L.c i k j : R) • (L.c k).map (Int.cast : ℤ → R) := by
  ext a b
  have h := congrFun (congrFun (L.jac i j) a) b
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at h
  simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply]
  have h' := congrArg (Int.cast : ℤ → R) h
  push_cast at h'
  exact h'

theorem sum_eq_lem_1430 (x x' : IsPolynomialRingsEqPred490 n R) : ad L R x * ad L R x' =
    ∑ i, ∑ j, (x i * x' j) • ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)) := by
  unfold ad
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm]

theorem sum_eq_lem_1198 (x x' : IsPolynomialRingsEqPred490 n R) : ad L R (ad L R x *ᵥ x') = ad L R x * ad L R x' - ad L R x' * ad L R x := by
  have e2 : ad L R x' * ad L R x = ∑ i, ∑ j, (x i * x' j) • ((L.c j).map (Int.cast : ℤ → R) * (L.c i).map (Int.cast : ℤ → R)) := by
    rw [sum_eq_lem_1430, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (x' j)]
  have core_arithmetic_eq_lem_15176 : ∀ k, (ad L R x *ᵥ x') k = ∑ i, ∑ j, x i * x' j * (L.c i k j : R) := by
    intro k
    simp only [Matrix.mulVec, dotProduct, matrix_sum_eq_lem_56, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [sum_eq_lem_1430, e2, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib, ← smul_sub, sum_eq_lem_1710, Finset.smul_sum, smul_smul]
  have hd : ∀ v : IsPolynomialRingsEqPred490 n R, ad L R v = ∑ k, v k • (L.c k).map (Int.cast : ℤ → R) := fun v => rfl
  rw [hd (ad L R x *ᵥ x')]
  simp only [core_arithmetic_eq_lem_15176, Finset.sum_smul]
  exact Finset.sum_comm.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)

theorem matrix_linear_eq_lem_10168 (x x' : IsPolynomialRingsEqPred490 n R) : x ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ x' = (ad L R x * ad L R x').trace := by
  have ht : ∀ i j, ((L.c i).map (Int.cast : ℤ → R) * (L.c j).map (Int.cast : ℤ → R)).trace =
      (((L.c i * L.c j).trace : ℤ) : R) := by
    intro i j
    simp [Matrix.trace, Matrix.mul_apply]
  rw [sum_eq_lem_1430]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [ht]
  simp only [matrix_linear_mem_lem_2370, Matrix.of_apply]
  ring

theorem matrix_eq_lem_1694 (x x' : IsPolynomialRingsEqPred490 n R) : x ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ x' = x' ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ x := by
  rw [matrix_linear_eq_lem_10168, matrix_linear_eq_lem_10168, Matrix.trace_mul_comm]

theorem matrix_eq_lem_196 (x b c : IsPolynomialRingsEqPred490 n R) : x ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ (ad L R b *ᵥ c) = (ad L R x *ᵥ b) ⬝ᵥ matrix_linear_mem_lem_2370 L R *ᵥ c := by
  rw [matrix_linear_eq_lem_10168, matrix_linear_eq_lem_10168, sum_eq_lem_1198, sum_eq_lem_1198]
  simp only [mul_sub, sub_mul, Matrix.trace_sub, ← mul_assoc]
  rw [Matrix.trace_mul_cycle (ad L R x) (ad L R c) (ad L R b)]
end

theorem matrix_eq_lem_210 {n : ℕ} (L' : MatrixMatrixSumStruct n) (v x x' : IsPolynomialRingsEqPred490 n ℚ) : v ⬝ᵥ matrix_linear_mem_lem_2370 L' ℚ *ᵥ (x + x') = v ⬝ᵥ matrix_linear_mem_lem_2370 L' ℚ *ᵥ x + v ⬝ᵥ matrix_linear_mem_lem_2370 L' ℚ *ᵥ x' := by
  rw [Matrix.mulVec_add, dotProduct_add]

theorem matrix_linear_eq_lem_3650 {n : ℕ} (p q r : ℤ) (mvpoly_poly_eq_lem_1986 polynomial_rings_eq_lem_4406 polynomial_rings_eq_lem_3516 : IsPolynomialRingsEqPred490 n ℤ) :
    submoduleDef_248 (p • mvpoly_poly_eq_lem_1986 + q • polynomial_rings_eq_lem_4406 + r • polynomial_rings_eq_lem_3516) = (p : ℚ) • submoduleDef_248 mvpoly_poly_eq_lem_1986 + (q : ℚ) • submoduleDef_248 polynomial_rings_eq_lem_4406 + (r : ℚ) • submoduleDef_248 polynomial_rings_eq_lem_3516 := by
  ext i
  simp [submoduleDef_248]

theorem matrix_linear_prop_lem_1736 (D : PolynomialRingsNs280) (Z E U : MatrixLinearNs1520 D.n) (N N' N'' : ℕ)
    (matrix_linear_le_lem_2040 : ∀ a ∈ Z, ∀ b ∈ E, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ b = 0) (polynomial_rings_le_lem_1078 : ∀ a ∈ Z, ∀ b ∈ U, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ b = 0)
    (core_arithmetic_le_lem_1400 : ∀ a ∈ E, ∀ b ∈ U, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ b = 0)
    (IsConvexMeasureExistsPred82 : D.SchemesCurvesNs30 Z N) (hE : D.SchemesCurvesNs30 E N') (hU : D.SchemesCurvesNs30 U N'') : D.SchemesCurvesNs30 (Z ⊔ E ⊔ U) (N * N' * N'') := by
  obtain ⟨p1, f1⟩ := IsConvexMeasureExistsPred82
  obtain ⟨p2, f2⟩ := hE
  obtain ⟨core_arithmetic_ne_zero_lem_70, linear_recurrence_eq_lem_228⟩ := hU
  have s1 : ∀ a ∈ E, ∀ b ∈ Z, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [matrix_eq_lem_1694]; exact matrix_linear_le_lem_2040 b hb a ha
  have s2 : ∀ a ∈ U, ∀ b ∈ Z, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [matrix_eq_lem_1694]; exact polynomial_rings_le_lem_1078 b hb a ha
  have witt_subspace_eq_lem_2272 : ∀ a ∈ U, ∀ b ∈ E, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ b = 0 := fun a ha b hb => by rw [matrix_eq_lem_1694]; exact core_arithmetic_le_lem_1400 b hb a ha
  refine ⟨Nat.mul_pos (Nat.mul_pos p1 p2) core_arithmetic_ne_zero_lem_70, fun a => ?_⟩
  obtain ⟨mvpoly_poly_eq_lem_1986, m1, linear_recurrence_eq_lem_486⟩ := f1 a
  obtain ⟨polynomial_rings_eq_lem_4406, log_sum_prod_exists_lem, linear_recurrence_eq_lem_500⟩ := f2 a
  obtain ⟨polynomial_rings_eq_lem_3516, abelian_heights_eq_lem_2914, linear_recurrence_eq_lem_320⟩ := linear_recurrence_eq_lem_228 a
  refine ⟨((N' * N'' : ℕ) : ℤ) • mvpoly_poly_eq_lem_1986 + ((N * N'' : ℕ) : ℤ) • polynomial_rings_eq_lem_4406 + ((N * N' : ℕ) : ℤ) • polynomial_rings_eq_lem_3516, ?_, ?_⟩
  · rw [matrix_linear_eq_lem_3650]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_left m1)))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.mem_sup_right log_sum_prod_exists_lem))))
      (Submodule.smul_mem _ _ (Submodule.mem_sup_right abelian_heights_eq_lem_2914))
  · intro x hx
    obtain ⟨y, hy, contDef_48, hxu, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨xz, hxz, coreArithmeticDef_1180, hxe, rfl⟩ := Submodule.mem_sup.mp hy
    rw [matrix_linear_eq_lem_3650, matrix_eq_lem_210, matrix_eq_lem_210]
    have hz : (((N * N' * N'' : ℕ) : ℚ) • submoduleDef_248 a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • submoduleDef_248 mvpoly_poly_eq_lem_1986 + (((N * N'' : ℕ) : ℤ) : ℚ) • submoduleDef_248 polynomial_rings_eq_lem_4406 +
        (((N * N' : ℕ) : ℤ) : ℚ) • submoduleDef_248 polynomial_rings_eq_lem_3516)) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ xz = 0 := by
      have h1 := linear_recurrence_eq_lem_486 xz hxz
      have h2 := s1 _ log_sum_prod_exists_lem _ hxz
      have h3 := s2 _ abelian_heights_eq_lem_2914 _ hxz
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N' : ℚ) * N'') * h1
    have he : (((N * N' * N'' : ℕ) : ℚ) • submoduleDef_248 a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • submoduleDef_248 mvpoly_poly_eq_lem_1986 + (((N * N'' : ℕ) : ℤ) : ℚ) • submoduleDef_248 polynomial_rings_eq_lem_4406 +
        (((N * N' : ℕ) : ℤ) : ℚ) • submoduleDef_248 polynomial_rings_eq_lem_3516)) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ coreArithmeticDef_1180 = 0 := by
      have h1 := linear_recurrence_eq_lem_500 coreArithmeticDef_1180 hxe
      have h2 := matrix_linear_le_lem_2040 _ m1 _ hxe
      have h3 := witt_subspace_eq_lem_2272 _ abelian_heights_eq_lem_2914 _ hxe
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N : ℚ) * N'') * h1
    have hu : (((N * N' * N'' : ℕ) : ℚ) • submoduleDef_248 a - ((((N' * N'' : ℕ) : ℤ) : ℚ) • submoduleDef_248 mvpoly_poly_eq_lem_1986 + (((N * N'' : ℕ) : ℤ) : ℚ) • submoduleDef_248 polynomial_rings_eq_lem_4406 +
        (((N * N' : ℕ) : ℤ) : ℚ) • submoduleDef_248 polynomial_rings_eq_lem_3516)) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ contDef_48 = 0 := by
      have h1 := linear_recurrence_eq_lem_320 contDef_48 hxu
      have h2 := polynomial_rings_le_lem_1078 _ m1 _ hxu
      have h3 := core_arithmetic_le_lem_1400 _ log_sum_prod_exists_lem _ hxu
      simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul] at h1 ⊢
      rw [h2, h3]
      push_cast
      linear_combination ((N : ℚ) * N') * h1
    rw [hz, he, hu, add_zero, add_zero]

section
variable {n : ℕ}

def matrixLinearDef_424 (n : ℕ) : IsPolynomialRingsEqPred490 n ℚ →ₗ[ℚ] IsPolynomialRingsEqPred490 n ℝ where
  toFun := matrix_linear_prop_of_prime_lem_26
  map_add' x x' := by ext i; simp [matrix_linear_prop_of_prime_lem_26]
  map_smul' a x := by ext i; simp [matrix_linear_prop_of_prime_lem_26, Rat.smul_def]

theorem matrix_linear_eq_lem_11384 (x : IsPolynomialRingsEqPred490 n ℚ) : matrixLinearDef_424 n x = matrix_linear_prop_of_prime_lem_26 x := rfl

theorem submodule_eq_lem_206 (x : IsPolynomialRingsEqPred490 n ℚ) : matrix_linear_prop_of_prime_lem_26 x = algebraMap ℚ ℝ ∘ x := by
  funext i
  simp [matrix_linear_prop_of_prime_lem_26]

theorem submodule_eq_lem_322 (s : Set (IsPolynomialRingsEqPred490 n ℚ)) : matrixLinearDef_666 (Submodule.span ℚ s) = Submodule.span ℝ (matrix_linear_prop_of_prime_lem_26 '' s) := by
  unfold matrixLinearDef_666
  have h1 : (matrix_linear_prop_of_prime_lem_26 '' (Submodule.span ℚ s : Set (IsPolynomialRingsEqPred490 n ℚ))) = ((Submodule.span ℚ (matrixLinearDef_424 n '' s) : Submodule ℚ (IsPolynomialRingsEqPred490 n ℝ)) : Set (IsPolynomialRingsEqPred490 n ℝ)) := by
    rw [← Submodule.map_span]
    rfl
  rw [h1, Submodule.span_span_of_tower]
  try rfl

theorem finrank_eq_lem_62 (W : MatrixLinearNs1520 n) : Module.finrank ℝ (matrixLinearDef_666 W) = Module.finrank ℚ W := by
  let b := Module.finBasis ℚ W
  let v : Fin (Module.finrank ℚ W) → IsPolynomialRingsEqPred490 n ℚ := fun i => (b i : IsPolynomialRingsEqPred490 n ℚ)
  have core_arithmetic_eq_lem_15176 : LinearIndependent ℚ v := b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  have hv' : LinearIndependent ℝ (fun i => algebraMap ℚ ℝ ∘ v i) := linearIndependent_algebraMap_comp_iff.mpr core_arithmetic_eq_lem_15176
  have hW : Submodule.span ℚ (Set.range v) = W := by
    have : Set.range v = W.subtype '' Set.range b := by
      rw [← Set.range_comp]
      rfl
    rw [this, Submodule.span_image, b.span_eq, Submodule.map_subtype_top]
  have hr : matrixLinearDef_666 W = Submodule.span ℝ (Set.range fun i => algebraMap ℚ ℝ ∘ v i) := by
    conv_lhs => rw [← hW]
    rw [submodule_eq_lem_322, ← Set.range_comp]
    congr 1
  rw [hr, finrank_span_eq_card hv', Fintype.card_fin]

theorem submodule_le_lem_164 {A B : MatrixLinearNs1520 n} (h : A ≤ B) : matrixLinearDef_666 A ≤ matrixLinearDef_666 B :=
  Submodule.span_mono (Set.image_mono h)

theorem submodule_eq_lem_182 (A B : MatrixLinearNs1520 n) : matrixLinearDef_666 (A ⊔ B) = matrixLinearDef_666 A ⊔ matrixLinearDef_666 B := by
  refine le_antisymm ?_ (sup_le (submodule_le_lem_164 le_sup_left) (submodule_le_lem_164 le_sup_right))
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hx
  rw [← matrix_linear_eq_lem_11384, map_add]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨a, ha, rfl⟩) (Submodule.subset_span ⟨b, hb, rfl⟩)

theorem finrank_submodule_eq_lem_18 (A B : MatrixLinearNs1520 n) : matrixLinearDef_666 (A ⊓ B) = matrixLinearDef_666 A ⊓ matrixLinearDef_666 B := by
  refine Submodule.eq_of_le_of_finrank_eq (le_inf (submodule_le_lem_164 inf_le_left) (submodule_le_lem_164 inf_le_right)) ?_
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (matrixLinearDef_666 A) (matrixLinearDef_666 B)
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq A B
  rw [← submodule_eq_lem_182, finrank_eq_lem_62, finrank_eq_lem_62, finrank_eq_lem_62] at h1
  rw [finrank_eq_lem_62]
  omega

theorem finrank_submodule_mem_lem : matrixLinearDef_666 (⊤ : MatrixLinearNs1520 n) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_eq_lem_62, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun]
end

theorem matrix_linear_mem_lem_1712 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : D.Sub (D.submoduleDef_14 y) ∧ y ∈ matrixLinearDef_666 (D.submoduleDef_14 y) := by
  let S : Set (MatrixLinearNs1520 D.n) := {U | D.Sub U ∧ y ∈ matrixLinearDef_666 U}
  have top : (⊤ : MatrixLinearNs1520 D.n) ∈ S := ⟨fun _ _ _ _ => Submodule.mem_top, by rw [finrank_submodule_mem_lem]; exact Submodule.mem_top⟩
  obtain ⟨U₀, h0, artin_galois_exists_of_submodule_matrix_lem⟩ := (wellFounded_lt (α := MatrixLinearNs1520 D.n)).has_min S ⟨⊤, top⟩
  have key : ∀ U ∈ S, U₀ ≤ U := by
    intro U hU
    have hi : U₀ ⊓ U ∈ S := ⟨fun x hx x' hx' => ⟨h0.1 x hx.1 x' hx'.1, hU.1 x hx.2 x' hx'.2⟩,
      by rw [finrank_submodule_eq_lem_18]; exact ⟨h0.2, hU.2⟩⟩
    have : ¬ U₀ ⊓ U < U₀ := artin_galois_exists_of_submodule_matrix_lem _ hi
    have e : U₀ ⊓ U = U₀ := by
      by_contra coeff_ne_zero_of_val_lem
      exact this (lt_of_le_of_ne inf_le_left coeff_ne_zero_of_val_lem)
    rw [← e]
    exact inf_le_right
  have hm : D.submoduleDef_14 y = U₀ := le_antisymm (sInf_le h0) (le_sInf key)
  rw [hm]
  exact h0

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n) (R : Type) [CommRing R]

theorem matrix_eq_lem_594 (x x' : IsPolynomialRingsEqPred490 n R) : ad L R x *ᵥ x' = -(ad L R x' *ᵥ x) := by
  ext k
  simp only [Matrix.mulVec, dotProduct, matrix_sum_eq_lem_56, Pi.neg_apply, Finset.sum_mul, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [L.alt i j k]
  push_cast
  ring
end

theorem matrix_linear_eq_lem_2048 {n : ℕ} (L : MatrixMatrixSumStruct n) (x x' : IsPolynomialRingsEqPred490 n ℚ) :
    ad L ℂ (mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x)) *ᵥ mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x') = mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (ad L ℚ x *ᵥ x')) := by
  ext k
  simp only [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26, Matrix.mulVec, dotProduct, matrix_sum_eq_lem_56]
  push_cast
  rfl

theorem matrix_linear_eq_zero_lem_50 {n : ℕ} {x : IsPolynomialRingsEqPred490 n ℚ} (h : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 x) = 0) : x = 0 := by
  ext i
  have := congrFun h i
  simpa [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26] using this

theorem submodule_matrix_iff_lem_14 {D : PolynomialRingsNs280} {U : MatrixLinearNs1520 D.n} {z : IsPolynomialRingsEqPred490 D.n ℚ} : z ∈ D.cen U ↔ ∀ x ∈ U, ad D.L ℚ x *ᵥ z = 0 := by
  unfold PolynomialRingsNs280.cen
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, Matrix.mulVecLin_apply]

theorem matrix_linear_eq_zero_lem_1466 (D : PolynomialRingsNs280) (U : MatrixLinearNs1520 D.n) (e b : IsPolynomialRingsEqPred490 D.n ℚ) (he : e ∈ D.cen U) (hb : b ∈ D.deriv_sum_eq_of_coeff_lem U) :
    e ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ b = 0 := by
  unfold PolynomialRingsNs280.deriv_sum_eq_of_coeff_lem at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, hx, x', hx', rfl⟩ := hw
    rw [matrix_eq_lem_196, matrix_eq_lem_594, submodule_matrix_iff_lem_14.mp he x hx, neg_zero]
    simp
  | zero => simp
  | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [matrix_eq_lem_210, hu, core_arithmetic_eq_lem_15176, add_zero]
  | smul a u _ hu => rw [Matrix.mulVec_smul, dotProduct_smul, hu, smul_zero]

theorem matrix_linear_eq_zero_lem_954 (D : PolynomialRingsNs280) (U : MatrixLinearNs1520 D.n) (hU : LinearRecurrenceNs62 D.L (core_arithmetic_le_lem U)) : U ⊓ D.cen U = ⊥ := by
  have hz : ∀ a ∈ core_arithmetic_le_lem U, ∀ b ∈ core_arithmetic_le_lem (U ⊓ D.cen U), matrix_linear_le_of_matrix_lem_2 D.L ℂ a b = 0 := by
    intro a ha b hb
    unfold core_arithmetic_le_lem at hb
    induction hb using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨w, hw, rfl⟩ := hw
      unfold core_arithmetic_le_lem at ha
      induction ha using Submodule.span_induction with
      | mem v core_arithmetic_eq_lem_15176 =>
        obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := core_arithmetic_eq_lem_15176
        show ad D.L ℂ _ *ᵥ _ = 0
        rw [matrix_linear_eq_lem_2048, submodule_matrix_iff_lem_14.mp hw.2 v core_arithmetic_eq_lem_15176]
        ext i
        simp [mvpoly_poly_eq_lem_10, matrix_linear_prop_of_prime_lem_26]
      | zero => show ad D.L ℂ 0 *ᵥ _ = 0; simp [ad]
      | add u v _ _ hu core_arithmetic_eq_lem_15176 =>
        show ad D.L ℂ (u + v) *ᵥ _ = 0
        rw [matrix_linear_eq_lem_11692, Matrix.add_mulVec]
        exact (congrArg₂ (· + ·) hu core_arithmetic_eq_lem_15176).trans (add_zero 0)
      | smul a u _ hu =>
        show ad D.L ℂ (a • u) *ᵥ _ = 0
        rw [sum_eq_lem_74, Matrix.smul_mulVec]
        exact (congrArg _ hu).trans (smul_zero a)
    | zero => show ad D.L ℂ a *ᵥ 0 = 0; simp
    | add u v _ _ hu core_arithmetic_eq_lem_15176 =>
      show ad D.L ℂ a *ᵥ (u + v) = 0
      rw [Matrix.mulVec_add]
      exact (congrArg₂ (· + ·) hu core_arithmetic_eq_lem_15176).trans (add_zero 0)
    | smul c u _ hu =>
      show ad D.L ℂ a *ᵥ (c • u) = 0
      rw [Matrix.mulVec_smul]
      exact (congrArg _ hu).trans (smul_zero c)
  have hle : core_arithmetic_le_lem (U ⊓ D.cen U) ≤ core_arithmetic_le_lem U := Submodule.span_mono (Set.image_mono inf_le_left)
  have hI := hU.2 (core_arithmetic_le_lem (U ⊓ D.cen U)) hle (fun a ha b hb => by rw [hz a ha b hb]; exact Submodule.zero_mem _)
    (fun a ha b hb => hz a (hle ha) b hb)
  rw [eq_bot_iff]
  intro w hw
  have : mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 w) ∈ core_arithmetic_le_lem (U ⊓ D.cen U) := Submodule.subset_span ⟨w, hw, rfl⟩
  rw [hI] at this
  exact (Submodule.mem_bot ℚ).mpr (matrix_linear_eq_zero_lem_50 ((Submodule.mem_bot ℂ).mp this))

theorem matrix_linear_le_lem_1512 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (𝔢 U : MatrixLinearNs1520 D.n) (hm' : D.submoduleDef_14 y = submoduleDef_176 y ⊔ (𝔢 ⊔ U)) (h_step_hyp_50198 : D.Sub 𝔢)
    (hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0) : D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) ≤ 𝔢 ⊔ D.deriv_sum_eq_of_coeff_lem U := by
  have hW : 𝔢 ⊔ U ≤ D.submoduleDef_14 y := by rw [hm']; exact le_sup_right
  have deriv_card_coeff_prop_lem : ∀ z ∈ submoduleDef_176 y, ∀ w ∈ D.submoduleDef_14 y, ad D.L ℚ w *ᵥ z = 0 := fun z hz w hw =>
    submodule_matrix_iff_lem_14.mp (Submodule.mem_inf.mp (show z ∈ D.submoduleDef_14 y ⊓ D.cen (D.submoduleDef_14 y) from hz)).2 w hw
  have hB : ∀ w ∈ 𝔢 ⊔ U, ∀ w' ∈ 𝔢 ⊔ U, ad D.L ℚ w *ᵥ w' ∈ 𝔢 ⊔ D.deriv_sum_eq_of_coeff_lem U := by
    intro w hw w' hw'
    obtain ⟨e, he, u, hu, rfl⟩ := Submodule.mem_sup.mp hw
    obtain ⟨e', matrix_linear_eq_zero_lem_1192, u', hu', rfl⟩ := Submodule.mem_sup.mp hw'
    have h1 : ad D.L ℚ e *ᵥ u' = 0 := (hc e he u' hu').1
    have h2 : ad D.L ℚ u *ᵥ e' = 0 := (hc e' matrix_linear_eq_zero_lem_1192 u hu).2
    rw [matrix_linear_eq_lem_11692, Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_add, h1, h2, add_zero, zero_add]
    exact Submodule.add_mem_sup (h_step_hyp_50198 e he e' matrix_linear_eq_zero_lem_1192) (by unfold PolynomialRingsNs280.deriv_sum_eq_of_coeff_lem; exact Submodule.subset_span ⟨u, hu, u', hu', rfl⟩)
  refine (Submodule.span_le.mpr ?_ : D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) ≤ _)
  rintro _ ⟨x, hx, x', hx', rfl⟩
  rw [hm'] at hx hx'
  obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
  obtain ⟨z', hz', w', hw', rfl⟩ := Submodule.mem_sup.mp hx'
  have a1 : ad D.L ℚ z *ᵥ (z' + w') = 0 := by
    rw [matrix_eq_lem_594, deriv_card_coeff_prop_lem z hz _ (by rw [hm']; exact Submodule.add_mem_sup hz' hw'), neg_zero]
  have a2 : ad D.L ℚ w *ᵥ z' = 0 := deriv_card_coeff_prop_lem z' hz' w (hW hw)
  rw [matrix_linear_eq_lem_11692, Matrix.add_mulVec, a1, zero_add, Matrix.mulVec_add, a2, zero_add]
  exact hB w hw w' hw'

theorem matrix_linear_prop_lem_550 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (hy : y ∈ D.X) (hr : D.submoduleDef_14 y = submoduleDef_176 y ⊔ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)) (𝔢 U : MatrixLinearNs1520 D.n)
    (hd : CoreArithmeticNs518 y U 𝔢) (hU : LinearRecurrenceNs62 D.L (core_arithmetic_le_lem U)) (N N' N'' : ℕ) (h1 : D.SchemesCurvesNs30 (submoduleDef_176 y) N) (h2 : D.SchemesCurvesNs30 𝔢 N')
    (h3 : D.SchemesCurvesNs30 U N'') : D.CoreArithmeticNs2664 y (N * N' * N'') := by
  obtain ⟨hsub, hrs⟩ := matrix_linear_mem_lem_1712 D y
  obtain ⟨hex, htU, hsum, prop_fld_860, -⟩ := hd
  obtain ⟨⟨⟨-, h_step_hyp_50198, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, h_step_hyp_12714, -⟩, -⟩ := htU
  have hm' : D.submoduleDef_14 y = submoduleDef_176 y ⊔ (𝔢 ⊔ U) := by rw [hsum]; exact hr
  have deriv_card_coeff_prop_lem : ∀ z ∈ submoduleDef_176 y, z ∈ D.cen (D.submoduleDef_14 y) := fun z hz =>
    (Submodule.mem_inf.mp (show z ∈ D.submoduleDef_14 y ⊓ D.cen (D.submoduleDef_14 y) from hz)).2
  have he : 𝔢 ≤ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) := by rw [← hsum]; exact le_sup_left
  have hu : U ≤ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) := by rw [← hsum]; exact le_sup_right
  have matrix_linear_le_lem_2040 : ∀ a ∈ submoduleDef_176 y, ∀ b ∈ 𝔢, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ b = 0 := fun a ha b hb =>
    matrix_linear_eq_zero_lem_1466 D (D.submoduleDef_14 y) a b (deriv_card_coeff_prop_lem a ha) (he hb)
  have polynomial_rings_le_lem_1078 : ∀ a ∈ submoduleDef_176 y, ∀ b ∈ U, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ b = 0 := fun a ha b hb =>
    matrix_linear_eq_zero_lem_1466 D (D.submoduleDef_14 y) a b (deriv_card_coeff_prop_lem a ha) (hu hb)
  have hbot := matrix_linear_eq_zero_lem_954 D U hU
  have hdU : D.deriv_sum_eq_of_coeff_lem U ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact h_step_hyp_12714 x hx x' hx')
  have core_arithmetic_le_lem_1400 : ∀ a ∈ 𝔢, ∀ b ∈ U, a ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ b = 0 := by
    intro a ha b hb
    have hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
      ⟨by rw [matrix_eq_lem_594, submodule_matrix_iff_lem_14.mp (prop_fld_860 ha) b hb, neg_zero], submodule_matrix_iff_lem_14.mp (prop_fld_860 ha) b hb⟩
    have hb1 : b ∈ 𝔢 ⊔ D.deriv_sum_eq_of_coeff_lem U := matrix_linear_le_lem_1512 D y 𝔢 U hm' h_step_hyp_50198 hc (hu hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpU : p ∈ U := by
      have := Submodule.sub_mem U hb (hdU hq)
      simpa using this
    have hp0 : p = 0 := by
      have : p ∈ U ⊓ D.cen U := Submodule.mem_inf.mpr ⟨hpU, prop_fld_860 hp⟩
      rw [hbot] at this
      exact (Submodule.mem_bot ℚ).mp this
    rw [hp0, zero_add]
    exact matrix_linear_eq_zero_lem_1466 D U a q (prop_fld_860 ha) hq
  refine ⟨D.submoduleDef_14 y, ⟨hy, hsub, hrs⟩, fun x hx x' hx' => hsub x hx x' hx', ?_⟩
  rw [show D.submoduleDef_14 y = submoduleDef_176 y ⊔ 𝔢 ⊔ U by rw [sup_assoc]; exact hm']
  exact matrix_linear_prop_lem_1736 D _ _ _ N N' N'' matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 h1 h2 h3

def IsMatrixLinearMemPred64 : Prop := ∀ D : PolynomialRingsNs280, ∀ y ∈ D.X, D.submoduleDef_14 y = submoduleDef_176 y ⊔ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)
def IsSubmoduleAbsExistsPred34 : Prop := ∀ D : PolynomialRingsNs280, ∃ c : ℕ, ∀ y ∈ D.X,
  core_arithmetic_le_lem (submoduleDef_176 y) ≤ Submodule.span ℂ {z ∈ core_arithmetic_le_lem (submoduleDef_176 y) | MatrixLinearNs2588 c (ad D.L ℂ z)}
def IsMatrixLinearExistsPred328 : Prop := ∀ D : PolynomialRingsNs280, ∀ y ∈ D.X, ∃ 𝔢 U, CoreArithmeticNs518 (D := D) y U 𝔢
def IsMatrixLinearMemPred88 : Prop := ∀ D : PolynomialRingsNs280, ∀ y ∈ D.X, ∀ 𝔢 U, CoreArithmeticNs518 (D := D) y U 𝔢 → LinearRecurrenceNs62 D.L (core_arithmetic_le_lem 𝔢) ∧ LinearRecurrenceNs62 D.L (core_arithmetic_le_lem U)

theorem matrix_linear_eq_lem_13772 : IsMatrixLinearMemPred64 → IsSubmoduleAbsExistsPred34 → IsMatrixLinearExistsPred328 → IsMatrixLinearMemPred88 → IsCompactCardNormExistsPred := by
  intro hr hz he hk D
  obtain ⟨c, hc⟩ := hz D
  exact ⟨c, fun y hy => ⟨he D y hy, hr D y hy, hc y hy, fun 𝔢 U hd => ⟨(hk D y hy 𝔢 U hd).1,
    (hk D y hy 𝔢 U hd).2, fun N N' N'' h1 h2 h3 =>
      matrix_linear_prop_lem_550 D y hy (hr D y hy) 𝔢 U hd (hk D y hy 𝔢 U hd).2 N N' N'' h1 h2 h3⟩⟩⟩

section
variable {n : ℕ} (L : MatrixMatrixSumStruct n)

theorem matrix_eq_lem_1414 (u v : IsPolynomialRingsEqPred490 n ℚ) : matrix_linear_prop_of_prime_lem_26 u ⬝ᵥ matrix_linear_mem_lem_2370 L ℝ *ᵥ matrix_linear_prop_of_prime_lem_26 v = ((u ⬝ᵥ matrix_linear_mem_lem_2370 L ℚ *ᵥ v : ℚ) : ℝ) := by
  simp only [matrix_linear_prop_of_prime_lem_26, matrix_linear_mem_lem_2370, dotProduct, Matrix.mulVec, Matrix.of_apply]
  push_cast
  rfl

theorem submodule_matrix_mem_lem_14 (x x' : IsPolynomialRingsEqPred490 n ℚ) : ad L ℝ (matrix_linear_prop_of_prime_lem_26 x) *ᵥ matrix_linear_prop_of_prime_lem_26 x' = matrix_linear_prop_of_prime_lem_26 (ad L ℚ x *ᵥ x') := by
  ext k
  simp only [matrix_linear_prop_of_prime_lem_26, Matrix.mulVec, dotProduct, matrix_sum_eq_lem_56]
  push_cast
  rfl

theorem matrix_linear_mem_of_submodule_lem_46 (V W : MatrixLinearNs1520 n) (T : Submodule ℝ (IsPolynomialRingsEqPred490 n ℝ)) (h : ∀ x ∈ V, ∀ x' ∈ W, matrix_linear_prop_of_prime_lem_26 (ad L ℚ x *ᵥ x') ∈ T) :
    ∀ a ∈ matrixLinearDef_666 V, ∀ b ∈ matrixLinearDef_666 W, ad L ℝ a *ᵥ b ∈ T := by
  intro a ha b hb
  unfold matrixLinearDef_666 at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    unfold matrixLinearDef_666 at ha
    induction ha using Submodule.span_induction with
    | mem v core_arithmetic_eq_lem_15176 =>
      obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := core_arithmetic_eq_lem_15176
      rw [submodule_matrix_mem_lem_14]
      exact h v core_arithmetic_eq_lem_15176 w hw
    | zero => rw [show ad L ℝ 0 = 0 by simp [ad], Matrix.zero_mulVec]; exact T.zero_mem
    | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [matrix_linear_eq_lem_11692, Matrix.add_mulVec]; exact T.add_mem hu core_arithmetic_eq_lem_15176
    | smul c u _ hu => rw [sum_eq_lem_74, Matrix.smul_mulVec]; exact T.smul_mem c hu
  | zero => rw [Matrix.mulVec_zero]; exact T.zero_mem
  | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [Matrix.mulVec_add]; exact T.add_mem hu core_arithmetic_eq_lem_15176
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact T.smul_mem c hu

theorem matrix_linear_eq_lem_8616 (y a b : IsPolynomialRingsEqPred490 n ℝ) : ad L ℝ y *ᵥ (ad L ℝ a *ᵥ b) =
    ad L ℝ a *ᵥ (ad L ℝ y *ᵥ b) + ad L ℝ (ad L ℝ y *ᵥ a) *ᵥ b := by
  rw [sum_eq_lem_1198, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  abel
end

theorem matrix_linear_eq_zero_lem_994 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (hy : y ∈ D.X) (V : MatrixLinearNs1520 D.n)
    (hV : ∀ x ∈ matrixLinearDef_666 V, ad D.L ℝ y *ᵥ x ∈ matrixLinearDef_666 V) (u : IsPolynomialRingsEqPred490 D.n ℚ) (hu : u ∈ V)
    (h0 : ∀ v ∈ V, u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ v = 0) : u = 0 := by
  have hP : y ∈ matrix_linear_nonempty_lem_12 D.L := connectedComponentIn_subset _ _ hy
  obtain ⟨-, hpd⟩ := hP
  have matrixLinearDef_1242 : ∀ w ∈ matrixLinearDef_666 V, matrix_linear_prop_of_prime_lem_26 u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ w = 0 := by
    intro w hw
    unfold matrixLinearDef_666 at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := hw
      rw [matrix_eq_lem_1414, h0 v core_arithmetic_eq_lem_15176, Rat.cast_zero]
    | zero => simp
    | add a b _ _ ha hb => rw [Matrix.mulVec_add, dotProduct_add, ha, hb, add_zero]
    | smul c a _ ha => rw [Matrix.mulVec_smul, dotProduct_smul, ha, smul_zero]
  have hcu : matrix_linear_prop_of_prime_lem_26 u ∈ matrixLinearDef_666 V := Submodule.subset_span ⟨u, hu, rfl⟩
  have hw : (1 + (2 : ℝ) • ad D.L ℝ y ^ 2) *ᵥ matrix_linear_prop_of_prime_lem_26 u ∈ matrixLinearDef_666 V := by
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, pow_two, ← Matrix.mulVec_mulVec]
    exact (matrixLinearDef_666 V).add_mem hcu ((matrixLinearDef_666 V).smul_mem _ (hV _ (hV _ hcu)))
  by_contra coeff_ne_zero_of_val_lem
  have hx : matrix_linear_prop_of_prime_lem_26 u ≠ 0 := by
    intro h
    apply coeff_ne_zero_of_val_lem
    ext i
    have := congrFun h i
    simpa [matrix_linear_prop_of_prime_lem_26] using this
  have hpos := hpd.dotProduct_mulVec_pos hx
  rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, dotProduct_neg, star_trivial, matrixLinearDef_1242 _ hw, neg_zero] at hpos
  exact lt_irrefl _ hpos

theorem matrix_linear_mem_lem_1380 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ∀ x ∈ matrixLinearDef_666 (D.submoduleDef_14 y), ad D.L ℝ y *ᵥ x ∈ matrixLinearDef_666 (D.submoduleDef_14 y) := by
  obtain ⟨hsub, hrs⟩ := matrix_linear_mem_lem_1712 D y
  have h_le_hyp_15442 : ∀ x ∈ D.submoduleDef_14 y, ∀ x' ∈ D.submoduleDef_14 y, matrix_linear_prop_of_prime_lem_26 (ad D.L ℚ x *ᵥ x') ∈ matrixLinearDef_666 (D.submoduleDef_14 y) := fun x hx x' hx' =>
    Submodule.subset_span ⟨_, hsub x hx x' hx', rfl⟩
  exact fun x hx => matrix_linear_mem_of_submodule_lem_46 D.L _ _ (matrixLinearDef_666 (D.submoduleDef_14 y)) h_le_hyp_15442 y hrs x hx

theorem matrix_linear_mem_lem_806 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ∀ x ∈ matrixLinearDef_666 (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)), ad D.L ℝ y *ᵥ x ∈ matrixLinearDef_666 (D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y)) := by
  set M := D.submoduleDef_14 y with h_step_hyp_22732
  have h_step_hyp_54812 := matrix_linear_mem_lem_1380 D y
  have h_step_hyp_42194 : D.deriv_sum_eq_of_coeff_lem M = Submodule.span ℚ {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'} := rfl
  have hgd : ∀ x ∈ M, ∀ x' ∈ M, matrix_linear_prop_of_prime_lem_26 (ad D.L ℚ x *ᵥ x') ∈ matrixLinearDef_666 (D.deriv_sum_eq_of_coeff_lem M) := fun x hx x' hx' =>
    Submodule.subset_span ⟨_, (by rw [h_step_hyp_42194]; exact Submodule.subset_span ⟨x, hx, x', hx', rfl⟩), rfl⟩
  intro x hx
  rw [h_step_hyp_42194, submodule_eq_lem_322] at hx
  rw [h_step_hyp_42194, submodule_eq_lem_322]
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩ := hw
    rw [← submodule_matrix_mem_lem_14, matrix_linear_eq_lem_8616]
    have hca : matrix_linear_prop_of_prime_lem_26 a ∈ matrixLinearDef_666 M := Submodule.subset_span ⟨a, ha, rfl⟩
    have hcb : matrix_linear_prop_of_prime_lem_26 b ∈ matrixLinearDef_666 M := Submodule.subset_span ⟨b, hb, rfl⟩
    have e := submodule_eq_lem_322 (n := D.n) {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'}
    rw [← h_step_hyp_42194] at e
    rw [← e]
    exact (matrixLinearDef_666 (D.deriv_sum_eq_of_coeff_lem M)).add_mem (matrix_linear_mem_of_submodule_lem_46 D.L M M _ hgd _ hca _ (h_step_hyp_54812 _ hcb))
      (matrix_linear_mem_of_submodule_lem_46 D.L M M _ hgd _ (h_step_hyp_54812 _ hca) _ hcb)
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu core_arithmetic_eq_lem_15176
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem submodule_mem_lem_374 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) : ∀ z ∈ submoduleDef_176 y, z ∈ D.cen (D.submoduleDef_14 y) := fun z hz =>
  (Submodule.mem_inf.mp (show z ∈ D.submoduleDef_14 y ⊓ D.cen (D.submoduleDef_14 y) from hz)).2

theorem matrix_linear_eq_lem_11908 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (hy : y ∈ D.X) : submoduleDef_176 y ⊓ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) = ⊥ := by
  rw [eq_bot_iff]
  intro u hu
  obtain ⟨hu1, hu2⟩ := Submodule.mem_inf.mp hu
  exact (Submodule.mem_bot ℚ).mpr (matrix_linear_eq_zero_lem_994 D y hy _ (matrix_linear_mem_lem_806 D y) u hu2
    fun v core_arithmetic_eq_lem_15176 => matrix_linear_eq_zero_lem_1466 D (D.submoduleDef_14 y) u v (submodule_mem_lem_374 D y u hu1) core_arithmetic_eq_lem_15176)

theorem matrix_linear_eq_lem_3264 : IsMatrixLinearMemPred64 := by
  intro D y hy
  obtain ⟨hsub, hrs⟩ := matrix_linear_mem_lem_1712 D y
  have h_step_hyp_54812 := matrix_linear_mem_lem_1380 D y
  have h_diff_hyp_86 := matrix_linear_eq_lem_11908 D y hy
  set M := D.submoduleDef_14 y with h_step_hyp_22732
  have h_step_hyp_42194 : D.deriv_sum_eq_of_coeff_lem M = Submodule.span ℚ {z | ∃ x ∈ M, ∃ x' ∈ M, z = ad D.L ℚ x *ᵥ x'} := rfl
  have h_dvd_hyp_248 : D.deriv_sum_eq_of_coeff_lem M ≤ M := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsub x hx x' hx')
  have h_step_hyp_58938 : submoduleDef_176 y ≤ M := fun z hz => (Submodule.mem_inf.mp (show z ∈ D.submoduleDef_14 y ⊓ D.cen (D.submoduleDef_14 y) from hz)).1
  let B := Matrix.toBilin' (matrix_linear_mem_lem_2370 D.L ℚ)
  have hK : M ⊓ B.orthogonal (D.deriv_sum_eq_of_coeff_lem M) ≤ submoduleDef_176 y := by
    intro u hu
    obtain ⟨h_mem_hyp_1978, huo⟩ := Submodule.mem_inf.mp hu
    have ho : ∀ v ∈ D.deriv_sum_eq_of_coeff_lem M, u ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℚ *ᵥ v = 0 := by
      intro v core_arithmetic_eq_lem_15176
      have : Matrix.toBilin' (matrix_linear_mem_lem_2370 D.L ℚ) v u = 0 := (LinearMap.BilinForm.mem_orthogonal_iff.mp huo) v core_arithmetic_eq_lem_15176
      rw [Matrix.toBilin'_apply'] at this
      rw [matrix_eq_lem_1694]
      exact this
    refine Submodule.mem_inf.mpr ⟨h_mem_hyp_1978, submodule_matrix_iff_lem_14.mpr fun a ha => ?_⟩
    refine matrix_linear_eq_zero_lem_994 D y hy M h_step_hyp_54812 _ (hsub a ha u h_mem_hyp_1978) fun b hb => ?_
    rw [matrix_eq_lem_594, neg_dotProduct, ← matrix_eq_lem_196, ho _ (by rw [h_step_hyp_42194]; exact Submodule.subset_span ⟨a, ha, b, hb, rfl⟩), neg_zero]
  obtain ⟨O, hO⟩ : ∃ O, O = B.orthogonal (D.deriv_sum_eq_of_coeff_lem M) := ⟨_, rfl⟩
  have hK' : M ⊓ O ≤ submoduleDef_176 y := by rw [hO]; exact hK
  have f1 := Submodule.finrank_sup_add_finrank_inf_eq (submoduleDef_176 y) (D.deriv_sum_eq_of_coeff_lem M)
  rw [h_diff_hyp_86, finrank_bot] at f1
  have f2 : Module.finrank ℚ ↥(M ⊔ O) + Module.finrank ℚ ↥(M ⊓ O) = Module.finrank ℚ ↥M + Module.finrank ℚ ↥O :=
    Submodule.finrank_sup_add_finrank_inf_eq M O
  have linear_recurrence_eq_lem_228 : D.n ≤ Module.finrank ℚ (D.deriv_sum_eq_of_coeff_lem M) + Module.finrank ℚ O := by
    rw [hO]
    have f := LinearMap.BilinForm.finrank_add_finrank_orthogonal' (B := B) (D.deriv_sum_eq_of_coeff_lem M)
    rw [Module.finrank_fin_fun] at f
    exact le_of_le_of_eq (Nat.le_add_right _ _) f.symm
  have linear_recurrence_eq_lem_836 : Module.finrank ℚ ↥(M ⊔ O) ≤ D.n := le_of_le_of_eq (Submodule.finrank_le (M ⊔ O)) (Module.finrank_fin_fun ℚ)
  have linear_recurrence_eq_lem_360 : Module.finrank ℚ ↥(M ⊓ O) ≤ Module.finrank ℚ ↥(submoduleDef_176 y) := Submodule.finrank_mono hK'
  have hle : submoduleDef_176 y ⊔ D.deriv_sum_eq_of_coeff_lem M ≤ M := sup_le h_step_hyp_58938 h_dvd_hyp_248
  exact (Submodule.eq_of_le_of_finrank_le hle (by omega)).symm

theorem matrix_linear_mem_of_submodule_lem_188 {n : ℕ} (L : MatrixMatrixSumStruct n) (V W : MatrixLinearNs1520 n) (T : Submodule ℂ (IsPolynomialRingsEqPred490 n ℂ))
    (h : ∀ x ∈ V, ∀ x' ∈ W, mvpoly_poly_eq_lem_10 (matrix_linear_prop_of_prime_lem_26 (ad L ℚ x *ᵥ x')) ∈ T) : ∀ a ∈ core_arithmetic_le_lem V, ∀ b ∈ core_arithmetic_le_lem W, ad L ℂ a *ᵥ b ∈ T := by
  intro a ha b hb
  unfold core_arithmetic_le_lem at hb
  induction hb using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨w, hw, rfl⟩ := hw
    unfold core_arithmetic_le_lem at ha
    induction ha using Submodule.span_induction with
    | mem v core_arithmetic_eq_lem_15176 =>
      obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := core_arithmetic_eq_lem_15176
      rw [matrix_linear_eq_lem_2048]
      exact h v core_arithmetic_eq_lem_15176 w hw
    | zero => rw [show ad L ℂ 0 = 0 by simp [ad], Matrix.zero_mulVec]; exact T.zero_mem
    | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [matrix_linear_eq_lem_11692, Matrix.add_mulVec]; exact T.add_mem hu core_arithmetic_eq_lem_15176
    | smul c u _ hu => rw [sum_eq_lem_74, Matrix.smul_mulVec]; exact T.smul_mem c hu
  | zero => rw [Matrix.mulVec_zero]; exact T.zero_mem
  | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [Matrix.mulVec_add]; exact T.add_mem hu core_arithmetic_eq_lem_15176
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact T.smul_mem c hu

theorem submodule_eq_lem_254 (D : PolynomialRingsNs280) (V : MatrixLinearNs1520 D.n) (hV : D.Sub V) : PureShimura.Lie.Sub D.L (core_arithmetic_le_lem V) := fun a ha b hb =>
  matrix_linear_mem_of_submodule_lem_188 D.L V V (core_arithmetic_le_lem V) (fun x hx x' hx' => Submodule.subset_span ⟨_, hV x hx x' hx', rfl⟩) a ha b hb

def IsMatrixLinearLePred146 : Prop := ∀ D : PolynomialRingsNs280, ∀ y ∈ D.X, ∀ 𝔢 U, CoreArithmeticNs518 (D := D) y U 𝔢 →
  (∀ I ≤ core_arithmetic_le_lem 𝔢, (∀ a ∈ core_arithmetic_le_lem 𝔢, ∀ b ∈ I, matrix_linear_le_of_matrix_lem_2 D.L ℂ a b ∈ I) → (∀ a ∈ I, ConvexMeasureCellNs6 D.L a I) → I = ⊥) ∧
  (∀ I ≤ core_arithmetic_le_lem U, (∀ a ∈ core_arithmetic_le_lem U, ∀ b ∈ I, matrix_linear_le_of_matrix_lem_2 D.L ℂ a b ∈ I) → (∀ a ∈ I, ConvexMeasureCellNs6 D.L a I) → I = ⊥)

theorem matrix_linear_eq_lem_4764 (h : IsMatrixLinearLePred146) : IsMatrixLinearMemPred88 := by
  intro D y hy 𝔢 U hd
  have h2 := h D y hy 𝔢 U hd
  obtain ⟨hex, htU, -, -, -⟩ := hd
  obtain ⟨⟨⟨-, h_step_hyp_50198, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, h_step_hyp_12714, -⟩, -⟩ := htU
  exact ⟨⟨submodule_eq_lem_254 D 𝔢 h_step_hyp_50198, h2.1⟩, ⟨submodule_eq_lem_254 D U h_step_hyp_12714, h2.2⟩⟩

theorem matrix_linear_mem_lem_2320 (hz : IsSubmoduleAbsExistsPred34) (he : IsMatrixLinearExistsPred328) (hk : IsMatrixLinearLePred146) : IsCompactCardNormExistsPred :=
  matrix_linear_eq_lem_13772 matrix_linear_eq_lem_3264 hz he (matrix_linear_eq_lem_4764 hk)

theorem submodule_abs_mem_lem_36 (D : PolynomialRingsNs280) (V : MatrixLinearNs1520 D.n) (y : IsPolynomialRingsEqPred490 D.n ℝ) (h : D.ArtinGaloisNs1668 V y) : ∀ x ∈ matrixLinearDef_666 V, ad D.L ℝ y *ᵥ x ∈ matrixLinearDef_666 V := by
  intro x hx
  unfold matrixLinearDef_666 at hx
  induction hx using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := hw
    exact h.2.2 v core_arithmetic_eq_lem_15176
  | zero => rw [Matrix.mulVec_zero]; exact Submodule.zero_mem _
  | add u v _ _ hu core_arithmetic_eq_lem_15176 => rw [Matrix.mulVec_add]; exact Submodule.add_mem _ hu core_arithmetic_eq_lem_15176
  | smul c u _ hu => rw [Matrix.mulVec_smul]; exact Submodule.smul_mem _ c hu

theorem matrix_linear_le_lem_388 (D : PolynomialRingsNs280) (y : IsPolynomialRingsEqPred490 D.n ℝ) (hy : y ∈ D.X) (𝔢 U : MatrixLinearNs1520 D.n) (hd : CoreArithmeticNs518 y U 𝔢) :
    U ⊓ D.cen U = ⊥ ∧ 𝔢 ⊓ D.cen 𝔢 = ⊥ ∧ U ≤ D.deriv_sum_eq_of_coeff_lem U ∧ 𝔢 ≤ D.deriv_sum_eq_of_coeff_lem 𝔢 := by
  have hr := matrix_linear_eq_lem_3264 D y hy
  have h_diff_hyp_86 := matrix_linear_eq_lem_11908 D y hy
  obtain ⟨hsub, -⟩ := matrix_linear_mem_lem_1712 D y
  obtain ⟨hex, htU, hsum, prop_fld_860, -⟩ := hd
  obtain ⟨⟨⟨-, h_step_hyp_50198, -⟩, -⟩, -⟩ := hex
  obtain ⟨⟨-, h_step_hyp_12714, -⟩, -⟩ := htU
  have hm' : D.submoduleDef_14 y = submoduleDef_176 y ⊔ (𝔢 ⊔ U) := by rw [hsum]; exact hr
  have h_dvd_hyp_248 : D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) ≤ D.submoduleDef_14 y :=
    Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact hsub x hx x' hx')
  have he : 𝔢 ≤ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) := by rw [← hsum]; exact le_sup_left
  have hu : U ≤ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) := by rw [← hsum]; exact le_sup_right
  have hc : ∀ a ∈ 𝔢, ∀ b ∈ U, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
    ⟨by rw [matrix_eq_lem_594, submodule_matrix_iff_lem_14.mp (prop_fld_860 ha) b hb, neg_zero], submodule_matrix_iff_lem_14.mp (prop_fld_860 ha) b hb⟩
  have key : ∀ c ∈ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y), (∀ a ∈ 𝔢, ad D.L ℚ a *ᵥ c = 0) → (∀ b ∈ U, ad D.L ℚ b *ᵥ c = 0) → c = 0 := by
    intro c hcd h1 h2
    have hcz : c ∈ submoduleDef_176 y := by
      refine Submodule.mem_inf.mpr ⟨h_dvd_hyp_248 hcd, submodule_matrix_iff_lem_14.mpr fun x hx => ?_⟩
      rw [hm'] at hx
      obtain ⟨z, hz, w, hw, rfl⟩ := Submodule.mem_sup.mp hx
      obtain ⟨e, matrix_linear_eq_zero_lem_1192, u, hu', rfl⟩ := Submodule.mem_sup.mp hw
      have a0 : ad D.L ℚ z *ᵥ c = 0 := by
        rw [matrix_eq_lem_594, submodule_matrix_iff_lem_14.mp (submodule_mem_lem_374 D y z hz) c (h_dvd_hyp_248 hcd), neg_zero]
      rw [matrix_linear_eq_lem_11692, matrix_linear_eq_lem_11692, Matrix.add_mulVec, Matrix.add_mulVec, a0, h1 e matrix_linear_eq_zero_lem_1192, h2 u hu', add_zero, add_zero]
    have : c ∈ submoduleDef_176 y ⊓ D.deriv_sum_eq_of_coeff_lem (D.submoduleDef_14 y) := Submodule.mem_inf.mpr ⟨hcz, hcd⟩
    rw [h_diff_hyp_86] at this
    exact (Submodule.mem_bot ℚ).mp this
  have h_le_hyp_6934 : U ⊓ D.cen U = ⊥ := by
    rw [eq_bot_iff]
    intro c hc'
    obtain ⟨hc1, norm_le_lem_26⟩ := Submodule.mem_inf.mp hc'
    exact (Submodule.mem_bot ℚ).mpr (key c (hu hc1) (fun a ha => (hc a ha c hc1).1) (fun b hb => submodule_matrix_iff_lem_14.mp norm_le_lem_26 b hb))
  have IsSumEqPred54 : 𝔢 ⊓ D.cen 𝔢 = ⊥ := by
    rw [eq_bot_iff]
    intro c hc'
    obtain ⟨hc1, norm_le_lem_26⟩ := Submodule.mem_inf.mp hc'
    exact (Submodule.mem_bot ℚ).mpr (key c (he hc1) (fun a ha => submodule_matrix_iff_lem_14.mp norm_le_lem_26 a ha) (fun b hb => (hc c hc1 b hb).2))
  have hdU : D.deriv_sum_eq_of_coeff_lem U ≤ U := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact h_step_hyp_12714 x hx x' hx')
  have h_finrank_lt_hyp_2 : D.deriv_sum_eq_of_coeff_lem 𝔢 ≤ 𝔢 := Submodule.span_le.mpr (by rintro _ ⟨x, hx, x', hx', rfl⟩; exact h_step_hyp_50198 x hx x' hx')
  refine ⟨h_le_hyp_6934, IsSumEqPred54, fun b hb => ?_, fun b hb => ?_⟩
  · have hb1 : b ∈ 𝔢 ⊔ D.deriv_sum_eq_of_coeff_lem U := matrix_linear_le_lem_1512 D y 𝔢 U hm' h_step_hyp_50198 hc (hu hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have hpU : p ∈ U := by simpa using Submodule.sub_mem U hb (hdU hq)
    have : p ∈ U ⊓ D.cen U := Submodule.mem_inf.mpr ⟨hpU, prop_fld_860 hp⟩
    rw [h_le_hyp_6934] at this
    rw [(Submodule.mem_bot ℚ).mp this, zero_add]
    exact hq
  · have matrix_linear_eq_zero_lem_508 : D.submoduleDef_14 y = submoduleDef_176 y ⊔ (U ⊔ 𝔢) := by rw [sup_comm U 𝔢]; exact hm'
    have norm_le_lem_26 : ∀ a ∈ U, ∀ b ∈ 𝔢, ad D.L ℚ a *ᵥ b = 0 ∧ ad D.L ℚ b *ᵥ a = 0 := fun a ha b hb =>
      ⟨(hc b hb a ha).2, (hc b hb a ha).1⟩
    have hb1 : b ∈ U ⊔ D.deriv_sum_eq_of_coeff_lem 𝔢 := matrix_linear_le_lem_1512 D y U 𝔢 matrix_linear_eq_zero_lem_508 h_step_hyp_12714 norm_le_lem_26 (he hb)
    obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp hb1
    have h_step_hyp_49208 : p ∈ 𝔢 := by simpa using Submodule.sub_mem 𝔢 hb (h_finrank_lt_hyp_2 hq)
    have : p ∈ 𝔢 ⊓ D.cen 𝔢 := Submodule.mem_inf.mpr ⟨h_step_hyp_49208, submodule_matrix_iff_lem_14.mpr fun a ha => (hc a ha p hp).1⟩
    rw [IsSumEqPred54] at this
    rw [(Submodule.mem_bot ℚ).mp this, zero_add]
    exact hq

def IsMatrixLinearLePred114 : Prop := ∀ D : PolynomialRingsNs280, ∀ y ∈ D.X, ∀ V : MatrixLinearNs1520 D.n, D.Sub V → (∀ x ∈ matrixLinearDef_666 V, ad D.L ℝ y *ᵥ x ∈ matrixLinearDef_666 V) →
  V ≤ D.deriv_sum_eq_of_coeff_lem V → V ⊓ D.cen V = ⊥ → ∀ I ≤ core_arithmetic_le_lem V, (∀ a ∈ core_arithmetic_le_lem V, ∀ b ∈ I, matrix_linear_le_of_matrix_lem_2 D.L ℂ a b ∈ I) → (∀ a ∈ I, ConvexMeasureCellNs6 D.L a I) → I = ⊥

theorem matrix_linear_eq_lem_4578 (h : IsMatrixLinearLePred114) : IsMatrixLinearLePred146 := by
  intro D y hy 𝔢 U hd
  obtain ⟨h_le_hyp_6934, IsSumEqPred54, coreArithmeticDef_2424, pE⟩ := matrix_linear_le_lem_388 D y hy 𝔢 U hd
  obtain ⟨hex, htU, -, -, -⟩ := hd
  obtain ⟨⟨h_le_hyp_6690, -⟩, -⟩ := hex
  obtain ⟨h_ne_zero_hyp_902, -⟩ := htU
  exact ⟨h D y hy 𝔢 h_le_hyp_6690.2.1 (submodule_abs_mem_lem_36 D 𝔢 y h_le_hyp_6690) pE IsSumEqPred54, h D y hy U h_ne_zero_hyp_902.2.1 (submodule_abs_mem_lem_36 D U y h_ne_zero_hyp_902) coreArithmeticDef_2424 h_le_hyp_6934⟩

theorem matrix_linear_eq_lem_1306 (hz : IsSubmoduleAbsExistsPred34) (he : IsMatrixLinearExistsPred328) (hs : IsMatrixLinearLePred114) : IsCompactCardNormExistsPred := matrix_linear_mem_lem_2320 hz he (matrix_linear_eq_lem_4578 hs)

end PureShimura.BinaryPolynomial
