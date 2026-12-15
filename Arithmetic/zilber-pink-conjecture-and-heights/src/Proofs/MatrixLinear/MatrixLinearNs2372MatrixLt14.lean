import Proofs.MatrixLinear.MatrixLinearNs2372MatrixEq766Part2

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372
open Matrix Complex MvPolynomial
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

namespace PolynomialRingsNs244

theorem matrix_lt_lem_14 {D : ℕ} {B : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 D B 0) : ∃ B' : AbelianHeightsNs14 g ℤ, B = (D : ℤ) • B' := by
  choose z hz using h
  exact ⟨Matrix.of z, by ext i j; simpa using hz i j⟩
theorem matrix_linear_prop_lem_1912 {D N : ℕ} (hD : 0 < D) {A B : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    TensorLiouvilleNs68 N A B := fun i j => by
  have := h i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (Int.natCast_ne_zero.2 hD.ne') this
theorem matrix_eq_lem_320 (D : ℕ) (A : AbelianHeightsNs14 g ℤ) : TensorLiouvilleNs68 D ((D : ℤ) • A) 0 := fun i j => by
  rw [sub_zero, Matrix.smul_apply, smul_eq_mul]; exact Dvd.intro _ rfl
theorem matrix_linear_exists_lem_498 {N : ℕ} {u v : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 N (v * u) 1) : TensorLiouvilleNs68 N (u * v) 1 := by
  rw [matrix_eq_lem_1104, map_mul, map_one] at *
  exact mul_eq_one_comm.1 h
theorem WittSubspaceNs356 {D N : ℕ} (hD : 0 < D) {u₁ tensorLiouvilleDef_56 v A C : AbelianHeightsNs14 g ℤ} (core_arithmetic_eq_lem_15176 : TensorLiouvilleNs68 D (u₁ * v) 1)
    (h : TensorLiouvilleNs68 (D * N) (tensorLiouvilleDef_56 * ((D : ℤ) • A)) (C * u₁)) : ∃ B, C = (D : ℤ) • B ∧ TensorLiouvilleNs68 N (tensorLiouvilleDef_56 * A) (B * u₁) := by
  have a := matrix_linear_prop_of_matrix_lem_262 (matrix_linear_eq_lem_9064 (Dvd.intro N rfl) h) (polynomial_rings_eq_lem_5264 D v)
  have b := matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_5264 D C) core_arithmetic_eq_lem_15176
  rw [mul_one, ← mul_assoc] at b
  rw [mul_smul_comm, smul_mul_assoc] at a
  obtain ⟨B, rfl⟩ := matrix_lt_lem_14 (polynomial_rings_dvd_lem_58 (polynomial_rings_eq_lem_6244 b) (polynomial_rings_dvd_lem_58 (polynomial_rings_eq_lem_6244 a) (matrix_eq_lem_320 _ _)))
  rw [mul_smul_comm, smul_mul_assoc] at h
  exact ⟨B, rfl, matrix_linear_prop_lem_1912 hD h⟩
theorem matrix_linear_exists_lem_1246 {u₁ tensorLiouvilleDef_56 : ℕ → AbelianHeightsNs14 g ℤ} (c₁ : ∀ N N', 0 < N' → N ∣ N' → TensorLiouvilleNs68 N (u₁ N) (u₁ N'))
    (c₂ : ∀ N N', 0 < N' → N ∣ N' → TensorLiouvilleNs68 N (tensorLiouvilleDef_56 N) (tensorLiouvilleDef_56 N')) (i₁ : ∀ N, 0 < N → ∃ v, TensorLiouvilleNs68 N (u₁ N * v) 1)
    {A : AbelianHeightsNs14 g ℤ} {β : AbelianHeightsNs14 g ℚ} (h : CoreArithmeticNs2200 u₁ tensorLiouvilleDef_56 (combinatoricsGraphDef_32 A) β) :
    ∃ B, combinatoricsGraphDef_32 B = β ∧ ∀ N, 0 < N → TensorLiouvilleNs68 N (tensorLiouvilleDef_56 N * A) (B * u₁ N) := by
  obtain ⟨D, A', C, hD, eA, polynomialRingsDef_244, c⟩ := h
  obtain rfl : A' = (D : ℤ) • A := core_arithmetic_exists_lem_626 (by rw [eA, matrix_eq_lem_1510, Int.cast_natCast])
  have k : ∀ N, 0 < N → ∃ B, combinatoricsGraphDef_32 B = β ∧ TensorLiouvilleNs68 N (tensorLiouvilleDef_56 N * A) (B * u₁ N) := fun N hN => by
    have p := Nat.mul_pos hD hN
    obtain ⟨v, core_arithmetic_eq_lem_15176⟩ := i₁ _ p
    obtain ⟨B, rfl, hB⟩ := WittSubspaceNs356 hD (matrix_linear_eq_lem_9064 (Dvd.intro N rfl) core_arithmetic_eq_lem_15176) (c _ p)
    rw [matrix_eq_lem_1510, Int.cast_natCast] at polynomialRingsDef_244
    exact ⟨B, smul_right_injective _ (Nat.cast_ne_zero.2 hD.ne') polynomialRingsDef_244,
      polynomial_rings_dvd_lem_58 (matrix_linear_prop_of_matrix_lem_262 (c₂ N _ p (Dvd.intro_left D rfl)) (polynomial_rings_eq_lem_5264 _ _))
        (polynomial_rings_dvd_lem_58 hB (matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_5264 _ _) (polynomial_rings_eq_lem_6244 (c₁ N _ p (Dvd.intro_left D rfl)))))⟩
  obtain ⟨B, hB, -⟩ := k 1 one_pos
  refine ⟨B, hB, fun N hN => ?_⟩
  obtain ⟨B', hB', h⟩ := k N hN
  rwa [core_arithmetic_exists_lem_626 (hB.trans hB'.symm)]

theorem coeff_eq_lem_2 (h2 : ArtinGaloisNs94) (g2 : IsArtinGaloisExistsPred196) (coreArithmeticDef_2204 : IsArtinGaloisExistsPred34) : CoreArithmeticNs100 := by
  have polynomial_rings_eq_lem_6668 : ∀ g σ (u u' : ℕ → AbelianHeightsNs14 g ℤ) N, 0 < N → TensorLiouvilleNs68 N (u N * u' N) 1 → ∀ x x', IsMatrixLinearExistsPred124 σ u N x x' →
      IsMatrixLinearExistsPred124 σ.symm u' N x' x := by
    rintro g σ u u' N hN c x x' ⟨v, mv, IsNormLePred22⟩
    obtain ⟨v', h_step_hyp_63414, h_eq_hyp_5924⟩ := (coreArithmeticDef_2204 g σ x x' v mv).1
    refine ⟨v', h_step_hyp_63414, ?_⟩
    have a := matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_5264 N (v' N)) (polynomial_rings_dvd_lem_58 (matrix_linear_prop_of_matrix_lem_262 IsNormLePred22 (polynomial_rings_eq_lem_5264 N (u' N))) c)
    have b := matrix_linear_prop_of_matrix_lem_262 (h_eq_hyp_5924 N hN) (polynomial_rings_eq_lem_5264 N (u' N))
    rw [mul_one, ← mul_assoc] at a
    rw [one_mul] at b
    exact polynomial_rings_dvd_lem_58 (polynomial_rings_eq_lem_6244 a) b
  intro g σ τ τ' u mk
  obtain ⟨u', mk', c⟩ := (coreArithmeticDef_2204 g σ τ τ' u mk).1
  refine ⟨⟨u', mk', fun N hN => ⟨c N hN, matrix_linear_exists_lem_498 (c N hN), fun x x' =>
    ⟨polynomial_rings_eq_lem_6668 g σ u u' N hN (matrix_linear_exists_lem_498 (c N hN)) x x', polynomial_rings_eq_lem_6668 g σ.symm u' u N hN (c N hN) x' x⟩⟩⟩, fun γ τ'' u'' m => ?_⟩
  rw [matrix_linear_eq_lem_6006 h2] at m
  obtain ⟨β, hβ, abs_exists_lem_148, e⟩ := g2 g σ τ τ' τ'' u u'' _ ((h2 g).2.1 γ).1 mk m
  obtain ⟨B, rfl, hB⟩ := matrix_linear_exists_lem_1246 mk.core_arithmetic_ne_zero_lem_468 m.core_arithmetic_ne_zero_lem_468 (fun N hN => ⟨u' N, matrix_linear_exists_lem_498 (c N hN)⟩) abs_exists_lem_148
  have j : combinatoricsGraphDef_32 (J (Fin g) ℤ) = J (Fin g) ℚ := matrix_linear_eq_lem_174 (Int.castRingHom ℚ)
  refine ⟨⟨B, SymplecticGroup.mem_iff.2 (core_arithmetic_exists_lem_626 ?_)⟩, by rw [matrix_linear_eq_lem_6006 h2]; exact e, hB⟩
  rw [matrix_eq_lem_772, matrix_eq_lem_772, j]
  exact SymplecticGroup.mem_iff.1 hβ

theorem matrix_linear_eq_lem_7444 : MatrixStruct26 := by
  intro κ κ' _ _ L
  classical
  let f : (κ → ℚ) →ₗ[ℚ] κ' → ℚ := (L.map (Int.cast : ℤ → ℚ)).mulVecLin
  obtain ⟨s₁, h₁⟩ := f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  obtain ⟨s₂, h₂⟩ := (LinearMap.range f).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  have hs : ∀ x, f (s₁ (s₂ (f x))) = f x := fun x => by
    have a : s₂ (f x) = f.rangeRestrict x := LinearMap.congr_fun h₂ (f.rangeRestrict x)
    rw [a]; exact congrArg Subtype.val (LinearMap.congr_fun h₁ (f.rangeRestrict x))
  have cf : ∀ x : κ → ℤ, f (fun j => x j) = fun i => (((L *ᵥ x) i : ℤ) : ℚ) := fun x => by
    funext i; simp [f, Matrix.mulVec, dotProduct]
  obtain ⟨D, hD, r, hr⟩ := prod_exists_lem_4 fun p : κ × κ' => s₁ (s₂ (Pi.single p.2 1)) p.1
  refine ⟨D, hD, fun N x hx => ?_⟩
  choose w hw using hx
  refine ⟨fun j => x j - N * ∑ i, r (j, i) * w i, ?_, fun j => by simp⟩
  have e : f (fun j => x j) = ∑ i, ((N : ℚ) * w i * D) • Pi.single i 1 := by
    rw [cf]; funext i
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hw i]
    push_cast; ring
  have e' : (fun j => ((x j - N * ∑ i, r (j, i) * w i : ℤ) : ℚ)) = (fun j => (x j : ℚ)) - s₁ (s₂ (f fun j => x j)) := by
    funext j
    rw [e, map_sum, map_sum, Pi.sub_apply, Finset.sum_apply]
    push_cast
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← hr]
    congr 1; exact Finset.sum_congr rfl fun i _ => by ring
  have z := cf fun j => x j - N * ∑ i, r (j, i) * w i
  rw [e', map_sub, hs, sub_self] at z
  funext i
  exact Int.cast_eq_zero.1 (congrFun z i).symm

theorem matrix_linear_prop_of_submodule_lem_2 {U : Submodule ℚ (AbelianHeightsNs14 g ℚ)} {N : ℕ} {u v A B : AbelianHeightsNs14 g ℤ} (core_arithmetic_eq_lem_15176 : TensorLiouvilleNs68 N (u * v) 1)
    (hB : combinatoricsGraphDef_32 B ∈ U) (c : TensorLiouvilleNs68 N (u * A) (B * u)) :
    ∃ Z : AbelianHeightsNs14 g ℤ, ((1 : ℕ) : ℚ) • LinearMap.id (R := ℚ) (combinatoricsGraphDef_32 (u * A * v)) - (N : ℚ) • combinatoricsGraphDef_32 Z ∈ U := by
  have b := matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_5264 N B) core_arithmetic_eq_lem_15176
  rw [mul_one, ← mul_assoc] at b
  obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := matrix_eq_lem_130 (polynomial_rings_dvd_lem_58 (matrix_linear_prop_of_matrix_lem_262 c (polynomial_rings_eq_lem_5264 N v)) b)
  exact ⟨Z, by rw [Nat.cast_one, one_smul, LinearMap.id_apply, IsConvexMeasureExistsPred82]; exact hB⟩
theorem abs_le_of_sum_lem {u : ℕ → AbelianHeightsNs14 g ℤ} (core_arithmetic_ne_zero_lem_468 : ∀ N N', 0 < N' → N ∣ N' → TensorLiouvilleNs68 N (u N) (u N')) {N N' : ℕ} (p : 0 < N')
    (d : N ∣ N') {v A C : AbelianHeightsNs14 g ℤ} (core_arithmetic_eq_lem_15176 : TensorLiouvilleNs68 N' (u N' * v) 1) (c : TensorLiouvilleNs68 N (u N' * A * v) C) :
    TensorLiouvilleNs68 N (u N * A) (C * u N) := by
  have a := matrix_linear_prop_of_matrix_lem_262 (matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_6244 (core_arithmetic_ne_zero_lem_468 N _ p d)) (polynomial_rings_eq_lem_5264 N A)) (matrix_linear_eq_lem_9064 d (matrix_linear_exists_lem_498 core_arithmetic_eq_lem_15176))
  rw [mul_one, ← mul_assoc] at a
  exact polynomial_rings_dvd_lem_58 (polynomial_rings_eq_lem_6244 a) (matrix_linear_prop_of_matrix_lem_262 c (polynomial_rings_eq_lem_6244 (core_arithmetic_ne_zero_lem_468 N _ p d)))
theorem matrix_linear_mem_of_submodule_lem_4 {U : Submodule ℚ (AbelianHeightsNs14 g ℚ)} {A : AbelianHeightsNs14 g ℚ}
    (h : ∀ N : ℕ, 0 < N → ∃ Z : AbelianHeightsNs14 g ℤ, A - (N : ℚ) • combinatoricsGraphDef_32 Z ∈ U) : A ∈ U := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff U _).1 fun l hl => ?_
  obtain ⟨F, hF, r, hr⟩ := sum_eq_lem_1712 l
  have k : ∀ N : ℕ, 0 < N → ∃ z : ℤ, (F : ℚ) * l A = N * z := fun N hN => by
    obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := h N hN
    have z := (Submodule.mem_dualAnnihilator l).1 hl _ IsConvexMeasureExistsPred82
    rw [map_sub, map_smul, smul_eq_mul] at z
    exact ⟨_, by rw [← hr Z]; linear_combination (F : ℚ) * z⟩
  obtain ⟨z, hz⟩ := k 1 one_pos
  obtain ⟨w, hw⟩ := k (z.natAbs + 1) (by omega)
  have : z = ((z.natAbs + 1 : ℕ) : ℤ) * w := Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, Int.cast_natCast, ← hw, hz, Nat.cast_one, one_mul])
  have z0 : z = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨w, this⟩ (by simp only [Int.natAbs_natCast]; omega)
  rw [z0, Int.cast_zero, mul_zero] at hz
  exact (mul_eq_zero.1 hz).resolve_left (Nat.cast_ne_zero.2 hF.ne')

def submoduleDef_302 (τ : ArtinGaloisNs1088 g) : Submodule ℚ (AbelianHeightsNs14 g ℚ) where
  carrier := {A | artinGaloisDef_132 τ * toR A = toR A * artinGaloisDef_132 τ}
  add_mem' := fun {A B} a b => by
    have : toR (A + B) = toR A + toR B := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_add, add_mul, a, b]
  zero_mem' := by
    have : toR (0 : AbelianHeightsNs14 g ℚ) = 0 := by ext i j; simp [toR]
    simp [this]
  smul_mem' := fun c A a => by
    have : toR (c • A) = (c : ℝ) • toR A := by ext i j; simp [toR]
    simp only [Set.mem_ofPred_eq] at *
    rw [this, mul_smul_comm, smul_mul_assoc, a]

theorem matrix_linear_eq_lem_12148 (coreArithmeticDef_2204 : IsArtinGaloisExistsPred34) (c0 : CoreArithmeticNs100) (matrix_linear_eq_lem_7444 : MatrixStruct26) : CoreArithmeticNs2540 := by
  rintro g σ τ τ' u mk ⟨-, t, st, ht⟩
  obtain ⟨u', mk', hu'⟩ := (c0 g σ τ τ' u mk).1
  have abs_exists_lem_148 : ∀ A : AbelianHeightsNs14 g ℤ, combinatoricsGraphDef_32 A ∈ submoduleDef_302 τ → ∃ B, combinatoricsGraphDef_32 B ∈ submoduleDef_302 τ' ∧ ∀ N, 0 < N → TensorLiouvilleNs68 N (u N * A * u' N) B := by
    intro A hA
    obtain ⟨φ, l, hφ⟩ := (coreArithmeticDef_2204 g σ τ τ' u mk).2 _ hA
    obtain ⟨B, rfl, hB⟩ := matrix_linear_exists_lem_1246 mk.core_arithmetic_ne_zero_lem_468 mk.core_arithmetic_ne_zero_lem_468 (matrix_linear_exists_lem_62 c0 mk) l
    refine ⟨B, hφ, fun N hN => ?_⟩
    have b := matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_5264 N B) (hu' N hN).2.1
    rw [mul_one, ← mul_assoc] at b
    exact polynomial_rings_dvd_lem_58 (matrix_linear_prop_of_matrix_lem_262 (hB N hN) (polynomial_rings_eq_lem_5264 _ _)) b
  have matrix_linear_eq_lem_4240 : ∀ {D : ℕ} {A : AbelianHeightsNs14 g ℚ} {T : AbelianHeightsNs14 g ℤ}, combinatoricsGraphDef_32 T = (D : ℚ) • A → PolynomialRingsNs660 A → PolynomialRingsNs660 T := fun {D A T} e h => by
    have : matrixLinearDef_1320 g (combinatoricsGraphDef_32 T) = 0 := by rw [e, map_smul, show matrixLinearDef_1320 g A = 0 from h, smul_zero]
    exact matrix_linear_iff_lem_1172.1 this
  obtain ⟨D, hD, T, eT⟩ := core_arithmetic_le_lem_102 t
  obtain ⟨T', -, convexMeasureDef_830⟩ := abs_exists_lem_148 T (eT ▸ (submoduleDef_302 τ).smul_mem _ (ht t st rfl))
  refine ⟨mk.tgt, combinatoricsGraphDef_32 T', ?_, fun A coreArithmeticDef_2880 coreArithmeticDef_2748 => ?_⟩
  · refine matrix_linear_mem_of_submodule_lem_4 (U := ⊥) (A := matrixLinearDef_1320 g (combinatoricsGraphDef_32 T')) fun N hN => ?_
    have := submodule_mem_lem_398 (matrix_eq_lem_1104.1 (convexMeasureDef_830 N hN) ▸ matrix_linear_prop_lem_384 mk hN (hu' N hN).2.1 (matrix_linear_eq_lem_4240 eT st))
    rwa [Nat.cast_one, one_smul] at this
  · obtain ⟨E, hE, A₀, eA⟩ := core_arithmetic_le_lem_102 A
    have h_step_hyp_19482 : A₀ * T' = T' * A₀ := core_arithmetic_exists_lem_626 (by rw [matrix_eq_lem_772, matrix_eq_lem_772, eA, mul_smul_comm, smul_mul_assoc, coreArithmeticDef_2748])
    obtain ⟨F, hF, h⟩ := sum_ne_zero_of_abs_lem matrix_linear_eq_lem_7444 {(matrixLinearDef_1320 g, ⊥), (matrix_linear_le_of_matrix_lem_2 (combinatoricsGraphDef_32 T), ⊥)} (fun K => u' K * A₀ * u K) (by
      rintro _ (rfl | rfl)
      · exact ⟨1, one_pos, fun K hK => submodule_mem_lem_398 (matrix_linear_prop_lem_384 mk' hK (hu' K hK).1 (matrix_linear_eq_lem_4240 eA coreArithmeticDef_2880))⟩
      · refine ⟨1, one_pos, fun K hK => ?_⟩
        have : TensorLiouvilleNs68 K (u' K * A₀ * u K * T - T * (u' K * A₀ * u K)) 0 := by
          have e1 := matrix_eq_lem_1104.1 (convexMeasureDef_830 K hK)
          have e2 := matrix_eq_lem_1104.1 (hu' K hK).1
          have matrix_linear_eq_lem_9940 := congrArg (fun z => matrix_linear_exists_lem_470 K (u' K) * matrix_linear_exists_lem_470 K z * matrix_linear_exists_lem_470 K (u K)) h_step_hyp_19482
          rw [matrix_eq_lem_1104]
          simp only [map_mul, map_one, map_sub, map_zero] at *
          have matrix_linear_eq_lem_662 : ∀ z, matrix_linear_exists_lem_470 K (u' K) * (matrix_linear_exists_lem_470 K (u K) * z) = z := fun z => by rw [← mul_assoc, e2, one_mul]
          simp only [← e1, mul_assoc, e2, matrix_linear_eq_lem_662, mul_one] at matrix_linear_eq_lem_9940
          simp only [mul_assoc, matrix_linear_eq_lem_9940, sub_self]
        obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := matrix_eq_lem_130 this
        refine ⟨Z, ?_⟩
        rw [matrix_linear_eq_lem_9496, matrix_eq_lem_772 _ T, matrix_eq_lem_772 T] at IsConvexMeasureExistsPred82
        rw [Nat.cast_one, one_smul, matrix_linear_eq_lem_7000, IsConvexMeasureExistsPred82, Submodule.mem_bot]
        ext i j; simp [combinatoricsGraphDef_32])
    refine matrix_linear_mem_of_submodule_lem_224 (U := submoduleDef_302 τ') hE (eA ▸ matrix_linear_mem_of_submodule_lem_4 fun N hN => ?_)
    obtain ⟨B, hB, artinGaloisDef_92⟩ := h N hN
    have mvpoly_poly_eq_lem_1986 : PolynomialRingsNs660 (combinatoricsGraphDef_32 B) := hB _ (Or.inl rfl)
    have polynomial_rings_eq_lem_4406 : matrix_linear_le_of_matrix_lem_2 (combinatoricsGraphDef_32 T) (combinatoricsGraphDef_32 B) = 0 := hB _ (Or.inr rfl)
    rw [matrix_linear_eq_lem_7000, eT, mul_smul_comm, smul_mul_assoc, ← smul_sub] at polynomial_rings_eq_lem_4406
    obtain ⟨B', hB', h_step_hyp_11942⟩ := abs_exists_lem_148 B (ht _ mvpoly_poly_eq_lem_1986 (sub_eq_zero.1
      ((smul_eq_zero.1 polynomial_rings_eq_lem_4406).resolve_left (Nat.cast_ne_zero.2 hD.ne'))))
    have a := matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_5264 N (u N)) (abs_le_of_sum_lem mk'.core_arithmetic_ne_zero_lem_468 (Nat.mul_pos hF hN) (Dvd.intro_left F rfl)
      (hu' _ (Nat.mul_pos hF hN)).1 artinGaloisDef_92)
    have b := matrix_linear_prop_of_matrix_lem_262 (hu' N hN).2.1 (polynomial_rings_eq_lem_5264 N A₀)
    rw [← mul_assoc, ← mul_assoc] at a
    rw [one_mul] at b
    obtain ⟨Z, IsConvexMeasureExistsPred82⟩ := matrix_eq_lem_130 (polynomial_rings_dvd_lem_58 (polynomial_rings_eq_lem_6244 b) (polynomial_rings_dvd_lem_58 a (h_step_hyp_11942 N hN)))
    exact ⟨Z, IsConvexMeasureExistsPred82 ▸ hB'⟩

end PolynomialRingsNs244
end MatrixLinearNs2372
