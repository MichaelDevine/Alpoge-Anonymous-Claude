import Proofs.ArtinGalois.MatrixLinearNs1854AlgClosureLoc10
import Proofs.PolynomialRings.MatrixLinearNs2372MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs1376
open Matrix Complex MatrixLinearNs2372.PolynomialRingsNs244
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open MatrixLinearNs2372.MatrixLinearNs1854 (MatrixLinearNs68 ArtinGaloisNs2546 CombinatoricsGraphNs1000 IsArtinGaloisMemPred WittSubspaceNs20)

theorem matrix_linear_eq_lem_13822 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A + B) = combinatoricsGraphDef_32 A + combinatoricsGraphDef_32 B := by ext i j; simp [combinatoricsGraphDef_32]
theorem matrix_linear_eq_lem_1468 (A B : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (A - B) = combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 B := by ext i j; simp [combinatoricsGraphDef_32]
theorem matrix_eq_lem_862 (n : ℤ) (A : AbelianHeightsNs14 g ℤ) : combinatoricsGraphDef_32 (n • A) = (n : ℚ) • combinatoricsGraphDef_32 A := by
  ext i j; simp only [combinatoricsGraphDef_32, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul]
theorem matrix_eq_lem_766 (A B : AbelianHeightsNs14 g ℚ) : toR (A * B) = toR A * toR B := Matrix.map_mul (f := Rat.castHom ℝ)
theorem matrix_eq_lem_1460 (A B : AbelianHeightsNs14 g ℚ) : toR (A - B) = toR A - toR B := by ext i j; simp [toR]
theorem submodule_mem_lem_302 {𝔩 : Lie g} {A : AbelianHeightsNs14 g ℚ} (h : A ∈ 𝔩) : toR A ∈ matrixLinearDef_666 𝔩 := Submodule.subset_span ⟨A, h, rfl⟩
theorem matrix_eq_lem_564 (A : AbelianHeightsNs14 g ℚ) : (toR A).trace = (A.trace : ℚ) := by simp [toR, Matrix.trace]
theorem matrix_eq_lem_1304 (A : AbelianHeightsNs14 g ℤ) : (combinatoricsGraphDef_32 A).trace = (A.trace : ℤ) := by simp [combinatoricsGraphDef_32, Matrix.trace]
theorem matrix_iff_lem_130 (N : ℕ) (A : AbelianHeightsNs14 g ℤ) : (matrix_linear_exists_lem_470 N A).trace = (A.trace : ℤ) := by simp [matrix_linear_exists_lem_470, Matrix.trace]
theorem deg_sum_iff_lem {τ : ArtinGaloisNs1088 g} {Y : AbelianHeightsNs14 g ℝ} : Y ∈ norm_sum_le_lem τ ↔ artinGaloisDef_132 τ * Y + Y * artinGaloisDef_132 τ = 0 := Iff.rfl

theorem matrix_linear_eq_lem_9984 (l1 : coefficientNorm) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3436 : MatrixLinearNs2856) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (val_fld_5530 : ArtinGaloisNs2432) {𝔥 𝔩 : Lie g} {τ : ArtinGaloisNs1088 g}
    (a : IsArtinGaloisMemPred 𝔥 τ) (hl : WittSubspaceNs20 𝔩 τ) {C : AbelianHeightsNs14 g ℚ} (hC : C ∈ 𝔥) (o : ∀ Y ∈ 𝔩, (C * Y).trace = 0) :
    artinGaloisDef_132 τ * toR C = toR C * artinGaloisDef_132 τ := by
  have CoreArithmeticNs820 := ((l1 g).1 τ a.1.1).1
  have am := ((core_arithmetic_le_lem_2090 g).2.2.2.2 τ a.1.1).1
  have mvpoly_poly_eq_lem_1986 : ∀ Z ∈ matrixLinearDef_666 𝔥, Z * toR C - toR C * Z ∈ matrixLinearDef_666 (submoduleDef_14 τ) := fun Z IsConvexMeasureExistsPred82 => by
    induction IsConvexMeasureExistsPred82 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      have := submodule_mem_lem_302 (a.2 A hA C hC)
      rwa [matrix_eq_lem_1460, matrix_eq_lem_766, matrix_eq_lem_766] at this
    | zero => simp
    | add x y _ _ hx hy => convert add_mem hx hy using 1; noncomm_ring
    | smul c x _ hx => convert Submodule.smul_mem _ c hx using 1; rw [smul_sub, smul_mul_assoc, mul_smul_comm]
  have polynomial_rings_eq_lem_4406 : artinGaloisDef_132 τ * toR C - toR C * artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔩 := by
    refine (((val_fld_3436 g _ τ ((val_fld_5530 g τ).2.1 _ am).1).2.2.2.1 𝔩 hl.1.1).1.1 hl.2.2.ge) ⟨mvpoly_poly_eq_lem_1986 _ a.1.2.2, deg_sum_iff_lem.2 ?_⟩
    rw [mul_sub, sub_mul, ← mul_assoc, mul_assoc (toR C), CoreArithmeticNs820]; noncomm_ring
  have o' : ∀ Z ∈ matrixLinearDef_666 𝔩, (toR C * Z).trace = 0 := fun Z IsConvexMeasureExistsPred82 => by
    induction IsConvexMeasureExistsPred82 using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨A, hA, rfl⟩ := hx
      exact (congrArg Matrix.trace (matrix_eq_lem_766 C A)).symm.trans (by rw [matrix_eq_lem_564, o A hA, Rat.cast_zero])
    | zero => simp
    | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
    | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]
  refine sub_eq_zero.1 ((core_arithmetic_le_lem_6338 g 𝔩 τ hl.1.1).2.1 _ polynomial_rings_eq_lem_4406 fun Z IsConvexMeasureExistsPred82 => ?_)
  induction IsConvexMeasureExistsPred82 using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨A, hA, rfl⟩ := hx
    have := o' _ (hl.1.1.2.2 A hA)
    rw [mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm (toR C * toR A), ← mul_assoc] at this
    rw [sub_mul, trace_sub, ← neg_sub, neg_eq_zero]
    exact this
  | zero => simp
  | add x y _ _ hx hy => rw [mul_add, trace_add, hx, hy, add_zero]
  | smul c x _ hx => rw [mul_smul_comm, trace_smul, hx, smul_zero]

theorem matrix_linear_prop_lem_1912 {D N : ℕ} (h : 0 < D) {A B : AbelianHeightsNs14 g ℤ} (c : TensorLiouvilleNs68 (D * N) ((D : ℤ) • A) ((D : ℤ) • B)) :
    TensorLiouvilleNs68 N A B := fun i j => by
  have := c i j
  rw [← smul_sub, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul] at this
  exact Int.dvd_of_mul_dvd_mul_left (by positivity) this

theorem matrix_linear_prop_lem_962 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3436 : MatrixLinearNs2856) (val_fld_5530 : ArtinGaloisNs2432) (c0 : CoreArithmeticNs100) (g2 : MatrixLinearNs68) (coreArithmeticDef_2204 : ArtinGaloisNs2546)
    (matrix_linear_eq_lem_266 : CombinatoricsGraphNs1000) {σ : ℂ ≃+* ℂ} {τ : ArtinGaloisNs1088 g} {u : ℕ → AbelianHeightsNs14 g ℤ} (mk : SchemesCurvesNs244 σ τ τ u)
    (h4 : TensorLiouvilleNs68 4 (u 4) 1 ∨ TensorLiouvilleNs68 4 (u 4) (-1)) {𝔥 : Lie g} (a : IsArtinGaloisMemPred 𝔥 τ) : CombinatoricsGraphNs26 u 𝔥 𝔥 := by
  intro N MatrixLinearNs996 A hA
  obtain ⟨𝔩, hl⟩ := (matrix_linear_eq_lem_266 g τ mk.src).2.2.1
  have le : 𝔩 ≤ 𝔥 := hl.2.1.trans (((core_arithmetic_le_lem_2090 g).2.2.2.2 τ mk.src).2 𝔥 a.1.2.2)
  obtain ⟨D, CoreArithmeticNs646, hD⟩ := (core_arithmetic_le_lem_6338 g 𝔩 τ hl.1.1).2.2.1
  obtain ⟨B, hB, o⟩ := hD A
  have p : 0 < D * N := by positivity
  have polynomialRingsDef_244 : combinatoricsGraphDef_32 ((D : ℤ) • A - B) = (D : ℚ) • combinatoricsGraphDef_32 A - combinatoricsGraphDef_32 B := by rw [matrix_linear_eq_lem_1468, matrix_eq_lem_862, Int.cast_natCast]
  have polynomialRingsDef_1172 : combinatoricsGraphDef_32 ((D : ℤ) • A - B) ∈ 𝔥 := polynomialRingsDef_244 ▸ sub_mem (𝔥.smul_mem _ hA) (le hB)
  have mvpoly_poly_coeff_le_lem_92 : TensorLiouvilleNs68 (D * N) _ _ := g2 g σ τ u mk h4 _ p ((D : ℤ) • A - B) (by
    have := matrix_linear_eq_lem_9984 l1 core_arithmetic_le_lem_6338 val_fld_3436 core_arithmetic_le_lem_2090 val_fld_5530 a hl polynomialRingsDef_1172 (polynomialRingsDef_244 ▸ o)
    rw [neg_mul, mul_neg]; exact congrArg Neg.neg this)
  obtain ⟨B', hB', artinGaloisDef_92⟩ := (coreArithmeticDef_2204 g σ τ u _ mk p).2 𝔩 hl B hB
  replace artinGaloisDef_92 : TensorLiouvilleNs68 (D * N) _ _ := artinGaloisDef_92
  have c1 : TensorLiouvilleNs68 (D * N) ((D : ℤ) • (u (D * N) * A)) ((B' + ((D : ℤ) • A - B)) * u (D * N)) := by
    rw [matrix_eq_lem_1104] at artinGaloisDef_92 mvpoly_poly_coeff_le_lem_92 ⊢
    rw [add_mul, map_add, ← artinGaloisDef_92, ← mvpoly_poly_coeff_le_lem_92, ← map_add, ← mul_add, add_sub_cancel, mul_smul_comm]
  obtain ⟨u', -, hu⟩ := (c0 g σ τ τ u mk).1
  have c2 : ∀ i j, (D : ℤ) ∣ (B' + ((D : ℤ) • A - B)) i j := fun i j => by
    have e := matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_5264 _ (B' + ((D : ℤ) • A - B))) (hu _ p).2.1
    rw [← mul_assoc] at e
    have := matrix_linear_eq_lem_9064 (Dvd.intro N rfl) (polynomial_rings_dvd_lem_58 (matrix_linear_prop_of_matrix_lem_262 c1 (polynomial_rings_eq_lem_5264 _ (u' (D * N)))) e) i j
    rw [mul_one, smul_mul_assoc, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact (dvd_sub_right (Dvd.intro _ rfl)).1 this
  choose E hE using c2
  have coreArithmeticDef_222 : B' + ((D : ℤ) • A - B) = (D : ℤ) • Matrix.of E := by ext i j; exact hE i j
  refine ⟨Matrix.of E, ?_, ?_⟩
  · have m : combinatoricsGraphDef_32 (B' + ((D : ℤ) • A - B)) ∈ 𝔥 := matrix_linear_eq_lem_13822 B' _ ▸ add_mem (le hB') polynomialRingsDef_1172
    rw [coreArithmeticDef_222, matrix_eq_lem_862] at m
    have := 𝔥.smul_mem ((D : ℤ) : ℚ)⁻¹ m
    rwa [inv_smul_smul₀ (by positivity)] at this
  · rw [coreArithmeticDef_222, smul_mul_assoc] at c1
    have co := mk.core_arithmetic_ne_zero_lem_468 N (D * N) p (Dvd.intro_left D rfl)
    exact polynomial_rings_dvd_lem_58 (matrix_linear_prop_of_matrix_lem_262 co (polynomial_rings_eq_lem_5264 _ A))
      (polynomial_rings_dvd_lem_58 (matrix_linear_prop_lem_1912 CoreArithmeticNs646 c1) (matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_eq_lem_5264 _ _) (polynomial_rings_eq_lem_6244 co)))

theorem matrix_linear_eq_lem_5024 {𝔥 : Lie g} {D : ℕ} {v : PlacedSiteTensor g ℤ} (p : MatrixLinearNs80 𝔥 D v) (A : AbelianHeightsNs14 g ℤ) {Y : AbelianHeightsNs14 g ℤ} (h : combinatoricsGraphDef_32 Y ∈ 𝔥) :
    (matrix_linear_exists_lem_20 v A * Y).trace = D * (A * Y).trace := by
  have := (p.2 A).2 _ h
  rw [sub_mul, trace_sub, smul_mul_assoc, trace_smul, ← matrix_eq_lem_772, ← matrix_eq_lem_772, matrix_eq_lem_1304, matrix_eq_lem_1304, sub_eq_zero,
    smul_eq_mul] at this
  exact_mod_cast this.symm
theorem matrix_lt_lem_136 {N : ℕ} (v : PlacedSiteTensor g ℤ) {A B : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 N A B) : TensorLiouvilleNs68 N (matrix_linear_exists_lem_20 v A) (matrix_linear_exists_lem_20 v B) := fun i j => by
  simp only [matrix_linear_exists_lem_20, Matrix.sub_apply, Matrix.of_apply]
  rw [← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun q _ => mul_sub (v _ q) _ _ ▸ (h q.1 q.2).mul_left _

theorem matrix_linear_prop_lem_564 {u u' : ℕ → AbelianHeightsNs14 g ℤ} (core_arithmetic_ne_zero_lem_468 : ∀ N N', 0 < N' → N ∣ N' → TensorLiouvilleNs68 N (u N) (u N'))
    (inv : ∀ N, 0 < N → TensorLiouvilleNs68 N (u' N * u N) 1 ∧ TensorLiouvilleNs68 N (u N * u' N) 1) {𝔥 h_step_hyp_41076 : Lie g} (k : CombinatoricsGraphNs26 u 𝔥 h_step_hyp_41076)
    (k' : CombinatoricsGraphNs26 u' h_step_hyp_41076 𝔥) {D : ℕ} {v v' : PlacedSiteTensor g ℤ} (p : MatrixLinearNs80 𝔥 D v) (p' : MatrixLinearNs80 h_step_hyp_41076 D v') {N : ℕ} (MatrixLinearNs996 : 0 < N)
    {A B : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 N (u N * A) (B * u N)) : TensorLiouvilleNs68 N (u N * matrix_linear_exists_lem_20 v A) (matrix_linear_exists_lem_20 v' B * u N) := by
  have q : 0 < D * N := Nat.mul_pos p.1 MatrixLinearNs996
  have d : N ∣ D * N := Dvd.intro_left D rfl
  have co := core_arithmetic_ne_zero_lem_468 N _ q d
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := inv _ q
  obtain ⟨E, hE, IsSumEqPred54⟩ := k _ q (matrix_linear_exists_lem_20 v A) (p.2 A).1
  have linear_recurrence_eq_lem_500 := k' _ q
  generalize u (D * N) = U at *
  generalize u' (D * N) = U' at *
  have artinGaloisDef_92 : TensorLiouvilleNs68 N (U * A * U') B := by
    have a := matrix_eq_lem_1104.1 h
    have b := matrix_eq_lem_1104.1 (matrix_linear_eq_lem_9064 d core_arithmetic_le_lem_2850)
    rw [matrix_eq_lem_1104] at co ⊢
    simp only [map_mul, map_one] at *
    rw [co] at a
    rw [a, mul_assoc, b, mul_one]
  have mZ : combinatoricsGraphDef_32 (E - matrix_linear_exists_lem_20 v' (U * A * U')) ∈ h_step_hyp_41076 := matrix_linear_eq_lem_1468 E _ ▸ sub_mem hE (p'.2 _).1
  have matrixLinearDef_836 : TensorLiouvilleNs68 N E (matrix_linear_exists_lem_20 v' (U * A * U')) := fun i j => by
    obtain ⟨Y', hY', abelianHeightsDef_244⟩ := linear_recurrence_eq_lem_500 _ (p'.2 (single j i 1)).1
    have t1 := matrix_linear_eq_lem_5024 p' (single j i 1) mZ
    have t2 := matrix_linear_eq_lem_5024 p' (U * A * U') (p'.2 (single j i 1)).1
    have matrix_linear_le_lem_2088 := matrix_linear_eq_lem_5024 p A hY'
    generalize matrix_linear_exists_lem_20 v' (single j i 1) = Y at *
    have matrix_linear_lt_lem_352 : ((D * N : ℕ) : ℤ) ∣ (Y * (E - matrix_linear_exists_lem_20 v' (U * A * U'))).trace := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, trace_mul_comm, sub_mul, trace_sub, t2]
      have s : ∀ X : AbelianHeightsNs14 g ℤ, (((U * X * U' * Y).trace : ℤ) : ZMod (D * N)) = ((X * Y').trace : ℤ) := fun X => by
        rw [← matrix_iff_lem_130, ← matrix_iff_lem_130, mul_assoc, mul_assoc, map_mul, trace_mul_comm, map_mul, matrix_eq_lem_1104.1 abelianHeightsDef_244, mul_assoc,
          map_mul, mul_assoc, ← map_mul _ U', matrix_eq_lem_1104.1 core_arithmetic_le_lem_4728, map_one, mul_one, map_mul]
      have s2 : (((E * Y).trace : ℤ) : ZMod (D * N)) = ((U * matrix_linear_exists_lem_20 v A * U' * Y).trace : ℤ) := by
        rw [← matrix_iff_lem_130, ← matrix_iff_lem_130, map_mul _ _ Y, map_mul _ _ Y, map_mul _ _ U', matrix_eq_lem_1104.1 IsSumEqPred54, map_mul, mul_assoc _ (matrix_linear_exists_lem_470 _ U),
          ← map_mul _ U, matrix_eq_lem_1104.1 core_arithmetic_le_lem_2850, map_one, mul_one]
      rw [Int.cast_sub, Int.cast_mul, s2, s, s, matrix_linear_le_lem_2088, Int.cast_mul, sub_self]
    rw [t1, trace_single_mul, one_smul, Nat.cast_mul] at matrix_linear_lt_lem_352
    exact Int.dvd_of_mul_dvd_mul_left (by have := p.1; positivity) matrix_linear_lt_lem_352
  exact polynomial_rings_dvd_lem_58 (matrix_linear_prop_of_matrix_lem_262 co (polynomial_rings_eq_lem_5264 _ _)) (polynomial_rings_dvd_lem_58 (matrix_linear_eq_lem_9064 d IsSumEqPred54)
    (matrix_linear_prop_of_matrix_lem_262 (polynomial_rings_dvd_lem_58 matrixLinearDef_836 (matrix_lt_lem_136 v' artinGaloisDef_92)) (polynomial_rings_eq_lem_6244 co)))

theorem matrix_linear_prop_lem_218 (l1 : coefficientNorm) (core_arithmetic_le_lem_2090 : ConvexMeasureNs386) (core_arithmetic_le_lem_6338 : MatrixLinearNs992) (val_fld_3436 : MatrixLinearNs2856) (val_fld_5530 : ArtinGaloisNs2432) (c0 : CoreArithmeticNs100) (g2 : MatrixLinearNs68) (coreArithmeticDef_2204 : ArtinGaloisNs2546)
    (matrix_linear_eq_lem_266 : CombinatoricsGraphNs1000) {σ : ℂ ≃+* ℂ} {τ : ArtinGaloisNs1088 g} {u : ℕ → AbelianHeightsNs14 g ℤ} (mk : SchemesCurvesNs244 σ τ τ u)
    (h4 : TensorLiouvilleNs68 4 (u 4) 1 ∨ TensorLiouvilleNs68 4 (u 4) (-1)) {𝔥 : Lie g} (a : IsArtinGaloisMemPred 𝔥 τ) {D : ℕ} {v : PlacedSiteTensor g ℤ} (p : MatrixLinearNs80 𝔥 D v)
    {N : ℕ} (MatrixLinearNs996 : 0 < N) {A B : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 N (u N * A) (B * u N)) :
    TensorLiouvilleNs68 N (u N * matrix_linear_exists_lem_20 v A) (matrix_linear_exists_lem_20 v B * u N) := by
  obtain ⟨u', mk', hu⟩ := (c0 g σ τ τ u mk).1
  refine matrix_linear_prop_lem_564 mk.core_arithmetic_ne_zero_lem_468 (fun N h => ⟨(hu N h).1, (hu N h).2.1⟩)
    (matrix_linear_prop_lem_962 l1 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 val_fld_3436 val_fld_5530 c0 g2 coreArithmeticDef_2204 matrix_linear_eq_lem_266 mk h4 a)
    (matrix_linear_prop_lem_962 l1 core_arithmetic_le_lem_2090 core_arithmetic_le_lem_6338 val_fld_3436 val_fld_5530 c0 g2 coreArithmeticDef_2204 matrix_linear_eq_lem_266 mk' (h4.imp (fun h => ?_) fun h => ?_) a) p p MatrixLinearNs996 h
  all_goals
    have e := matrix_eq_lem_1104.1 (hu 4 (by norm_num)).1
    rw [matrix_eq_lem_1104] at h ⊢
    rw [map_mul, h] at e
    simpa [neg_eq_iff_eq_neg] using e

end MatrixLinearNs2372.CoreArithmeticNs1376
