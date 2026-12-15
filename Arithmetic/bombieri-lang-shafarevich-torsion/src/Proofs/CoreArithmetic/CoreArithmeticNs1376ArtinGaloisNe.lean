import Proofs.PolynomialRings.ComplexAnalyticNs108PolynomialRingsStruct336
import Proofs.PolynomialRings.MatrixLinearNs2372MatrixLinearExists

set_option autoImplicit false
noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs1376
open Matrix Complex MatrixLinearNs2372.PolynomialRingsNs244
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}
open MatrixLinearNs2372.ComplexAnalyticNs108

theorem artin_galois_ne_zero_lem_124 (n : ℤ) : ex n = 1 := by
  rw [ex, mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem torus_fourier_ne_zero_lem_4 (z : ℂ) : ex z ≠ 0 := exp_ne_zero _
theorem matrix_linear_ne_zero_lem_140 (z : ℂ) (n : ℕ) : ex z ^ n = ex (n * z) := by
  rw [ex, ex, ← exp_nat_mul]; congr 1; ring
theorem artin_galois_eq_lem_9808 {n : ℕ} (h : 0 < n) : IsPrimitiveRoot (ex (1 / n)) n := by
  have := Complex.isPrimitiveRoot_exp n h.ne'
  rwa [ex, mul_one_div]
theorem core_arithmetic_lt_lem_510 {M : ℕ} (h : 0 < M) (s : ℤ) : ∃ k : ℕ, ex (1 / (8 * M ^ 2)) ^ k = ex (s / M) := by
  have p : 0 < 8 * M ^ 2 := by positivity
  have : NeZero (8 * M ^ 2) := ⟨p.ne'⟩
  have MatrixLinearNs328 : (M : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  obtain ⟨k, -, hk⟩ := (artin_galois_eq_lem_9808 p).eq_pow_of_pow_eq_one (ξ := ex (s / M)) (by
    rw [matrix_linear_ne_zero_lem_140, ← artin_galois_ne_zero_lem_124 (8 * M * s)]; congr 1; push_cast; field_simp)
  exact ⟨k, by rw [← hk]; push_cast; rfl⟩

theorem core_arithmetic_eq_lem_23850 (t0 : IsSumLePred106) {N : ℕ} (hN : 0 < N) (r : ℤ) {a b : artinGaloisDef_1040 g → ℤ} (h : ∀ i, 2 * N * r ∣ a i - b i) :
    ∃ s : ℤ, ∀ τ : ArtinGaloisNs1088 g, (mvpolyPolyDef_720 τ fun i => (a i : ℚ) / N) = ex ((r * s : ℤ) / N) * mvpolyPolyDef_720 τ fun i => (b i : ℚ) / N := by
  choose m hm using h
  have MatrixLinearNs996 : (N : ℚ) ≠ 0 := by positivity
  have WittSubspaceWeightNs10 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨∑ j, (b (.inl j) * m (.inr j) - b (.inr j) * m (.inl j) + 2 * N * r * m (.inl j) * m (.inr j)),
    fun τ => ?_⟩
  have e : (fun i => (a i : ℚ) / N) = fun i => (b i : ℚ) / N + ((2 * r * m i : ℤ) : ℚ) := by
    funext i
    have : (a i : ℚ) = b i + 2 * N * r * m i := by
      exact_mod_cast (by linarith [hm i] : a i = b i + 2 * N * r * m i)
    rw [this]; push_cast; field_simp
  rw [e, (t0 g).1 τ (fun i => (b i : ℚ) / N) fun i => 2 * r * m i]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_div, Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ => by field_simp
theorem core_arithmetic_eq_lem_23184 (t0 : IsSumLePred106) {N : ℕ} (hN : 0 < N) {a b : artinGaloisDef_1040 g → ℤ} (h : ∀ i, (2 * N * N : ℤ) ∣ a i - b i) (τ : ArtinGaloisNs1088 g) :
    (mvpolyPolyDef_720 τ fun i => (a i : ℚ) / N) = mvpolyPolyDef_720 τ fun i => (b i : ℚ) / N := by
  obtain ⟨s, hs⟩ := core_arithmetic_eq_lem_23850 t0 hN N h
  have WittSubspaceWeightNs10 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hs, show (((N * s : ℤ) : ℂ)) / N = s by push_cast; field_simp, artin_galois_ne_zero_lem_124, one_mul]
theorem core_arithmetic_dvd_lem_166 {K : ℕ} {A B : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 K A B) (a : artinGaloisDef_1040 g → ℤ) (i : artinGaloisDef_1040 g) :
    (K : ℤ) ∣ (A *ᵥ a) i - (B *ᵥ a) i := by
  rw [← Pi.sub_apply, ← sub_mulVec]
  exact Finset.dvd_sum (s := Finset.univ) fun j _ => (h i j).mul_right (a j)
theorem core_arithmetic_dvd_lem_24 {K : ℕ} {A : AbelianHeightsNs14 g ℤ} (h : TensorLiouvilleNs68 K A 1) (a : artinGaloisDef_1040 g → ℤ) (i : artinGaloisDef_1040 g) :
    (K : ℤ) ∣ a i - (A *ᵥ a) i := by
  have := core_arithmetic_dvd_lem_166 (polynomial_rings_eq_lem_6244 h) a i
  rwa [one_mulVec] at this
theorem core_arithmetic_eq_lem_6676 (M : ℕ) (τ : ArtinGaloisNs1088 g) (c : MatrixLinearNs1568 g M) : matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c = mvpolyPolyDef_720 τ fun i => (((c i : ℕ) : ℤ) : ℚ) / M := by
  simp [matrix_linear_eq_zero_of_mvpoly_poly_lem_124]
theorem core_arithmetic_exists_lem_744 (l : ℕ) (τ : ArtinGaloisNs1088 g) (a : ArtinGaloisFramesNs g) : coreArithmeticDef_854 (2 * l) τ a = mvpolyPolyDef_720 τ fun i => (a i : ℚ) / (4 * l : ℕ) := by
  unfold coreArithmeticDef_854; congr 1; funext i; push_cast; ring

theorem core_arithmetic_lt_lem_716 (t0 : IsSumLePred106) {M : ℕ} (M0 : 0 < M) (c₀ : MatrixLinearNs1568 g M) {u : ℕ → AbelianHeightsNs14 g ℤ}
    (hu : TensorLiouvilleNs68 (2 * M) (u (2 * M ^ 2)) 1) : ∃ k : ℕ, ∀ σ τ τ', SchemesCurvesNs244 σ τ τ' u → matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ c₀ ≠ 0 →
      matrix_linear_eq_zero_of_mvpoly_poly_lem_124 M τ' c₀ ≠ 0 ∧ (TensorLiouvilleNs68 (2 * M ^ 2) (u (2 * M ^ 2)) 1 → ex (1 / (8 * M ^ 2)) ^ k = 1) ∧
      ∀ l N : ℕ, 0 < N → 32 * l ^ 2 ∣ N → ∀ a,
        σ (subsetEqualIndicator l c₀ τ a) = ex (1 / (8 * M ^ 2)) ^ k * subsetEqualIndicator l c₀ τ' (u N *ᵥ a) := by
  obtain ⟨s, hs⟩ := core_arithmetic_eq_lem_23850 t0 M0 1 (a := fun i => (c₀ i : ℕ)) (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ))
    fun i => by simpa using core_arithmetic_dvd_lem_24 hu (fun i => (c₀ i : ℕ)) i
  obtain ⟨k, hk⟩ := core_arithmetic_lt_lem_510 M0 (1 * s)
  refine ⟨k, fun σ τ τ' m n0 => ?_⟩
  obtain ⟨κ, h_ne_zero_hyp_520, hκ⟩ := m.val
  have e1 := hκ M (2 * M ^ 2) (by positivity) dvd_rfl fun i => (c₀ i : ℕ)
  have e2 := hs τ'
  rw [← core_arithmetic_eq_lem_6676] at e1 e2
  rw [← hk] at e2
  have z0 : ex (1 / (8 * M ^ 2)) ^ k ≠ 0 := pow_ne_zero _ (torus_fourier_ne_zero_lem_4 _)
  have n1 := right_ne_zero_of_mul (e1 ▸ (map_ne_zero σ).2 n0)
  refine ⟨e2 ▸ mul_ne_zero z0 n1, fun h => ?_, fun l N MatrixLinearNs996 d a => ?_⟩
  · rw [core_arithmetic_eq_lem_6676, core_arithmetic_eq_lem_23184 t0 M0 (b := u (2 * M ^ 2) *ᵥ fun i => (c₀ i : ℕ)) fun i => by
      have := core_arithmetic_dvd_lem_24 h (fun i => (c₀ i : ℕ)) i
      push_cast at this
      rwa [mul_assoc, ← sq]] at e2
    exact (mul_eq_right₀ n1).1 e2.symm
  · rw [subsetEqualIndicator, subsetEqualIndicator, map_div₀, core_arithmetic_exists_lem_744, core_arithmetic_exists_lem_744, hκ (4 * l) N MatrixLinearNs996 (by convert d using 1; ring), e1, e2]
    field_simp

theorem core_arithmetic_prop_lem_1070 {K : ℕ} {A : AbelianHeightsNs14 g ℤ} (d : 4 ∣ K) (h : TensorLiouvilleNs68 4 A 1) (h' : TensorLiouvilleNs68 K A 1 ∨ TensorLiouvilleNs68 K A (-1)) :
    TensorLiouvilleNs68 K A 1 := by
  refine h'.elim id fun h' i j => ?_
  have a := h i i
  have b := matrix_linear_eq_lem_9064 d h' i i
  simp only [Matrix.sub_apply, Matrix.neg_apply, one_apply_eq] at a b
  omega

theorem core_arithmetic_eq_lem_24658 (a2 : MatrixLinearNs2) (h4 : IsArtinGaloisMemPred24) (t0 : IsSumLePred106) : IsPolynomialRingsExistsPred286 := by
  rintro g M ⟨-, ⟨𝒯, lv, -⟩, -⟩ c₀ γ hγ combinatoricsGraphDef_634
  have c2 := core_arithmetic_prop_lem_1070 (lv.2.1.mul_left 2) combinatoricsGraphDef_634 (polynomial_rings_prop_lem_1294 lv hγ)
  obtain ⟨k, hk⟩ := core_arithmetic_lt_lem_716 t0 lv.1 c₀ (u := fun _ => γ.1) c2
  refine ⟨c2, k, fun τ hτ n0 => ?_⟩
  obtain ⟨n1, z, h⟩ := hk _ _ _ ((h4 g).2 γ τ hτ (.inl combinatoricsGraphDef_634)) n0
  obtain ⟨s, s0, hs⟩ := ((a2 g M 𝒯 lv).1 γ).1 hγ τ hτ
  refine ⟨n1, ?_, fun l convexMeasureDef_642 => ?_⟩
  · funext c
    rw [artin_galois_eq_lem_56, artin_galois_eq_lem_56, hs]
    exact mul_div_mul_left _ _ s0
  · have h1 : ∀ a, subsetEqualIndicator l c₀ τ a = _ := h l _ (by positivity) dvd_rfl
    refine ⟨h1, fun c => funext fun a => ?_⟩
    rw [h1, z (matrix_linear_eq_lem_9064 ⟨16 * l ^ 2, by ring⟩ c), one_mul, subsetEqualIndicator, subsetEqualIndicator, core_arithmetic_exists_lem_744, core_arithmetic_exists_lem_744,
      core_arithmetic_eq_lem_23184 t0 (by omega) fun i => Dvd.dvd.trans ⟨M ^ 2, by push_cast; ring⟩ (core_arithmetic_dvd_lem_24 c a i)]

end MatrixLinearNs2372.CoreArithmeticNs1376
