import Proofs.ArtinGalois.MatrixLinearNs2372ArtinGalois1040
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex Filter Topology

theorem artin_galois_eq_lem_10166 (a b : ℂ) : ex (a + b) = ex a * ex b := by simp [ex, mul_add, exp_add]
theorem torus_fourier_ne_zero_lem : ex 0 = 1 := by simp [ex]
theorem torus_fourier_ne_zero_lem_4 (a : ℂ) : ex a ≠ 0 := exp_ne_zero _
theorem artin_galois_ne_zero_lem_124 (n : ℤ) : ex n = 1 := by
  unfold ex; rw [mul_comm]; exact exp_int_mul_two_pi_mul_I n
theorem complex_analytic_eq_lem_138 {a : ℂ} (h : ex a = 1) : ∃ n : ℤ, a = n := by
  obtain ⟨n, hn⟩ := exp_eq_one_iff.1 h
  exact ⟨n, mul_left_cancel₀ two_pi_I_ne_zero (by rw [hn]; ring)⟩
theorem complex_analytic_exists_lem_2 {a b : ℂ} (n : ℤ) (h : a = b + n) : ex a = ex b := by rw [h, artin_galois_eq_lem_10166, artin_galois_ne_zero_lem_124, mul_one]
theorem complex_analytic_eq_lem_660 {a b : ℂ} (h : ex a = ex b) : ∃ n : ℤ, a = b + n := by
  obtain ⟨n, hn⟩ := complex_analytic_eq_lem_138 (a := a - b) (mul_right_cancel₀ (torus_fourier_ne_zero_lem_4 b) (by rw [← artin_galois_eq_lem_10166, one_mul, sub_add_cancel, h]))
  exact ⟨n, by rw [← hn]; ring⟩
theorem exp_norm_eq_lem_4 (a : ℂ) : ‖ex a‖ = Real.exp (-(2 * Real.pi * a.im)) := by
  unfold ex; rw [norm_exp]; congr 1; simp
theorem polynomial_rings_eq_lem_1718 (a : ℂ) (n : ℤ) : ex (n * a) = ex a ^ n := by
  unfold ex; rw [← exp_int_mul]; congr 1; ring
@[fun_prop] theorem diff_cont_eq_lem_2 : Differentiable ℂ ex := by unfold ex; fun_prop
@[fun_prop] theorem cont_matrix_eq_lem_12 : Continuous ex := diff_cont_eq_lem_2.continuous

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def polynomial_rings_eq_of_matrix_lem_166 : Matrix ι ι ℤ →+* Matrix ι ι ℂ := (Int.castRingHom ℂ).mapMatrix
def matrixMatrixDef_14 : Matrix ι ι ℝ →+* Matrix ι ι ℂ := ofRealHom.mapMatrix
def artin_galois_iff_lem_86 : Matrix ι ι ℤ →+* Matrix ι ι ℝ := (Int.castRingHom ℝ).mapMatrix
theorem matrix_eq_lem_2764 (X : Matrix ι ι ℤ) (i j : ι) : polynomial_rings_eq_of_matrix_lem_166 X i j = X i j := rfl
theorem matrix_eq_lem_1272 (X : Matrix ι ι ℝ) (i j : ι) : matrixMatrixDef_14 X i j = X i j := rfl
theorem matrix_eq_lem_1920 (X : Matrix ι ι ℤ) (i j : ι) : artin_galois_iff_lem_86 X i j = X i j := rfl
theorem matrix_eq_lem_1354 (X : Matrix ι ι ℤ) : polynomial_rings_eq_of_matrix_lem_166 Xᵀ = (polynomial_rings_eq_of_matrix_lem_166 X)ᵀ := rfl
theorem matrix_eq_lem_2690 (X : Matrix ι ι ℝ) : matrixMatrixDef_14 Xᵀ = (matrixMatrixDef_14 X)ᵀ := rfl
theorem matrix_eq_lem_1882 (X : Matrix ι ι ℤ) : artin_galois_iff_lem_86 Xᵀ = (artin_galois_iff_lem_86 X)ᵀ := rfl
theorem matrix_eq_lem_2388 (X : Matrix ι ι ℤ) : matrixMatrixDef_14 (artin_galois_iff_lem_86 X) = polynomial_rings_eq_of_matrix_lem_166 X := by ext i j; simp [matrix_eq_lem_1272, matrix_eq_lem_1920, matrix_eq_lem_2764]
theorem matrix_eq_lem_2880 (n : ℤ) (X : Matrix ι ι ℤ) : polynomial_rings_eq_of_matrix_lem_166 (n • X) = (n : ℂ) • polynomial_rings_eq_of_matrix_lem_166 X := by
  ext i j; rw [matrix_eq_lem_2764, Matrix.smul_apply, Matrix.smul_apply, matrix_eq_lem_2764]; simp

def submoduleDef_248 {ι : Type} : (ι → ℤ) →+ (ι → ℂ) where
  toFun m i := m i
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
def sumDef {ι : Type} (r : ι → ℝ) : ι → ℂ := fun i => r i
theorem complex_analytic_eq_lem_268 {ι : Type} (m : ι → ℤ) (i : ι) : submoduleDef_248 m i = m i := rfl
theorem matrix_eq_lem_2930 {ι : Type} (n : ℤ) (m : ι → ℤ) : submoduleDef_248 (n • m) = (n : ℂ) • submoduleDef_248 m := by ext; simp [complex_analytic_eq_lem_268]
theorem matrix_eq_lem_1022 (X : Matrix ι ι ℤ) (m : ι → ℤ) : polynomial_rings_eq_of_matrix_lem_166 X *ᵥ submoduleDef_248 m = submoduleDef_248 (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, matrix_eq_lem_2764, complex_analytic_eq_lem_268]
theorem complex_analytic_eq_of_matrix_lem_26 (X : Matrix ι ι ℝ) (m : ι → ℝ) : matrixMatrixDef_14 X *ᵥ sumDef m = sumDef (X *ᵥ m) := by
  ext i; simp [mulVec, dotProduct, matrix_eq_lem_1272, sumDef]
def complexAnalyticDef_22 (ι : Type) : AddSubgroup (ι → ℂ) := submoduleDef_248.range
def ComplexAnalyticNs62 {ι : Type} (y : ι → ℂ) : Prop := ∃ N : ℕ, 0 < N ∧ (N : ℂ) • y ∈ complexAnalyticDef_22 ι
def PolynomialRingsNs1248 {ι : Type} (y : ι → ℂ) : Prop := ∀ i, (y i).im = 0
theorem matrix_mem_lem_242 {ι : Type} (m : ι → ℤ) : submoduleDef_248 m ∈ complexAnalyticDef_22 ι := ⟨m, rfl⟩
theorem complex_analytic_mem_of_matrix_lem (X : Matrix ι ι ℤ) {v : ι → ℂ} (h : v ∈ complexAnalyticDef_22 ι) : polynomial_rings_eq_of_matrix_lem_166 X *ᵥ v ∈ complexAnalyticDef_22 ι := by
  obtain ⟨m, rfl⟩ := h; rw [matrix_eq_lem_1022]; exact matrix_mem_lem_242 _
theorem complex_analytic_mem_lem_12 {ι : Type} (n : ℤ) {v : ι → ℂ} (h : v ∈ complexAnalyticDef_22 ι) : (n : ℂ) • v ∈ complexAnalyticDef_22 ι := by
  obtain ⟨m, rfl⟩ := h; rw [← matrix_eq_lem_2930]; exact matrix_mem_lem_242 _
theorem complex_analytic_mem_lem_140 {ι : Type} (n : ℕ) {v : ι → ℂ} (h : v ∈ complexAnalyticDef_22 ι) : (n : ℂ) • v ∈ complexAnalyticDef_22 ι := by
  simpa using complex_analytic_mem_lem_12 (n : ℤ) h
theorem complex_analytic_mem_lem_70 {ι : Type} {N N' : ℕ} (hd : N ∣ N') {v : ι → ℂ} (h : (N : ℂ) • v ∈ complexAnalyticDef_22 ι) : (N' : ℂ) • v ∈ complexAnalyticDef_22 ι := by
  obtain ⟨e, rfl⟩ := hd
  have := complex_analytic_mem_lem_140 e h
  rwa [smul_smul, mul_comm, ← Nat.cast_mul] at this
theorem complex_analytic_mem_of_matrix_lem_2 (X : Matrix ι ι ℤ) {c : ℂ} {v : ι → ℂ} (h : c • v ∈ complexAnalyticDef_22 ι) : c • polynomial_rings_eq_of_matrix_lem_166 X *ᵥ v ∈ complexAnalyticDef_22 ι := by
  rw [← mulVec_smul]; exact complex_analytic_mem_of_matrix_lem X h
theorem ComplexAnalyticNs62.core_arithmetic_le_lem_14 {ι : Type} {y : ι → ℂ} (h : ComplexAnalyticNs62 y) : PolynomialRingsNs1248 y := by
  obtain ⟨N, hN, m, hm⟩ := h
  intro i
  have := congrArg im (congrFun hm i)
  simp [complex_analytic_eq_lem_268] at this
  rcases this with h | h
  · omega
  · exact h
theorem ComplexAnalyticNs62.add {ι : Type} {x y : ι → ℂ} (hx : ComplexAnalyticNs62 x) (hy : ComplexAnalyticNs62 y) : ComplexAnalyticNs62 (x + y) := by
  obtain ⟨N, hN, h⟩ := hx
  obtain ⟨N', hN', h'⟩ := hy
  exact ⟨N * N', by positivity, by
    rw [smul_add]; exact add_mem (complex_analytic_mem_lem_70 (Dvd.intro _ rfl) h) (complex_analytic_mem_lem_70 (Dvd.intro_left _ rfl) h')⟩
theorem complex_analytic_lt_lem_34 {ι : Type} {y : ι → ℂ} (h : y ∈ complexAnalyticDef_22 ι) : ComplexAnalyticNs62 y := ⟨1, one_pos, by simpa using h⟩
theorem ComplexAnalyticNs62.core_arithmetic_eq_lem_300 {ι : Type} {y : ι → ℂ} (h : ComplexAnalyticNs62 y) {D : ℕ} (hD : 0 < D) : ComplexAnalyticNs62 ((D : ℂ)⁻¹ • y) := by
  obtain ⟨N, hN, h⟩ := h
  refine ⟨N * D, by positivity, ?_⟩
  have : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  rw [smul_smul]; convert h using 2; push_cast; field_simp
theorem ComplexAnalyticNs62.mul {y : ι → ℂ} (h : ComplexAnalyticNs62 y) (X : Matrix ι ι ℤ) : ComplexAnalyticNs62 (polynomial_rings_eq_of_matrix_lem_166 X *ᵥ y) := by
  obtain ⟨N, hN, h⟩ := h; exact ⟨N, hN, complex_analytic_mem_of_matrix_lem_2 X h⟩
theorem complex_analytic_eq_lem_640 {ι : Type} (r : ι → ℝ) : PolynomialRingsNs1248 (sumDef r) := fun i => by simp [sumDef]
theorem PolynomialRingsNs1248.eq {ι : Type} {y : ι → ℂ} (h : PolynomialRingsNs1248 y) : y = sumDef fun i => (y i).re := by
  ext i; apply Complex.ext <;> simp [sumDef, h i]
omit [DecidableEq ι] in
theorem prod_exists_lem_20 (q : ι → ℚ) : ComplexAnalyticNs62 (fun i => (q i : ℂ)) := by
  refine ⟨∏ i, (q i).den, Finset.prod_pos fun i _ => (q i).den_pos, ?_⟩
  have : ∀ i, ∃ n : ℤ, (n : ℂ) = ((∏ i, (q i).den : ℕ) : ℂ) * q i := fun i => by
    obtain ⟨e, he⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    refine ⟨e * (q i).num, ?_⟩
    have h : ((q i).den : ℂ) * q i = (q i).num := by exact_mod_cast Rat.den_mul_eq_num (q i)
    rw [he]; push_cast; rw [← h]; ring
  choose n hn using this
  exact ⟨n, by ext i; simpa [complex_analytic_eq_lem_268] using hn i⟩
omit [DecidableEq ι] in
theorem complex_analytic_prop_of_closed_abs_lem {P : (ι → ℂ) → Prop} (hP : IsClosed {y | P y}) (h : ∀ y, ComplexAnalyticNs62 y → P y) {y : ι → ℂ} (hy : PolynomialRingsNs1248 y) :
    P y := by
  rw [hy.eq]
  have hd : DenseRange (Pi.map fun _ : ι => (Rat.cast : ℚ → ℝ)) := DenseRange.piMap fun _ => Rat.denseRange_cast
  refine hd.induction_on (p := fun r => P (sumDef r)) _ (hP.preimage (f := sumDef) (by unfold sumDef; fun_prop)) fun q => ?_
  convert h _ (prod_exists_lem_20 q) using 1
  ext i; simp [sumDef]

def artinGaloisDef_26 (Ω : Matrix ι ι ℤ) (x y : ι → ℂ) : ℂ := x ⬝ᵥ polynomial_rings_eq_of_matrix_lem_166 Ω *ᵥ y
section
variable (Ω : Matrix ι ι ℤ) (x y z : ι → ℂ) (c : ℂ)
theorem complex_analytic_eq_lem_564 : artinGaloisDef_26 Ω (x + y) z = artinGaloisDef_26 Ω x z + artinGaloisDef_26 Ω y z := by simp [artinGaloisDef_26]
theorem complex_analytic_eq_lem_866 : artinGaloisDef_26 Ω x (y + z) = artinGaloisDef_26 Ω x y + artinGaloisDef_26 Ω x z := by simp [artinGaloisDef_26, mulVec_add]
theorem complex_analytic_eq_lem_218 : artinGaloisDef_26 Ω (c • x) y = c * artinGaloisDef_26 Ω x y := by simp [artinGaloisDef_26]
theorem complex_analytic_eq_zero_lem_10 : artinGaloisDef_26 Ω x (c • y) = c * artinGaloisDef_26 Ω x y := by simp [artinGaloisDef_26, mulVec_smul]
theorem complex_analytic_eq_zero_lem_70 : artinGaloisDef_26 Ω 0 y = 0 := by simp [artinGaloisDef_26]
theorem matrix_eq_zero_lem_200 : artinGaloisDef_26 Ω x 0 = 0 := by simp [artinGaloisDef_26]
theorem matrix_exists_lem_178 (a : Matrix ι ι ℂ) : artinGaloisDef_26 Ω (a *ᵥ x) (a *ᵥ y) = x ⬝ᵥ (aᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * a) *ᵥ y := by
  unfold artinGaloisDef_26; rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
end
theorem complex_analytic_eq_of_matrix_lem_16 (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : x ∈ complexAnalyticDef_22 ι) (hy : y ∈ complexAnalyticDef_22 ι) : ∃ n : ℤ, artinGaloisDef_26 Ω x y = n := by
  obtain ⟨m, rfl⟩ := hx
  obtain ⟨m', h⟩ := complex_analytic_mem_of_matrix_lem Ω hy
  exact ⟨m ⬝ᵥ m', by unfold artinGaloisDef_26; rw [← h]; simp [dotProduct, complex_analytic_eq_lem_268]⟩
theorem matrix_eq_zero_lem_110 (Ω : Matrix ι ι ℤ) {x y : ι → ℂ} (hx : PolynomialRingsNs1248 x) (hy : PolynomialRingsNs1248 y) : (artinGaloisDef_26 Ω x y).im = 0 := by
  rw [hx.eq, hy.eq, artinGaloisDef_26, ← matrix_eq_lem_2388, complex_analytic_eq_of_matrix_lem_26]; simp [dotProduct, sumDef]
structure PolynomialRingsNs232 (Ω : Matrix ι ι ℤ) : Prop where
  mvpolyPolySumDef_28 : Ωᵀ = -Ω
  sq : Ω * Ω = -1
theorem PolynomialRingsNs232.matrix_linear_mem_lem_14 {Ω : Matrix ι ι ℤ} (h : PolynomialRingsNs232 Ω) (x y : ι → ℂ) : artinGaloisDef_26 Ω x y + artinGaloisDef_26 Ω y x = 0 := by
  unfold artinGaloisDef_26
  rw [dotProduct_mulVec y, ← mulVec_transpose, ← matrix_eq_lem_1354, h.mvpolyPolySumDef_28, map_neg, neg_mulVec, dotProduct_comm]; simp
theorem PolynomialRingsNs232.det_sum_exists_lem {Ω : Matrix ι ι ℤ} (h : PolynomialRingsNs232 Ω) (x y : ι → ℂ) : artinGaloisDef_26 Ω x (polynomial_rings_eq_of_matrix_lem_166 (-Ω) *ᵥ y) = x ⬝ᵥ y := by
  unfold artinGaloisDef_26; rw [mulVec_mulVec, ← map_mul, mul_neg, h.sq]; simp

def ComplexAnalyticNs196 {ι : Type} (f : (ι → ℂ) → ℂ) : Prop :=
  Continuous f ∧ ∀ p q : ι → ℂ, Differentiable ℂ fun ζ : ℂ => f (p + ζ • q)
theorem ComplexAnalyticNs196.add {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : ComplexAnalyticNs196 f) (h' : ComplexAnalyticNs196 f') : ComplexAnalyticNs196 (fun y => f y + f' y) :=
  ⟨h.1.add h'.1, fun p q => (h.2 p q).add (h'.2 p q)⟩
theorem ComplexAnalyticNs196.mul {ι : Type} {f f' : (ι → ℂ) → ℂ} (h : ComplexAnalyticNs196 f) (h' : ComplexAnalyticNs196 f') : ComplexAnalyticNs196 (fun y => f y * f' y) :=
  ⟨h.1.mul h'.1, fun p q => (h.2 p q).mul (h'.2 p q)⟩
theorem complex_analytic_eq_lem_110 {ι : Type} (c : ℂ) : ComplexAnalyticNs196 (fun _ : ι → ℂ => c) := ⟨continuous_const, fun _ _ => differentiable_const _⟩
theorem ComplexAnalyticNs196.comp {ι κ : Type} [Fintype κ] {f : (ι → ℂ) → ℂ} (h : ComplexAnalyticNs196 f) (T : (κ → ℂ) →ₗ[ℂ] (ι → ℂ)) (c : ι → ℂ) :
    ComplexAnalyticNs196 fun y => f (T y + c) := by
  refine ⟨h.1.comp (T.continuous_of_finiteDimensional.add continuous_const), fun p q => ?_⟩
  convert h.2 (T p + c) (T q) using 3
  simp only [map_add, map_smul]; abel
theorem matrix_eq_lem_482 {κ : Type} [Fintype κ] (x : κ → ℂ) (c : ℂ) : ComplexAnalyticNs196 fun y => ex (c * (x ⬝ᵥ y)) := by
  refine ⟨by unfold dotProduct; fun_prop, fun p q => ?_⟩
  simp only [dotProduct_add, dotProduct_smul, smul_eq_mul]; fun_prop
theorem diff_eq_zero_of_matrix_lem (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : ComplexAnalyticNs196 fun y => ex (-artinGaloisDef_26 Ω x y / 2) := by
  convert matrix_eq_lem_482 (x ᵥ* polynomial_rings_eq_of_matrix_lem_166 Ω) (-1 / 2) using 3
  rw [artinGaloisDef_26, dotProduct_mulVec]; ring
theorem complex_analytic_eq_zero_of_diff_lem {h : ℂ → ℂ} (hd : Differentiable ℂ h) (h0 : ∀ x : ℝ, h x = 0) (z : ℂ) : h z = 0 := by
  have : h = fun _ => 0 := by
    refine AnalyticOnNhd.eq_of_frequently_eq (z₀ := 0) (fun x _ => hd.analyticAt x) analyticOnNhd_const ?_
    have ht : Tendsto (fun x : ℝ => (x : ℂ)) (𝓝[≠] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto' 0 0 rfl).mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x hx => by simpa using hx)
    exact ht.frequently (Frequently.of_forall h0)
  rw [this]
theorem ComplexAnalyticNs196.complex_analytic_eq_zero_lem_64 {ι : Type} {f : (ι → ℂ) → ℂ} (h : ComplexAnalyticNs196 f) (h0 : ∀ y, PolynomialRingsNs1248 y → f y = 0) (y : ι → ℂ) : f y = 0 := by
  have := complex_analytic_eq_zero_of_diff_lem (h.2 (sumDef fun i => (y i).re) (sumDef fun i => (y i).im)) (fun x => h0 _ fun i => by simp [sumDef]) I
  convert this using 2
  ext i; apply Complex.ext <;> simp [sumDef]
omit [DecidableEq ι] in
theorem ComplexAnalyticNs196.sum_eq_of_matrix_lem_2 {f f' : (ι → ℂ) → ℂ} (h : ComplexAnalyticNs196 f) (h' : ComplexAnalyticNs196 f') (h0 : ∀ y, ComplexAnalyticNs62 y → f y = f' y) (y : ι → ℂ) :
    f y = f' y := by
  have := (h.add ((complex_analytic_eq_lem_110 (-1)).mul h')).complex_analytic_eq_zero_lem_64 (fun y hy => by
    have : f y = f' y := complex_analytic_prop_of_closed_abs_lem (isClosed_eq h.1 h'.1) h0 hy
    rw [this]; ring) y
  linear_combination this

def L (Ω : Matrix ι ι ℤ) (x : ι → ℂ) : ((ι → ℂ) → ℂ) →ₗ[ℂ] ((ι → ℂ) → ℂ) where
  toFun f y := ex (-artinGaloisDef_26 Ω x y / 2) * f (y + x)
  map_add' f f' := by ext y; simp [mul_add]
  map_smul' c f := by ext y; simp [mul_left_comm]
theorem complex_analytic_eq_of_matrix_lem (Ω : Matrix ι ι ℤ) (x : ι → ℂ) (f : (ι → ℂ) → ℂ) (y : ι → ℂ) :
    L Ω x f y = ex (-artinGaloisDef_26 Ω x y / 2) * f (y + x) := rfl
theorem matrix_eq_lem_1284 (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) : L Ω 0 f = f := by ext y; simp [complex_analytic_eq_of_matrix_lem, complex_analytic_eq_zero_lem_70, torus_fourier_ne_zero_lem]
theorem complex_analytic_eq_of_matrix_lem_22 {Ω : Matrix ι ι ℤ} (h : PolynomialRingsNs232 Ω) (x x' : ι → ℂ) (f : (ι → ℂ) → ℂ) :
    L Ω x (L Ω x' f) = ex (artinGaloisDef_26 Ω x x' / 2) • L Ω (x + x') f := by
  ext y
  simp only [complex_analytic_eq_of_matrix_lem, Pi.smul_apply, smul_eq_mul, ← mul_assoc, ← artin_galois_eq_lem_10166, add_assoc, complex_analytic_eq_lem_564, complex_analytic_eq_lem_866]
  congr 2; linear_combination (-1 / 2) * h.matrix_linear_mem_lem_14 x x'
theorem complex_analytic_ne_zero_of_matrix_lem_2 {Ω : Matrix ι ι ℤ} (x : ι → ℂ) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) : L Ω x f ≠ 0 := by
  intro h; apply hf; ext y
  have := congrFun h (y - x)
  simpa [complex_analytic_eq_of_matrix_lem, torus_fourier_ne_zero_lem_4] using this
def ConvexMeasureConeNs2 (Ω : Matrix ι ι ℤ) (f : (ι → ℂ) → ℂ) (v : ι → ℂ) : Prop := ∀ y, f (y + v) = ex (-artinGaloisDef_26 Ω v y / 2) * f y
def submoduleMatrixDef (Ω : Matrix ι ι ℤ) (J : Matrix ι ι ℝ) : Submodule ℂ ((ι → ℂ) → ℂ) where
  carrier := {f | ComplexAnalyticNs196 f ∧ ∀ v, matrixMatrixDef_14 J *ᵥ v = I • v → ConvexMeasureConeNs2 Ω f v}
  zero_mem' := ⟨complex_analytic_eq_lem_110 0, fun _ _ _ => by simp⟩
  add_mem' h h' := ⟨h.1.add h'.1, fun v core_arithmetic_eq_lem_15176 y => by simp [h.2 v core_arithmetic_eq_lem_15176 y, h'.2 v core_arithmetic_eq_lem_15176 y, mul_add]⟩
  smul_mem' c f h := ⟨(complex_analytic_eq_lem_110 c).mul h.1, fun v core_arithmetic_eq_lem_15176 y => by simp [h.2 v core_arithmetic_eq_lem_15176 y, mul_left_comm]⟩
theorem complex_analytic_mem_of_matrix_lem_6 {Ω : Matrix ι ι ℤ} (h : PolynomialRingsNs232 Ω) {J : Matrix ι ι ℝ} {f : (ι → ℂ) → ℂ} (hf : f ∈ submoduleMatrixDef Ω J) (x : ι → ℂ) :
    L Ω x f ∈ submoduleMatrixDef Ω J := by
  refine ⟨(diff_eq_zero_of_matrix_lem Ω x).mul (hf.1.comp LinearMap.id x), fun v core_arithmetic_eq_lem_15176 y => ?_⟩
  rw [complex_analytic_eq_of_matrix_lem, complex_analytic_eq_of_matrix_lem, add_right_comm, hf.2 v core_arithmetic_eq_lem_15176]
  simp only [← mul_assoc, ← artin_galois_eq_lem_10166, complex_analytic_eq_lem_866]
  congr 2; linear_combination (-1 / 2) * h.matrix_linear_mem_lem_14 x v
theorem complex_analytic_mem_of_matrix_lem_4 {Ω : Matrix ι ι ℤ} {J J' : Matrix ι ι ℝ} {a : Matrix ι ι ℂ} (ha : aᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * a = polynomial_rings_eq_of_matrix_lem_166 Ω)
    (matrix_eq_zero_lem_168 : a * matrixMatrixDef_14 J = matrixMatrixDef_14 J' * a) {f : (ι → ℂ) → ℂ} (hf : f ∈ submoduleMatrixDef Ω J') : (fun y => f (a *ᵥ y)) ∈ submoduleMatrixDef Ω J := by
  refine ⟨by simpa using hf.1.comp a.mulVecLin 0, fun v core_arithmetic_eq_lem_15176 y => ?_⟩
  have := hf.2 (a *ᵥ v) (by rw [mulVec_mulVec, ← matrix_eq_zero_lem_168, ← mulVec_mulVec, core_arithmetic_eq_lem_15176, mulVec_smul]) (a *ᵥ y)
  rw [matrix_exists_lem_178, ha] at this
  simpa [mulVec_add, artinGaloisDef_26] using this
theorem complex_analytic_eq_of_matrix_lem_14 {Ω : Matrix ι ι ℤ} {a : Matrix ι ι ℂ} (ha : aᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * a = polynomial_rings_eq_of_matrix_lem_166 Ω) (f : (ι → ℂ) → ℂ) (x y : ι → ℂ) :
    L Ω x (fun y => f (a *ᵥ y)) y = L Ω (a *ᵥ x) f (a *ᵥ y) := by
  rw [complex_analytic_eq_of_matrix_lem, complex_analytic_eq_of_matrix_lem, matrix_exists_lem_178, ha, mulVec_add]; rfl
theorem IsCoreArithmeticEqPred2 {Ω : Matrix ι ι ℤ} (h : PolynomialRingsNs232 Ω) {f : (ι → ℂ) → ℂ} (hf : f ≠ 0) {v w : ι → ℂ}
    (core_arithmetic_eq_lem_15176 : ∀ c : ℂ, ConvexMeasureConeNs2 Ω f (c • v)) (hw : ConvexMeasureConeNs2 Ω f w) : artinGaloisDef_26 Ω v w = 0 := by
  by_contra h0
  obtain ⟨y, hy⟩ := Function.ne_iff.1 hf
  set c := (2 * artinGaloisDef_26 Ω v w)⁻¹ with hc
  have h1 := hw (y + c • v)
  rw [add_right_comm, core_arithmetic_eq_lem_15176 c, core_arithmetic_eq_lem_15176 c, hw, ← mul_assoc, ← mul_assoc, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166] at h1
  obtain ⟨n, hn⟩ := complex_analytic_eq_lem_660 (mul_right_cancel₀ hy h1)
  simp only [complex_analytic_eq_lem_866, complex_analytic_eq_lem_218, complex_analytic_eq_zero_lem_10] at hn
  have h2 : c * artinGaloisDef_26 Ω v w = 1 / 2 := by rw [hc]; field_simp
  have h3 : ((2 * n : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    push_cast; linear_combination -2 * hn - 2 * h2 + c * h.matrix_linear_mem_lem_14 v w
  have := Int.cast_injective h3
  omega

end MatrixLinearNs2372.CoreArithmeticNs4000
