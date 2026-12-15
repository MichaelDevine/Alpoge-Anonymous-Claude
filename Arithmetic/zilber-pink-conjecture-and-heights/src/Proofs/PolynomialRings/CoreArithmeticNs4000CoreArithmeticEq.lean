import Proofs.MatrixLinear.CoreArithmeticNs4000MatrixLinearEq
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex
variable {ι : Type} [Fintype ι] [DecidableEq ι] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J J' : Matrix ι ι ℝ} {Θ witt_fld : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}

def core_arithmetic_eq_of_matrix_lem_476 (N : ℕ) (c : ι → Fin N) : ι → ℂ := (N : ℂ)⁻¹ • submoduleDef_248 fun i => (c i : ℕ)
def matrixMatrixDef_158 (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) (N : ℕ) (y : ι → ℂ) (c : ι → Fin N) : ℂ := L Ω (core_arithmetic_eq_of_matrix_lem_476 N c) Θ y
structure PolynomialRingsNs2170 (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) : Prop where
  nz : ∀ y, PolynomialRingsNs1248 y → matrixMatrixDef_158 Ω Θ 2 y ≠ 0
  inj : ∀ N, 0 < N → ∀ y y', PolynomialRingsNs1248 y → PolynomialRingsNs1248 y' → ConvexMeasureNs1122 (matrixMatrixDef_158 Ω Θ (2 * N) y) (matrixMatrixDef_158 Ω Θ (2 * N) y') →
    ∃ v ∈ complexAnalyticDef_22 ι, y' = y + (2 * N : ℂ) • v
  IsAbsExistsPred156 : ∀ N, 0 < N → ∀ x : (ι → Fin (2 * N)) → ℂ, x ≠ 0 → (∀ k (P : MvPolynomial (ι → Fin (2 * N)) ℂ), P.IsHomogeneous k →
    (∀ y, PolynomialRingsNs1248 y → MvPolynomial.eval (matrixMatrixDef_158 Ω Θ (2 * N) y) P = 0) → MvPolynomial.eval x P = 0) →
    ∃ y, PolynomialRingsNs1248 y ∧ ConvexMeasureNs1122 (matrixMatrixDef_158 Ω Θ (2 * N) y) x
omit [Fintype ι] [DecidableEq ι] in
theorem polynomial_rings_exists_lem_612 {N : ℕ} (hN : 0 < N) (c : ι → Fin N) : (N : ℂ) • core_arithmetic_eq_of_matrix_lem_476 N c ∈ complexAnalyticDef_22 ι := by
  rw [core_arithmetic_eq_of_matrix_lem_476, smul_inv_smul₀ (by exact_mod_cast hN.ne')]; exact matrix_mem_lem_242 _
omit [Fintype ι] [DecidableEq ι] in
theorem polynomial_rings_exists_lem_230 {N : ℕ} (hN : 0 < N) {x : ι → ℂ} (hx : (N : ℂ) • x ∈ complexAnalyticDef_22 ι) : ∃ c m, x = core_arithmetic_eq_of_matrix_lem_476 N c + submoduleDef_248 m := by
  obtain ⟨a, ha⟩ := hx
  have h0 : (0 : ℤ) < N := by exact_mod_cast hN
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  have : ∀ i, ∃ (b : Fin N) (k : ℤ), a i = (b : ℕ) + N * k := fun i => by
    have p := Int.emod_nonneg (a i) h0.ne'
    have q := Int.emod_lt_of_pos (a i) h0
    exact ⟨⟨(a i % N).toNat, by omega⟩, a i / N, by rw [Int.toNat_of_nonneg p, Int.emod_add_mul_ediv]⟩
  choose b k e using this
  refine ⟨b, k, smul_right_injective _ h1 ?_⟩
  change (N : ℂ) • x = _
  rw [← ha]; ext i; simp [core_arithmetic_eq_of_matrix_lem_476, complex_analytic_eq_lem_268, e i, h1, mul_add]
theorem PolynomialRingsNs2170.matrix_linear_ne_zero_of_matrix_lem_2 (F : PolynomialRingsNs2170 Ω Θ) (N : ℕ) {y : ι → ℂ} (hy : PolynomialRingsNs1248 y) : ∃ x, ((2 * N : ℕ) : ℂ) • x ∈ complexAnalyticDef_22 ι ∧ L Ω x Θ y ≠ 0 :=
  let ⟨c, hc⟩ := Function.ne_iff.1 (F.nz y hy)
  ⟨_, complex_analytic_mem_lem_70 (Dvd.intro _ rfl) (polynomial_rings_exists_lem_612 two_pos c), hc⟩
theorem mvpoly_poly_eq_lem_1714 {κ' : Type} {f : (ι → ℂ) → κ' → ℂ} (h : ∀ c, ComplexAnalyticNs196 fun y => f y c) (P : MvPolynomial κ' ℂ) :
    ComplexAnalyticNs196 fun y => MvPolynomial.eval (f y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using complex_analytic_eq_lem_110 a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa only [map_mul, MvPolynomial.eval_X] using hp.mul (h i)
theorem mvpoly_poly_eq_lem_1556 {κ' : Type} (σ : ℂ ≃+* ℂ) (x : κ' → ℂ) (P : MvPolynomial κ' ℂ) :
    σ (MvPolynomial.eval x (MvPolynomial.map (σ.symm : ℂ →+* ℂ) P)) = MvPolynomial.eval (fun c => σ (x c)) P := by
  induction P using MvPolynomial.induction_on <;> simp [*, -MvPolynomial.eval_map]
theorem mvpoly_poly_prod_eq_lem_28 {κ' : Type} {P : MvPolynomial κ' ℂ} {k : ℕ} (h : P.IsHomogeneous k) (s : ℂ) (x : κ' → ℂ) :
    MvPolynomial.eval (fun c => s * x c) P = s ^ k * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq, MvPolynomial.eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [← h.degree_eq_sum_deg_support hd]; ring
omit [Fintype ι] [DecidableEq ι] in
theorem PolynomialRingsNs1248.add {x y : ι → ℂ} (hx : PolynomialRingsNs1248 x) (hy : PolynomialRingsNs1248 y) : PolynomialRingsNs1248 (x + y) := fun i => by simp [hx i, hy i]
omit [Fintype ι] [DecidableEq ι] in
theorem PolynomialRingsNs1248.core_arithmetic_prop_lem_12 {x y : ι → ℂ} (hx : PolynomialRingsNs1248 x) (hy : PolynomialRingsNs1248 y) : PolynomialRingsNs1248 (x - y) := fun i => by simp [hx i, hy i]
omit [Fintype ι] [DecidableEq ι] in
theorem PolynomialRingsNs1248.core_arithmetic_eq_lem_300 {x : ι → ℂ} (hx : PolynomialRingsNs1248 x) (n : ℕ) : PolynomialRingsNs1248 ((n : ℂ)⁻¹ • x) := fun i => by simp [hx i]

def matrix_det_le_of_cont_lem (ι : Type) [DecidableEq ι] : Matrix ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ((ι ⊕ ι) ⊕ (ι ⊕ ι)) ℤ :=
  fromBlocks (fromBlocks 1 1 1 (-1)) (fromBlocks 1 1 1 (-1)) (fromBlocks 1 1 1 (-1)) (fromBlocks (-1) (-1) (-1) 1)
theorem polynomial_rings_eq_of_matrix_lem_138 (Ω : Matrix ι ι ℤ) : (matrix_det_le_of_cont_lem ι)ᵀ * fromBlocks (fromBlocks Ω 0 0 Ω) 0 0 (fromBlocks Ω 0 0 Ω) * matrix_det_le_of_cont_lem ι =
    (((2 : ℕ) : ℤ) ^ 2) • fromBlocks (fromBlocks Ω 0 0 Ω) 0 0 (fromBlocks Ω 0 0 Ω) := by
  have : (((2 : ℕ) : ℤ) ^ 2) • Ω = Ω + Ω + (Ω + Ω) := by module
  simp only [fromBlocks_smul, this, smul_zero]
  simp [matrix_det_le_of_cont_lem, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_add]
theorem matrix_abs_lt_lem_28 (a b c d : Matrix ι ι ℤ) : artin_galois_iff_lem_86 (fromBlocks a b c d) = fromBlocks (artin_galois_iff_lem_86 a) (artin_galois_iff_lem_86 b) (artin_galois_iff_lem_86 c) (artin_galois_iff_lem_86 d) := by
  ext (i | i) (j | j) <;> rfl
theorem polynomial_rings_eq_of_matrix_lem_152 (J : Matrix ι ι ℝ) : artin_galois_iff_lem_86 (matrix_det_le_of_cont_lem ι) * fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) =
    fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) * artin_galois_iff_lem_86 (matrix_det_le_of_cont_lem ι) := by
  simp [matrix_det_le_of_cont_lem, matrix_abs_lt_lem_28, fromBlocks_multiply]
theorem polynomial_rings_eq_of_matrix_lem_196 (J : Matrix ι ι ℤ) : fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) * matrix_det_le_of_cont_lem ι =
    matrix_det_le_of_cont_lem ι * fromBlocks (fromBlocks J 0 0 J) 0 0 (fromBlocks J 0 0 J) := by
  simp [matrix_det_le_of_cont_lem, fromBlocks_multiply]
theorem polynomial_rings_eq_lem_3868 (p q : ι → ℂ) : ((2 : ℕ) : ℂ)⁻¹ • polynomial_rings_eq_of_matrix_lem_166 (matrix_det_le_of_cont_lem ι) *ᵥ Sum.elim (Sum.elim p q) (Sum.elim p q) =
    Sum.elim (Sum.elim (p + q) (p - q)) (Sum.elim 0 0) := by
  simp only [matrix_det_le_of_cont_lem, abs_iff_of_matrix_lem, map_neg, map_one, fromBlocks_mulVec, neg_mulVec, one_mulVec, Sum.elim_comp_inl,
    Sum.elim_comp_inr]
  ext ((i | i) | (i | i)) <;> simp <;> ring
def norm_sum_le_lem_24 {ι : Type} (Θ : (ι → ℂ) → ℂ) (y : ι ⊕ ι → ℂ) : ℂ := Θ (y ∘ .inl) * Θ (y ∘ .inr)
def polynomial_rings_exists_lem_14 {ι : Type} (u : ℕ → Matrix ι ι ℤ) (N : ℕ) := fromBlocks (u N) 0 0 (u N)
theorem polynomial_rings_prop_lem_1972 {N : ℕ} {y y' q q' : ι → ℂ} {c d : ℂ} (h : PolynomialRingsRingNs Ω σ Θ witt_fld u N y y' c) (h' : PolynomialRingsRingNs Ω σ Θ witt_fld u N q q' d) :
    PolynomialRingsRingNs (fromBlocks Ω 0 0 Ω) σ (norm_sum_le_lem_24 Θ) (norm_sum_le_lem_24 witt_fld) (polynomial_rings_exists_lem_14 u) N (Sum.elim y q) (Sum.elim y' q') (c * d) := h.sum_prod_mem_of_mvpoly_poly_lem h'
theorem polynomial_rings_exists_lem_358 {N : ℕ} {p p' q q' : ι → ℂ} {c : ℂ}
    (h : PolynomialRingsRingNs (fromBlocks Ω 0 0 Ω) σ (norm_sum_le_lem_24 Θ) (norm_sum_le_lem_24 witt_fld) (polynomial_rings_exists_lem_14 u) N (Sum.elim p q) (Sum.elim p' q') c)
    (h1 : ∃ x, (N : ℂ) • x ∈ complexAnalyticDef_22 ι ∧ L Ω x Θ p ≠ 0) (h2 : ∃ x, (N : ℂ) • x ∈ complexAnalyticDef_22 ι ∧ L Ω x Θ q ≠ 0) :
    ∃ a b, PolynomialRingsRingNs Ω σ Θ witt_fld u N p p' a ∧ PolynomialRingsRingNs Ω σ Θ witt_fld u N q q' b ∧ a * b = c := matrix_linear_exists_lem_864 h h1 h2
theorem PolynomialRingsNs2170.matrix_linear_ne_zero_lem_722 (F : PolynomialRingsNs2170 Ω Θ) (N : ℕ) {p q : ι → ℂ} (hp : PolynomialRingsNs1248 p) (hq : PolynomialRingsNs1248 q) : ∃ x, ((2 * N : ℕ) : ℂ) • x ∈ complexAnalyticDef_22 (ι ⊕ ι) ∧
    L (fromBlocks Ω 0 0 Ω) x (norm_sum_le_lem_24 Θ) (Sum.elim p q) ≠ 0 := by
  obtain ⟨x, ⟨m, hm⟩, a⟩ := F.matrix_linear_ne_zero_of_matrix_lem_2 N hp
  obtain ⟨z, ⟨n, hn⟩, b⟩ := F.matrix_linear_ne_zero_of_matrix_lem_2 N hq
  refine ⟨Sum.elim x z, ⟨Sum.elim m n, ?_⟩, (matrix_linear_eq_lem_9006 Θ Θ _ _).trans_ne (mul_ne_zero a b)⟩
  ext (i | i)
  exacts [congrFun hm i, congrFun hn i]
structure CoreArithmeticNs1928 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ witt_fld : (ι → ℂ) → ℂ) (u : ℕ → Matrix ι ι ℤ) (κ : ℂ) : Prop where
  D : ∃ χ J, SchemesCurvesNs262 Ω χ J Θ
  D' : ∃ χ J, SchemesCurvesNs262 Ω χ J witt_fld
  h : MatrixLinearNs1674 Ω σ Θ witt_fld u
  v : Val σ Θ witt_fld u κ
  F : PolynomialRingsNs2170 Ω Θ
  F' : PolynomialRingsNs2170 Ω witt_fld
namespace CoreArithmeticNs1928
variable (S : CoreArithmeticNs1928 Ω σ Θ witt_fld u κ) {N : ℕ} (hN : 0 < N)
include S hN
theorem polynomial_rings_exists_lem_618 {y : ι → ℂ} (hy : PolynomialRingsNs1248 y) : ∃ y' c, PolynomialRingsNs1248 y' ∧ PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) y y' c := by
  obtain ⟨⟨χ, J, D⟩, ⟨χ', J', D'⟩, h, v, F, F'⟩ := S
  obtain ⟨w, -, hw⟩ := h.core_arithmetic_eq_lem_90 D'
  have hM : 0 < 2 * N := by omega
  have hK : 0 < 2 * (2 * N) ^ 2 := by positivity
  set W := w (2 * (2 * N) ^ 2)
  have zmodZmodDef_172 : MatrixLinearNs774 (2 * (2 * N) ^ 2) (u (2 * (2 * N) ^ 2) * W) 1 := matrix_zmod_iff_lem_18.2 (by simpa using (hw _ hK).2)
  have abs_lt_lem_228 : MatrixLinearNs774 (2 * (2 * N) ^ 2) (W * u (2 * (2 * N) ^ 2)) 1 := matrix_zmod_iff_lem_18.2 (by simpa using (hw _ hK).1)
  have rat : ∀ t, ComplexAnalyticNs62 t → ∃ t' a, PolynomialRingsNs1248 t' ∧ ∀ z, ((2 * N : ℕ) : ℂ) • z ∈ complexAnalyticDef_22 ι →
      σ (L Ω (polynomial_rings_eq_of_matrix_lem_166 W *ᵥ z) Θ t) = a * L Ω z witt_fld t' := by
    rintro t ⟨n, hn, ht⟩
    have h1 : 0 < n * (2 * N) := by positivity
    have p := ((v.pm h1).mvpoly_poly_eq_lem_4 h D.form h1 (complex_analytic_mem_lem_70 (Dvd.intro _ rfl) ht)).discr_finrank_dvd_lem h D' h1 (Dvd.intro_left _ rfl)
    rw [zero_add, zero_add] at p
    generalize κ * _ / _ = a at p
    refine ⟨_, a, (ComplexAnalyticNs62.mul ⟨n, hn, ht⟩ (u (2 * (n * (2 * N)) ^ 2))).core_arithmetic_le_lem_14, fun z hz => (p _ (complex_analytic_mem_of_matrix_lem_2 W hz)).trans ?_⟩
    rw [mulVec_mulVec, ← map_mul, D'.matrix_linear_eq_of_matrix_lem_408 zmodZmodDef_172 dvd_rfl hz, map_one, one_mulVec]
  have ext : ∀ x, ((2 * N : ℕ) : ℂ) • x ∈ complexAnalyticDef_22 ι → ∃ (c : _) (ρ : ℂ), L Ω x Θ = ρ • L Ω (polynomial_rings_eq_of_matrix_lem_166 W *ᵥ core_arithmetic_eq_of_matrix_lem_476 (2 * N) c) Θ ∧
      L Ω (polynomial_rings_eq_of_matrix_lem_166 (u (2 * (2 * N) ^ 2)) *ᵥ x) witt_fld = σ ρ • L Ω (core_arithmetic_eq_of_matrix_lem_476 (2 * N) c) witt_fld := fun x hx => by
    have hz := complex_analytic_mem_of_matrix_lem_2 (u (2 * (2 * N) ^ 2)) hx
    obtain ⟨c, m, e⟩ := polynomial_rings_exists_lem_230 hM hz
    have e1 := D.matrix_linear_eq_of_matrix_lem_408 abs_lt_lem_228 dvd_rfl hx
    rw [map_one, one_mulVec, map_mul, ← mulVec_mulVec] at e1
    rw [← e1]
    have e2 := D.matrix_linear_eq_lem_11070 (polynomial_rings_eq_of_matrix_lem_166 W *ᵥ core_arithmetic_eq_of_matrix_lem_476 (2 * N) c) (W *ᵥ m)
    have matrix_linear_eq_lem_9940 := D'.matrix_linear_eq_lem_11070 (core_arithmetic_eq_of_matrix_lem_476 (2 * N) c) m
    rw [← matrix_eq_lem_1022, ← mulVec_add] at e2
    rw [← e] at e2 matrix_linear_eq_lem_9940
    refine ⟨c, _, e2, matrix_linear_eq_lem_9940.trans (congrArg (· • _) ?_)⟩
    obtain ⟨t, ht, h0⟩ : ∃ t, ComplexAnalyticNs62 t ∧ L Ω (polynomial_rings_eq_of_matrix_lem_166 W *ᵥ core_arithmetic_eq_of_matrix_lem_476 (2 * N) c) Θ t ≠ 0 := by
      by_contra! hn
      exact complex_analytic_ne_zero_of_matrix_lem_2 _ D.ne (funext ((complex_analytic_mem_of_matrix_lem_6 D.form D.artin_galois_prop_lem_1672 _).1.sum_eq_of_matrix_lem_2 (complex_analytic_eq_lem_110 0) hn))
    obtain ⟨t', a, -, r⟩ := rat t ht
    have r1 := r _ hz
    rw [← map_ne_zero σ] at h0
    rw [e2, matrix_linear_eq_lem_9940, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul σ, mul_left_comm,
      ← r _ (polynomial_rings_exists_lem_612 hM c)] at r1
    exact (mul_right_cancel₀ h0 r1).symm
  obtain ⟨y', hy', s, -, e⟩ := F'.IsAbsExistsPred156 N hN (fun c => σ (L Ω (polynomial_rings_eq_of_matrix_lem_166 W *ᵥ core_arithmetic_eq_of_matrix_lem_476 (2 * N) c) Θ y)) (fun h0 => by
      obtain ⟨x, hx, h1⟩ := F.matrix_linear_ne_zero_of_matrix_lem_2 N hy
      obtain ⟨c, ρ, e1, -⟩ := ext x hx
      exact h1 (by rw [e1, Pi.smul_apply, (map_eq_zero σ).1 (congrFun h0 c), smul_zero])) fun k P hP h0 => by
    rw [← mvpoly_poly_eq_lem_1556, map_eq_zero]
    refine (mvpoly_poly_eq_lem_1714 (fun c => (complex_analytic_mem_of_matrix_lem_6 D.form D.artin_galois_prop_lem_1672 _).1) _).sum_eq_of_matrix_lem_2 (complex_analytic_eq_lem_110 0) (fun t ht => ?_) y
    obtain ⟨t', a, ht', r⟩ := rat t ht
    rw [← map_eq_zero σ, mvpoly_poly_eq_lem_1556]
    simp only [r _ (polynomial_rings_exists_lem_612 hM _)]
    exact (mvpoly_poly_prod_eq_lem_28 hP a _).trans (mul_eq_zero_of_right _ (h0 t' ht'))
  refine ⟨y', s, hy', fun x hx => ?_⟩
  obtain ⟨c, ρ, e1, e2⟩ := ext x hx
  rw [e2, e1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, map_mul, congrFun e c, mul_left_comm]; rfl
theorem matrix_linear_eq_of_mvpoly_poly_lem_8 {y p q : ι → ℂ} {a b : ℂ} (hy : PolynomialRingsNs1248 y) (hp : PolynomialRingsNs1248 p) (hq : PolynomialRingsNs1248 q) (h1 : PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) y p a)
    (h2 : PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) y q b) : ∃ v ∈ complexAnalyticDef_22 ι, q = p + (2 * N : ℂ) • v ∧ b = a * ex (-(N * artinGaloisDef_26 Ω v p)) := by
  obtain ⟨-, ⟨χ', J', D'⟩, h, -, F, F'⟩ := S
  obtain ⟨w, -, hw⟩ := h.core_arithmetic_eq_lem_90 D'
  have hK : 0 < 2 * (2 * N) ^ 2 := by positivity
  have zmodZmodDef_172 : MatrixLinearNs774 (2 * (2 * N) ^ 2) (u (2 * (2 * N) ^ 2) * w (2 * (2 * N) ^ 2)) 1 :=
    matrix_zmod_iff_lem_18.2 (by simpa using (hw _ hK).2)
  have matrix_linear_eq_lem_4104 := (h2.const h2 (F.matrix_linear_ne_zero_of_matrix_lem_2 N hy)).1
  obtain ⟨v, core_arithmetic_eq_lem_15176, rfl⟩ := F'.inj N hN p q hp hq ⟨a / b, div_ne_zero (h1.const h1 (F.matrix_linear_ne_zero_of_matrix_lem_2 N hy)).1 matrix_linear_eq_lem_4104, funext fun c => by
    have hz := polynomial_rings_exists_lem_612 (by omega) c
    have := (h1 _ (complex_analytic_mem_of_matrix_lem_2 (w (2 * (2 * N) ^ 2)) hz)).symm.trans (h2 _ (complex_analytic_mem_of_matrix_lem_2 _ hz))
    rw [mulVec_mulVec, ← map_mul, D'.matrix_linear_eq_of_matrix_lem_408 zmodZmodDef_172 dvd_rfl hz, map_one, one_mulVec] at this
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff matrix_linear_eq_lem_4104, mul_comm]; exact this.symm⟩
  exact ⟨v, core_arithmetic_eq_lem_15176, rfl, (h2.const (h1.shift D' core_arithmetic_eq_lem_15176) (F.matrix_linear_ne_zero_of_matrix_lem_2 N hy)).2⟩
omit hN in
theorem polynomial_rings_prop_of_diff_lem : ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ (N : ℕ) (p q p' q' : ι → ℂ) (a b : ℂ), 0 < N → PolynomialRingsNs1248 p → PolynomialRingsNs1248 q →
    PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N * N₀) p p' a → PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N * N₀) q q' b → ∃ c d,
      PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) (p + q) (p' + q') c ∧ PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) (p - q) (p' - q') d ∧
        c * d * (κ * κ) = a * b * (a * b) := by
  obtain ⟨⟨χ, J, D⟩, ⟨χ', J', D'⟩, h, v, F, -⟩ := S
  have h2 : MatrixLinearNs1674 _ σ (norm_sum_le_lem_24 Θ) (norm_sum_le_lem_24 witt_fld) (polynomial_rings_exists_lem_14 u) := h.sum_prod_mem_of_mvpoly_poly_lem
  have h4 : MatrixLinearNs1674 _ σ (norm_sum_le_lem_24 (norm_sum_le_lem_24 Θ)) (norm_sum_le_lem_24 (norm_sum_le_lem_24 witt_fld)) (polynomial_rings_exists_lem_14 (polynomial_rings_exists_lem_14 u)) := h2.sum_prod_mem_of_mvpoly_poly_lem
  have D2 : SchemesCurvesNs262 _ _ _ (norm_sum_le_lem_24 Θ) := D.sum_prod_mem_of_mvpoly_poly_lem
  have PolynomialRingsNs1000 : SchemesCurvesNs262 _ _ _ (norm_sum_le_lem_24 (norm_sum_le_lem_24 Θ)) := D2.sum_prod_mem_of_mvpoly_poly_lem
  have E2 : SchemesCurvesNs262 _ _ _ (norm_sum_le_lem_24 witt_fld) := D'.sum_prod_mem_of_mvpoly_poly_lem
  have CoreArithmeticNs2568 : SchemesCurvesNs262 _ _ _ (norm_sum_le_lem_24 (norm_sum_le_lem_24 witt_fld)) := E2.sum_prod_mem_of_mvpoly_poly_lem
  obtain ⟨k, hk⟩ := h4.val
  obtain ⟨N₀, h0, H⟩ := matrix_linear_prop_of_prime_lem_12 PolynomialRingsNs1000 PolynomialRingsNs1000 CoreArithmeticNs2568 CoreArithmeticNs2568 h4 h4 hk hk two_pos
    (polynomial_rings_eq_of_matrix_lem_138 Ω) (polynomial_rings_eq_of_matrix_lem_152 J) (polynomial_rings_eq_of_matrix_lem_138 Ω) fun N _ => matrix_zmod_iff_lem_18.2 (congrArg _ (polynomial_rings_eq_of_matrix_lem_196 (u N)))
  refine ⟨N₀, h0, fun N p q p₁ q₁ a b hN hp hq s1 s2 => ?_⟩
  have hM : 0 < 2 * N := by omega
  have H1 := H _ _ _ _ hM (polynomial_rings_prop_lem_1972 (polynomial_rings_prop_lem_1972 s1 s2) (polynomial_rings_prop_lem_1972 s1 s2))
  have abelianHeightsDef_526 : PolynomialRingsNs1248 (0 : ι → ℂ) := fun _ => rfl
  rw [polynomial_rings_eq_lem_3868, polynomial_rings_eq_lem_3868, mul_div_cancel_right₀ _ hk.1] at H1
  obtain ⟨c₁, c₂, t1, t2, matrix_linear_le_lem_2088⟩ := polynomial_rings_exists_lem_358 H1 (F.matrix_linear_ne_zero_lem_722 N (hp.add hq) (hp.core_arithmetic_prop_lem_12 hq)) (F.matrix_linear_ne_zero_lem_722 N abelianHeightsDef_526 abelianHeightsDef_526)
  have matrix_linear_prop_lem_1706 := (t2.const (polynomial_rings_prop_lem_1972 (v.pm hM) (v.pm hM)) (F.matrix_linear_ne_zero_lem_722 N abelianHeightsDef_526 abelianHeightsDef_526)).2
  obtain ⟨c, d, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_eq_lem_1684⟩ := polynomial_rings_exists_lem_358 t1 (F.matrix_linear_ne_zero_of_matrix_lem_2 N (hp.add hq)) (F.matrix_linear_ne_zero_of_matrix_lem_2 N (hp.core_arithmetic_prop_lem_12 hq))
  exact ⟨c, d, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, by rw [matrix_linear_eq_lem_1684, ← matrix_linear_prop_lem_1706, matrix_linear_le_lem_2088]⟩
theorem matrix_linear_eq_of_matrix_lem_4 {p q p' q' : ι → ℂ} {a b : ℂ} (hp : PolynomialRingsNs1248 p) (hq : PolynomialRingsNs1248 q) (hp' : PolynomialRingsNs1248 p') (hq' : PolynomialRingsNs1248 q')
    (h1 : PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) p p' a) (h2 : PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) q q' b) : ∃ c d,
      PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) (p + q) (p' + q') c ∧ PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) (p - q) (p' - q') d ∧
        c * d * κ ^ 2 = a ^ 2 * b ^ 2 := by
  obtain ⟨χ', J', D'⟩ := S.D'
  obtain ⟨N₀, h0, H⟩ := S.polynomial_rings_prop_of_diff_lem
  have h_eq_hyp_8490 : 0 < N * N₀ := by positivity
  obtain ⟨p₁, a₁, r1, s1⟩ := S.polynomial_rings_exists_lem_618 h_eq_hyp_8490 hp
  obtain ⟨q₁, b₁, r2, s2⟩ := S.polynomial_rings_exists_lem_618 h_eq_hyp_8490 hq
  obtain ⟨l, hl, rfl, rfl⟩ := S.matrix_linear_eq_of_mvpoly_poly_lem_8 hN hp r1 hp' (s1.discr_finrank_dvd_lem S.h D' (by omega) ⟨N₀, by ring⟩) h1
  obtain ⟨m, hm, rfl, rfl⟩ := S.matrix_linear_eq_of_mvpoly_poly_lem_8 hN hq r2 hq' (s2.discr_finrank_dvd_lem S.h D' (by omega) ⟨N₀, by ring⟩) h2
  rw [← mul_assoc] at s1 s2
  obtain ⟨c, d, matrix_linear_lt_lem_352, matrix_linear_eq_lem_12402, matrix_linear_le_lem_2088⟩ := H N _ _ _ _ _ _ hN hp hq s1 s2
  have matrix_linear_prop_lem_1706 := matrix_linear_lt_lem_352.shift D' (add_mem hl hm)
  have matrix_linear_eq_lem_1684 := matrix_linear_eq_lem_12402.shift D' (sub_mem hl hm)
  rw [smul_add, add_add_add_comm] at matrix_linear_prop_lem_1706
  rw [smul_sub, ← add_sub_add_comm] at matrix_linear_eq_lem_1684
  refine ⟨_, _, matrix_linear_prop_lem_1706, matrix_linear_eq_lem_1684, ?_⟩
  have : ex (-(N * artinGaloisDef_26 Ω (l + m) (p₁ + q₁))) * ex (-(N * artinGaloisDef_26 Ω (l - m) (p₁ - q₁))) =
      ex (-(N * artinGaloisDef_26 Ω l p₁)) ^ 2 * ex (-(N * artinGaloisDef_26 Ω m q₁)) ^ 2 := by
    simp only [pow_two, ← artin_galois_eq_lem_10166, artinGaloisDef_26, mulVec_add, mulVec_sub, add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub]
    congr 1; ring
  linear_combination c * d * κ ^ 2 * this + ex (-(N * artinGaloisDef_26 Ω l p₁)) ^ 2 * ex (-(N * artinGaloisDef_26 Ω m q₁)) ^ 2 * matrix_linear_le_lem_2088
def combinatorics_graph_eq_lem_20 : AddSubgroup ((ι → ℂ) × (ι → ℂ)) where
  carrier := {p | PolynomialRingsNs1248 p.1 ∧ PolynomialRingsNs1248 p.2 ∧ ∃ c, PolynomialRingsRingNs Ω σ Θ witt_fld u (2 * N) p.1 p.2 c}
  zero_mem' := ⟨fun _ => rfl, fun _ => rfl, κ, S.v.pm (by omega)⟩
  add_mem' := fun ⟨a, b, _, h⟩ ⟨a', b', _, h'⟩ =>
    let ⟨c, _, h, _⟩ := S.matrix_linear_eq_of_matrix_lem_4 hN a a' b b' h h'; ⟨a.add a', b.add b', c, h⟩
  neg_mem' := fun ⟨a, b, _, h⟩ => by
    obtain ⟨_, c, -, h, -⟩ := S.matrix_linear_eq_of_matrix_lem_4 hN (fun _ => rfl) a (fun _ => rfl) b (S.v.pm (by omega)) h
    exact ⟨fun i => by simpa using a i, fun i => by simpa using b i, c, by simpa using h⟩
theorem core_arithmetic_mem_lem_34 {n K : ℕ} (hK : 0 < K) (hd : N * n ∣ K) {y y' : ι → ℂ} (h : (y, y') ∈ S.combinatorics_graph_eq_lem_20 hK) :
    ((n : ℂ)⁻¹ • y, (n : ℂ)⁻¹ • y') ∈ S.combinatorics_graph_eq_lem_20 hN := by
  obtain ⟨a, b, c, h⟩ := h
  obtain ⟨χ', J', D'⟩ := S.D'
  obtain ⟨e, rfl⟩ := hd
  have h0 : (n : ℂ) ≠ 0 := by rw [Nat.cast_ne_zero]; rintro rfl; simp at hK
  obtain ⟨w, d, r, s⟩ := S.polynomial_rings_exists_lem_618 hK (a.core_arithmetic_eq_lem_300 n)
  obtain ⟨-, r', d', s'⟩ := (S.combinatorics_graph_eq_lem_20 hK).nsmul_mem (x := (_, w)) ⟨a.core_arithmetic_eq_lem_300 n, r, d, s⟩ n
  simp only [Prod.smul_mk, ← Nat.cast_smul_eq_nsmul ℂ, smul_inv_smul₀ h0] at r' s'
  obtain ⟨v, core_arithmetic_eq_lem_15176, e1, -⟩ := S.matrix_linear_eq_of_mvpoly_poly_lem_8 hK a r' b s' h
  refine ⟨a.core_arithmetic_eq_lem_300 n, b.core_arithmetic_eq_lem_300 n, d * ex (-(N * artinGaloisDef_26 Ω ((e : ℂ) • v) w)), ?_⟩
  convert (s.discr_finrank_dvd_lem S.h D' (by omega) (M := 2 * N) ⟨n * e, by ring⟩).shift D' (complex_analytic_mem_lem_140 e core_arithmetic_eq_lem_15176) using 1
  change _ • y' = _
  rw [show y' = _ from e1, smul_add, inv_smul_smul₀ h0, smul_smul, smul_smul]
  congr 2; push_cast; field_simp
end CoreArithmeticNs1928

theorem polynomial_rings_eq_lem_2414 {κ' : Type} [Fintype κ'] [DecidableEq κ'] {φ : (κ' → ℤ) → ℂ} (h0 : ∀ x, φ x ≠ 0)
    (h : ∀ x z, φ (x + z) = φ x * φ z) {a : κ' → ℂ} (ha : ∀ i, φ (Pi.single i 1) = ex (a i)) (x : κ' → ℤ) :
    φ x = ex (submoduleDef_248 x ⬝ᵥ a) := by
  have z : φ 0 = 1 := mul_left_cancel₀ (h0 0) (by rw [← h, add_zero, mul_one])
  induction x using Pi.single_induction with
  | zero => simp [z, torus_fourier_ne_zero_lem]
  | add x y p q => rw [h, p, q, map_add, add_dotProduct, artin_galois_eq_lem_10166]
  | single i n =>
    have : submoduleDef_248 (Pi.single i n) ⬝ᵥ a = n * a i := by simp [dotProduct, complex_analytic_eq_lem_268, Pi.single_apply]
    rw [this]; clear this
    induction n using Int.induction_on with
    | zero => simp [z, torus_fourier_ne_zero_lem]
    | succ n ih => rw [Pi.single_add, h, ih, ha, ← artin_galois_eq_lem_10166]; congr 1; push_cast; ring
    | pred n ih =>
      refine mul_right_cancel₀ (torus_fourier_ne_zero_lem_4 (a i)) ?_
      rw [← artin_galois_eq_lem_10166, ← ha, ← h, ← Pi.single_add, sub_add_cancel, ih]; congr 1; push_cast; ring
theorem convexMeasureDef_116 {κ' : Type} [Fintype κ'] [DecidableEq κ'] {f : (κ' → ℤ) → ℂ} (h0 : ∀ x, f x ≠ 0) (h1 : f 0 = 1)
    (h : ∀ x y, f (x + y) * f (x - y) = f x ^ 2 * f y ^ 2) :
    ∃ a : Matrix κ' κ' ℂ, a.IsSymm ∧ ∀ x, f ((4 : ℤ) • x) = ex (submoduleDef_248 x ⬝ᵥ a *ᵥ submoduleDef_248 x) := by
  have ev : ∀ y, f (-y) = f y := fun y => mul_left_cancel₀ (h0 y) (by simpa [h1, pow_two] using h 0 y)
  have two : ∀ x, f (x + x) = f x ^ 4 := fun x => by have := h x x; rw [sub_self, h1] at this; linear_combination this
  let p : (κ' → ℤ) → (κ' → ℤ) → ℂ := fun x y => f (x + y) / f (x - y)
  have p0 : ∀ x y, p x y ≠ 0 := fun x y => div_ne_zero (h0 _) (h0 _)
  have mvpolyPolyIdealDef_138 : ∀ x y, p x y = p y x := fun x y => by simp only [p]; rw [add_comm, ← ev (x - y), neg_sub]
  have pa : ∀ x z y, p (x + z) y * p (x - z) y = p x y ^ 2 := fun x z y => by
    simp only [p]
    rw [div_mul_div_comm, add_right_comm, sub_add_eq_add_sub, h, add_sub_right_comm, sub_right_comm, h, div_pow,
      mul_div_mul_right _ _ (pow_ne_zero 2 (h0 z))]
  have pd : ∀ x y, p (x + x) y = p x y ^ 2 := fun x y => by
    have := pa x x y
    rwa [sub_self, mvpolyPolyIdealDef_138 0, show p y 0 = 1 by simp [p, h0], mul_one] at this
  have pb : ∀ x z y, p (x + z) y ^ 4 = p x y ^ 4 * p z y ^ 4 := fun x z y => by
    have := pa (x + z) (x - z) y
    rw [add_add_sub_cancel, add_sub_sub_cancel, pd, pd] at this
    linear_combination -(p (x + z) y ^ 2 + p x y ^ 2 * p z y ^ 2) * this
  have matrixLinearDef_900 : ∀ z : ℂ, z ≠ 0 → z = ex (log z / (2 * Real.pi * I)) := fun z hz => by
    rw [ex, mul_div_cancel₀ _ two_pi_I_ne_zero, exp_log hz]
  refine ⟨Matrix.of fun i j => log (p (Pi.single i 1) (Pi.single j 1) ^ 4) / (2 * Real.pi * I),
    by ext i j; simp only [transpose_apply, of_apply, mvpolyPolyIdealDef_138 (Pi.single j 1)], fun x => ?_⟩
  rw [show (4 : ℤ) • x = x + x + (x + x) by module, two, show f (x + x) = p x x by simp [p, h1]]
  refine polynomial_rings_eq_lem_2414 (φ := fun z => p z x ^ 4) (fun z => pow_ne_zero 4 (p0 _ _)) (fun a b => pb a b x) (fun i => ?_) x
  refine (polynomial_rings_eq_lem_2414 (φ := fun z => p (Pi.single i 1) z ^ 4) (fun z => pow_ne_zero 4 (p0 _ _))
    (fun a b => by simp only [mvpolyPolyIdealDef_138 (Pi.single i 1), pb]) (fun j => matrixLinearDef_900 _ (pow_ne_zero 4 (p0 _ _))) x).trans ?_
  rw [dotProduct_comm]; rfl

end MatrixLinearNs2372.CoreArithmeticNs4000
