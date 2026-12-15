import Proofs.CoreArithmetic.CoreArithmeticNs4000WittSubspaceEq
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372.CoreArithmeticNs4000
open Matrix Complex
variable {ι ρ : Type} [Fintype ι] [DecidableEq ι] [Fintype ρ] [DecidableEq ρ] {Ω : Matrix ι ι ℤ} {σ : ℂ ≃+* ℂ}
  {χ χ' : (ι → ℤ) → ℂ} {J₀ J' : Matrix ι ι ℝ} {Θ witt_fld : (ι → ℂ) → ℂ} {u : ℕ → Matrix ι ι ℤ} {κ : ℂ}
  {v v' : Matrix ι ρ ℂ} {s s' : Matrix ρ ρ ℂ}

abbrev coreArithmeticDef_2008 (ι ρ : Type) := ι ⊕ (ρ ⊕ ρ)
abbrev LinearRecurrenceNs110 (ι ρ R : Type) := Matrix (coreArithmeticDef_2008 ι ρ) (coreArithmeticDef_2008 ι ρ) R
def CoreArithmeticNs1448 {R : Type} [CommRing R] (ρ : Type) [DecidableEq ρ] (Ω : Matrix ι ι R) : LinearRecurrenceNs110 ι ρ R :=
  fromBlocks Ω 0 0 (fromBlocks 0 (-1) 1 0)
def CoreArithmeticNs626 {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R) (c : Matrix ρ ρ R) :
    LinearRecurrenceNs110 ι ρ R := fromBlocks a (fromCols 0 b) (fromRows q 0) (fromBlocks (k • 1) c 0 1)
abbrev matrix_linear_ne_zero_lem_4 {ι ρ R : Type} (x : ι → R) (t n : ρ → R) : coreArithmeticDef_2008 ι ρ → R := Sum.elim x (Sum.elim t n)
def CoreArithmeticNs3092 (Ω : Matrix ι ι ℤ) (Θ : (ι → ℂ) → ℂ) (v : Matrix ι ρ ℂ) (s : Matrix ρ ρ ℂ) (y : coreArithmeticDef_2008 ι ρ → ℂ) : ℂ :=
  L Ω (y ∘ .inl) Θ (v *ᵥ (-(y ∘ .inr ∘ .inr))) *
    ex ((-(y ∘ .inr ∘ .inr)) ⬝ᵥ (s *ᵥ (-(y ∘ .inr ∘ .inr)) + y ∘ .inr ∘ .inl) / 2)
omit [DecidableEq ρ] in
theorem core_arithmetic_eq_lem_4534 (x : ι → ℂ) (t m : ρ → ℂ) :
    CoreArithmeticNs3092 Ω Θ v s (matrix_linear_ne_zero_lem_4 x t (-m)) = L Ω x Θ (v *ᵥ m) * ex (m ⬝ᵥ (s *ᵥ m + t) / 2) := by
  have : -((matrix_linear_ne_zero_lem_4 x t (-m)) ∘ Sum.inr ∘ Sum.inr) = m := neg_neg m
  rw [CoreArithmeticNs3092, this]; rfl
theorem abs_iff_lem_168 {ι ρ : Type} (y : coreArithmeticDef_2008 ι ρ → ℂ) : ∃ x t m, y = matrix_linear_ne_zero_lem_4 x t (-m) :=
  ⟨y ∘ .inl, y ∘ .inr ∘ .inl, -(y ∘ .inr ∘ .inr), by ext (i | i | i) <;> simp⟩
theorem core_arithmetic_iff_lem_144 {ι ρ : Type} {c : ℂ} {x : ι → ℂ} {t m : ρ → ℂ} :
    c • matrix_linear_ne_zero_lem_4 x t (-m) ∈ complexAnalyticDef_22 (coreArithmeticDef_2008 ι ρ) ↔ c • x ∈ complexAnalyticDef_22 ι ∧ c • t ∈ complexAnalyticDef_22 ρ ∧ c • m ∈ complexAnalyticDef_22 ρ := by
  refine ⟨fun ⟨a, h⟩ => ⟨⟨a ∘ .inl, funext fun i => congrFun h (.inl i)⟩, ⟨a ∘ .inr ∘ .inl,
    funext fun i => congrFun h (.inr (.inl i))⟩, neg_mem_iff.1 ⟨a ∘ .inr ∘ .inr, funext fun i =>
      (congrFun h (.inr (.inr i))).trans (by simp)⟩⟩, fun ⟨⟨a, h⟩, ⟨b, h'⟩, h''⟩ => ?_⟩
  obtain ⟨d, h''⟩ := neg_mem h''
  refine ⟨matrix_linear_ne_zero_lem_4 a b d, ?_⟩
  ext (i | i | i)
  exacts [congrFun h i, congrFun h' i, (congrFun h'' i).trans (by simp)]
omit [DecidableEq ι] in
theorem core_arithmetic_eq_of_matrix_lem_638 {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R)
    (c : Matrix ρ ρ R) (x : ι → R) (t m : ρ → R) :
    CoreArithmeticNs626 a b q k c *ᵥ matrix_linear_ne_zero_lem_4 x t (-m) = matrix_linear_ne_zero_lem_4 (a *ᵥ x - b *ᵥ m) (q *ᵥ x + k • t - c *ᵥ m) (-m) := by
  simp [CoreArithmeticNs626, fromBlocks_mulVec, smul_mulVec, mulVec_neg, sub_eq_add_neg, ← Sum.elim_add_add, add_assoc]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem core_arithmetic_eq_of_matrix_lem_284 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) (b : Matrix ι ρ R)
    (q : Matrix ρ ι R) (k : R) (c : Matrix ρ ρ R) :
    (CoreArithmeticNs626 a b q k c).map f = CoreArithmeticNs626 (a.map f) (b.map f) (q.map f) (f k) (c.map f) := by
  ext (i | i | i) (j | j | j) <;> simp [CoreArithmeticNs626, one_apply, apply_ite f]
omit [Fintype ι] [DecidableEq ι] [Fintype ρ] in
theorem core_arithmetic_eq_of_matrix_lem_566 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (a : Matrix ι ι R) :
    (CoreArithmeticNs1448 ρ a).map f = CoreArithmeticNs1448 ρ (a.map f) := by
  ext (i | i | i) (j | j | j) <;> simp [CoreArithmeticNs1448, one_apply, apply_ite f]
theorem PolynomialRingsNs232.core_arithmetic_le_lem_1400 (F : PolynomialRingsNs232 Ω) : PolynomialRingsNs232 (CoreArithmeticNs1448 ρ Ω) :=
  ⟨by simp [CoreArithmeticNs1448, fromBlocks_transpose, F.mvpolyPolySumDef_28, fromBlocks_neg], by
    rw [← fromBlocks_one, ← fromBlocks_one (l := ρ), fromBlocks_neg, fromBlocks_neg]
    simp [CoreArithmeticNs1448, fromBlocks_multiply, F.sq]⟩
theorem core_arithmetic_eq_of_matrix_lem_656 (b : Matrix ι ρ ℂ) (a : Matrix ι ι ℂ) (m : ρ → ℂ) (x : ι → ℂ) :
    m ⬝ᵥ (bᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * a) *ᵥ x = artinGaloisDef_26 Ω (b *ᵥ m) (a *ᵥ x) := by
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, artinGaloisDef_26]
theorem core_arithmetic_eq_of_matrix_lem_166 (F : PolynomialRingsNs232 Ω) (a : Matrix ι ι ℂ) (b : Matrix ι ρ ℂ) (k : ℂ) (c : Matrix ρ ρ ℂ) (x : ι → ℂ) (t m : ρ → ℂ) :
    CoreArithmeticNs3092 Ω Θ v s (CoreArithmeticNs626 a b (-(bᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * a)) k c *ᵥ matrix_linear_ne_zero_lem_4 x t (-m)) = L Ω (a *ᵥ x) Θ ((v - b) *ᵥ m) *
      (ex ((m ⬝ᵥ (s - c) *ᵥ m + artinGaloisDef_26 Ω (b *ᵥ m) (v *ᵥ m)) / 2) * ex (k * (m ⬝ᵥ t) / 2)) := by
  rw [core_arithmetic_eq_of_matrix_lem_638, core_arithmetic_eq_lem_4534, complex_analytic_eq_of_matrix_lem, complex_analytic_eq_of_matrix_lem, sub_mulVec, sub_add_eq_add_sub, add_sub_assoc (v *ᵥ m), mul_right_comm, mul_right_comm _ (Θ _),
    ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166, ← artin_galois_eq_lem_10166]
  congr 2
  have := F.matrix_linear_mem_lem_14 (b *ᵥ m) (a *ᵥ x)
  simp only [neg_mulVec, dotProduct_add, dotProduct_sub, dotProduct_neg, core_arithmetic_eq_of_matrix_lem_656, dotProduct_smul, smul_eq_mul, sub_mulVec]
  simp only [artinGaloisDef_26, mulVec_sub, sub_dotProduct, dotProduct_sub] at this ⊢
  linear_combination (-1 / 2) * this
def CoreArithmeticNs1118 {R : Type} [CommRing R] (U : LinearRecurrenceNs110 ι ρ R) : Prop := ∀ j, U (.inr (.inr j)) = Pi.single (.inr (.inr j)) 1
omit [Fintype ι] [Fintype ρ] in
theorem core_arithmetic_prop_of_matrix_lem_30 {R : Type} [CommRing R] (a : Matrix ι ι R) (b : Matrix ι ρ R) (q : Matrix ρ ι R) (k : R)
    (c : Matrix ρ ρ R) : CoreArithmeticNs1118 (CoreArithmeticNs626 a b q k c) := fun j => by
  ext (i | i | i) <;> simp [CoreArithmeticNs626, one_apply, Pi.single_apply, eq_comm]
theorem CoreArithmeticNs1118.suppCoeffDef {U : LinearRecurrenceNs110 ι ρ ℤ} (h : CoreArithmeticNs1118 U) (y : coreArithmeticDef_2008 ι ρ → ℂ) (j : ρ) : (polynomial_rings_eq_of_matrix_lem_166 U *ᵥ y) (.inr (.inr j)) = y (.inr (.inr j)) := by
  simp [mulVec, dotProduct, matrix_eq_lem_2764, h j, Pi.single_apply]
theorem CoreArithmeticNs1118.mul {R : Type} [CommRing R] {U : LinearRecurrenceNs110 ι ρ R} (h : CoreArithmeticNs1118 U) (V : LinearRecurrenceNs110 ι ρ R) (j : ρ) :
    (U * V) (.inr (.inr j)) = V (.inr (.inr j)) := by
  ext a; simp [mul_apply, h j, Pi.single_apply]
omit [Fintype ι] [Fintype ρ] in
theorem CoreArithmeticNs1118.map {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') {U : LinearRecurrenceNs110 ι ρ R} (h : CoreArithmeticNs1118 U) : CoreArithmeticNs1118 (U.map f) :=
  fun j => by ext a; simp [h j, Pi.single_apply, apply_ite f]
theorem core_arithmetic_eq_lem_21406 (D : SchemesCurvesNs262 Ω χ J₀ Θ) {N : ℕ} {y w : coreArithmeticDef_2008 ι ρ → ℂ} (hy : (N : ℂ) • y ∈ complexAnalyticDef_22 _) (hw : w ∈ complexAnalyticDef_22 _)
    (h0 : ∀ j, ((2 * N : ℂ) • w) (.inr (.inr j)) = 0) : CoreArithmeticNs3092 Ω Θ v s (y + (2 * N : ℂ) • w) = CoreArithmeticNs3092 Ω Θ v s y := by
  obtain ⟨x, t, m, rfl⟩ := abs_iff_lem_168 y
  obtain ⟨x', t', m', rfl⟩ := abs_iff_lem_168 w
  rw [← one_smul ℂ (matrix_linear_ne_zero_lem_4 _ _ _), core_arithmetic_iff_lem_144, one_smul, one_smul] at hw
  obtain ⟨a, -, c⟩ := core_arithmetic_iff_lem_144.1 hy
  obtain ⟨n, hn⟩ := complex_analytic_eq_of_matrix_lem_16 1 c hw.2.1
  have : matrix_linear_ne_zero_lem_4 x t (-m) + (2 * N : ℂ) • matrix_linear_ne_zero_lem_4 x' t' (-m') = matrix_linear_ne_zero_lem_4 (x + (2 * N : ℂ) • x') (t + (2 * N : ℂ) • t') (-m) := by
    ext (i | i | i)
    exacts [rfl, rfl, by rw [Pi.add_apply, h0, add_zero]; rfl]
  rw [this, core_arithmetic_eq_lem_4534, core_arithmetic_eq_lem_4534, D.matrix_linear_eq_lem_4622 a hw.1]
  congr 1; refine complex_analytic_exists_lem_2 n ?_
  simp only [artinGaloisDef_26, map_one, one_mulVec, smul_dotProduct, dotProduct_add, dotProduct_smul, smul_eq_mul] at hn ⊢
  linear_combination hn
theorem core_arithmetic_eq_lem_18870 (D : SchemesCurvesNs262 Ω χ J₀ Θ) {N K : ℕ} {X Y : LinearRecurrenceNs110 ι ρ ℤ} (hX : CoreArithmeticNs1118 X) (hY : CoreArithmeticNs1118 Y) (h : MatrixLinearNs774 K X Y) (hd : 2 * N ^ 2 ∣ K)
    {y : coreArithmeticDef_2008 ι ρ → ℂ} (hy : (N : ℂ) • y ∈ complexAnalyticDef_22 _) : CoreArithmeticNs3092 Ω Θ v s (polynomial_rings_eq_of_matrix_lem_166 X *ᵥ y) = CoreArithmeticNs3092 Ω Θ v s (polynomial_rings_eq_of_matrix_lem_166 Y *ᵥ y) := by
  obtain ⟨w, hw, e⟩ := h.matrix_linear_exists_of_matrix_lem_40 hd hy
  rw [e, core_arithmetic_eq_lem_21406 D (complex_analytic_mem_of_matrix_lem_2 Y hy) hw fun j => ?_]
  have := congrFun e (.inr (.inr j))
  rwa [Pi.add_apply, hX.suppCoeffDef, hY.suppCoeffDef, left_eq_add] at this
def matrixDef_610 {ι ρ R : Type} (U : LinearRecurrenceNs110 ι ρ R) : Matrix ι ρ R := U.submatrix .inl (.inr ∘ .inr)
def IsMatrixIffPred2 {ι ρ R : Type} (U : LinearRecurrenceNs110 ι ρ R) : Matrix ρ ρ R := U.submatrix (.inr ∘ .inl) (.inr ∘ .inr)
omit [DecidableEq ι] in
theorem core_arithmetic_iff_of_matrix_lem_20 {R : Type} [CommRing R] (O a : Matrix ι ι R) (p b : Matrix ι ρ R) (q : Matrix ρ ι R) (t c : Matrix ρ ρ R)
    (k : R) : (fromBlocks a (fromCols p b) (fromRows q 0) (fromBlocks t c 0 1))ᵀ * CoreArithmeticNs1448 ρ O *
      fromBlocks a (fromCols p b) (fromRows q 0) (fromBlocks t c 0 1) = k • CoreArithmeticNs1448 ρ O ↔
    aᵀ * O * a = k • O ∧ (aᵀ * O * p = 0 ∧ aᵀ * O * b - qᵀ = 0) ∧ (pᵀ * O * a = 0 ∧ bᵀ * O * a + q = 0) ∧
      (pᵀ * O * p = 0 ∧ pᵀ * O * b - tᵀ = -(k • 1)) ∧ bᵀ * O * p + t = k • 1 ∧ bᵀ * O * b + (c - cᵀ) = 0 := by
  simp [← Matrix.ext_iff, CoreArithmeticNs1448, mul_apply, one_apply, forall_and, sub_eq_add_neg, and_assoc, apply_ite (Neg.neg : R → R)]
  tauto
theorem sum_exists_of_lin_indep_lem {R : Type} [CommRing R] {O : Matrix ι ι R} (hO : O * O = -1) {U : LinearRecurrenceNs110 ι ρ R} (h : CoreArithmeticNs1118 U) {k k' : R}
    (hk : k' * k = 1) (e : Uᵀ * CoreArithmeticNs1448 ρ O * U = k • CoreArithmeticNs1448 ρ O) :
    U = CoreArithmeticNs626 U.toBlocks₁₁ (matrixDef_610 U) (-((matrixDef_610 U)ᵀ * O * U.toBlocks₁₁)) k (IsMatrixIffPred2 U) ∧
      U.toBlocks₁₁ᵀ * O * U.toBlocks₁₁ = k • O ∧ IsMatrixIffPred2 U - (IsMatrixIffPred2 U)ᵀ = -((matrixDef_610 U)ᵀ * O * matrixDef_610 U) := by
  have h1 : U = fromBlocks U.toBlocks₁₁ (fromCols (U.submatrix .inl (.inr ∘ .inl)) (matrixDef_610 U))
      (fromRows (U.submatrix (.inr ∘ .inl) .inl) 0) (fromBlocks (U.submatrix (.inr ∘ .inl) (.inr ∘ .inl)) (IsMatrixIffPred2 U) 0 1) := by
    ext (i | i | i) (j | j | j) <;> first | rfl | simp [h i, one_apply, Pi.single_apply, eq_comm]
  rw [h1, core_arithmetic_iff_of_matrix_lem_20] at e
  obtain ⟨e1, ⟨e2, -⟩, ⟨-, matrix_linear_eq_lem_9940⟩, -, matrix_linear_eq_lem_662, matrix_linear_eq_lem_8308⟩ := e
  have core_arithmetic_le_lem_4728 : (U.toBlocks₁₁ * ((-k') • O)) * (U.toBlocks₁₁ᵀ * O) = 1 := mul_eq_one_comm.1 (by
    rw [← mul_assoc, e1, smul_mul_assoc, mul_smul_comm, hO, smul_smul]; simp [mul_comm k, hk])
  have p0 : U.submatrix .inl (.inr ∘ .inl) = 0 := by rw [← Matrix.one_mul (U.submatrix _ _), ← core_arithmetic_le_lem_4728, Matrix.mul_assoc, e2]; simp
  rw [p0, Matrix.mul_zero, zero_add] at matrix_linear_eq_lem_662
  refine ⟨?_, e1, eq_neg_of_add_eq_zero_right matrix_linear_eq_lem_8308⟩
  rw [CoreArithmeticNs626, ← matrix_linear_eq_lem_662, ← p0, ← eq_neg_of_add_eq_zero_right matrix_linear_eq_lem_9940]; exact h1
theorem core_arithmetic_eq_lem_1150 {N K : ℕ} (hK : 0 < K) (hd : 2 * N ^ 2 ∣ K) {k : ℤ} (h : σ (ex (1 / K)) = ex (k / K)) {m t : ρ → ℂ}
    (hm : (N : ℂ) • m ∈ complexAnalyticDef_22 ρ) (ht : (N : ℂ) • t ∈ complexAnalyticDef_22 ρ) : σ (ex (m ⬝ᵥ t / 2)) = ex (k * (m ⬝ᵥ t) / 2) := by
  obtain ⟨n, hn⟩ := complex_analytic_eq_of_matrix_lem_16 1 hm ht
  obtain ⟨c, hc⟩ := hd
  have h0 : (K : ℂ) ≠ 0 := by exact_mod_cast hK.ne'
  have hc' : (K : ℂ) = 2 * N ^ 2 * c := by exact_mod_cast hc
  rw [complex_analytic_eq_lem_218, complex_analytic_eq_zero_lem_10, artinGaloisDef_26, map_one, one_mulVec] at hn
  have h1 : m ⬝ᵥ t / 2 = (n * c : ℤ) * (1 / K : ℂ) := by push_cast; field_simp; rw [hc', ← hn]; ring
  rw [mul_div_assoc, h1, zmod_lt_lem_6 h]; congr 1; ring
theorem zmod_eq_lem_62 {N : ℕ} (hN : 0 < N) {k k' : ℤ} (h : σ (ex (1 / N)) = ex (k / N))
    (h' : σ.symm (ex (1 / N)) = ex (k' / N)) : (k' : ZMod N) * k = 1 := by
  have := zmod_lt_lem_6 h k'
  rw [mul_one_div, ← h', RingEquiv.apply_symm_apply] at this
  have := zmod_eq_lem_1032 hN (a := 1) (b := k' * k) (by push_cast; rw [this, mul_div_assoc])
  push_cast at this; exact this.symm
theorem core_arithmetic_eq_lem_20338 {N N' : ℕ} (hN' : 0 < N') (hd : N ∣ N') {k : ℤ} (h : σ (ex (1 / N')) = ex (k / N')) :
    σ (ex (1 / N)) = ex (k / N) := by
  obtain ⟨e, rfl⟩ := hd
  have h1 : (N : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_right hN').ne'
  have h2 : (e : ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hN').ne'
  convert zmod_lt_lem_6 h e using 2
  · congr 1; push_cast; field_simp
  · push_cast; field_simp
theorem ideal_matrix_prime_iff_lem_2 {a b : Type} {N : ℕ} {X Y : Matrix a b ℤ} :
    IsMatrixMatrixMemPred N X Y ↔ X.map (Int.castRingHom (ZMod N)) = Y.map (Int.castRingHom (ZMod N)) := by
  simp only [IsMatrixMatrixMemPred, ← Matrix.ext_iff, map_apply, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Matrix.sub_apply, Int.cast_sub,
    sub_eq_zero, eq_intCast]
theorem artin_galois_eq_lem_2758 (N : ℕ) (X : Matrix ι ι ℤ) : rho N X = X.map (Int.castRingHom (ZMod N)) := rfl
theorem core_arithmetic_eq_of_matrix_lem_208 {a b c d R : Type} [Fintype b] [Fintype c] [CommRing R] (f : ℤ →+* R) (X : Matrix b a ℤ) (Y : Matrix b c ℤ)
    (Z : Matrix c d ℤ) : (-(Xᵀ * Y * Z)).map f = -((X.map f)ᵀ * Y.map f * Z.map f) := by
  ext; simp [mul_apply]
def MatrixLinearNs1366 (Ω a : Matrix ι ι ℤ) (b : Matrix ι ρ ℤ) (k : ℤ) (c : Matrix ρ ρ ℤ) : LinearRecurrenceNs110 ι ρ ℤ := CoreArithmeticNs626 a b (-(bᵀ * Ω * a)) k c
theorem core_arithmetic_eq_of_matrix_lem_50 (a : Matrix ι ι ℤ) (b : Matrix ι ρ ℤ) (k : ℤ) (c : Matrix ρ ρ ℤ) :
    polynomial_rings_eq_of_matrix_lem_166 (MatrixLinearNs1366 Ω a b k c) = CoreArithmeticNs626 (polynomial_rings_eq_of_matrix_lem_166 a) (witt_subspace_eq_lem_2366 b) (-((witt_subspace_eq_lem_2366 b)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * polynomial_rings_eq_of_matrix_lem_166 a)) k (witt_subspace_eq_lem_2366 c) :=
  (core_arithmetic_eq_of_matrix_lem_284 (Int.castRingHom ℂ) _ _ _ _ _).trans (by rw [core_arithmetic_eq_of_matrix_lem_208]; rfl)
theorem core_arithmetic_iff_of_matrix_lem_26 (F : PolynomialRingsNs232 Ω) {N K : ℕ} (hK : 0 < K) (hd : 2 * N ^ 2 ∣ K) {k : ℤ} (h : σ (ex (1 / K)) = ex (k / K))
    {a : Matrix ι ι ℤ} {b : Matrix ι ρ ℤ} {c : Matrix ρ ρ ℤ} {x : ι → ℂ} {t m : ρ → ℂ} (hm : (N : ℂ) • m ∈ complexAnalyticDef_22 ρ)
    (ht : (N : ℂ) • t ∈ complexAnalyticDef_22 ρ) : σ (CoreArithmeticNs3092 Ω Θ v s (matrix_linear_ne_zero_lem_4 x t (-m))) = κ * CoreArithmeticNs3092 Ω witt_fld v' s' (polynomial_rings_eq_of_matrix_lem_166 (MatrixLinearNs1366 Ω a b k c) *ᵥ matrix_linear_ne_zero_lem_4 x t (-m)) ↔
      σ (L Ω x Θ (v *ᵥ m)) = κ * ex ((m ⬝ᵥ (s' - witt_subspace_eq_lem_2366 c) *ᵥ m + artinGaloisDef_26 Ω (witt_subspace_eq_lem_2366 b *ᵥ m) (v' *ᵥ m)) / 2) / σ (ex (m ⬝ᵥ s *ᵥ m / 2)) *
        L Ω (polynomial_rings_eq_of_matrix_lem_166 a *ᵥ x) witt_fld ((v' - witt_subspace_eq_lem_2366 b) *ᵥ m) := by
  rw [core_arithmetic_eq_of_matrix_lem_50, core_arithmetic_eq_of_matrix_lem_166 F, core_arithmetic_eq_lem_4534, dotProduct_add, add_div, artin_galois_eq_lem_10166, map_mul, map_mul, core_arithmetic_eq_lem_1150 hK hd h hm ht, ← mul_assoc,
    ← mul_assoc _ (ex _), ← mul_assoc κ, mul_left_inj' (torus_fourier_ne_zero_lem_4 _), div_mul_eq_mul_div,
    eq_div_iff ((map_ne_zero σ).2 (torus_fourier_ne_zero_lem_4 _)), mul_assoc κ, mul_comm (ex _)]

structure CoreArithmeticNs3660 (Ω : Matrix ι ι ℤ) (σ : ℂ ≃+* ℂ) (Θ witt_fld : (ι → ℂ) → ℂ) (v v' : Matrix ι ρ ℂ) (s s' : Matrix ρ ρ ℂ)
    (U : ℕ → LinearRecurrenceNs110 ι ρ ℤ) : Prop where
  am : MatrixLinearNs1674 (CoreArithmeticNs1448 ρ Ω) σ (CoreArithmeticNs3092 Ω Θ v s) (CoreArithmeticNs3092 Ω witt_fld v' s') U
  row : ∀ N, CoreArithmeticNs1118 (U N)
variable {U : ℕ → LinearRecurrenceNs110 ι ρ ℤ}
theorem CoreArithmeticNs3660.sum_exists_of_lin_indep_lem (M : CoreArithmeticNs3660 Ω σ Θ witt_fld v v' s s' U) (F : PolynomialRingsNs232 Ω) {K : ℕ} (hK : 0 < K) : ∃ k : ℤ, σ (ex (1 / K)) = ex (k / K) ∧
    MatrixLinearNs774 K (U K) (MatrixLinearNs1366 Ω (U K).toBlocks₁₁ (matrixDef_610 (U K)) k (IsMatrixIffPred2 (U K))) ∧ MatrixLinearNs774 K ((U K).toBlocks₁₁ᵀ * Ω * (U K).toBlocks₁₁) (k • Ω) ∧
    IsMatrixMatrixMemPred K (IsMatrixIffPred2 (U K) - (IsMatrixIffPred2 (U K))ᵀ) (-((matrixDef_610 (U K))ᵀ * Ω * matrixDef_610 (U K))) := by
  obtain ⟨k, h1, h2⟩ := M.am.mul K hK
  obtain ⟨k', h3⟩ := matrix_linear_eq_lem_5910 σ.symm hK
  rw [matrix_zmod_iff_lem_18, map_mul, map_mul, matrix_zmod_eq_lem_50, matrix_zmod_iff_lem, artin_galois_eq_lem_2758 K (CoreArithmeticNs1448 _ _), core_arithmetic_eq_of_matrix_lem_566] at h2
  obtain ⟨a, b, c⟩ := CoreArithmeticNs4000.sum_exists_of_lin_indep_lem (by rw [← artin_galois_eq_lem_2758, ← map_mul, F.sq]; simp) ((M.row K).map _) (zmod_eq_lem_62 hK h1 h3) h2
  refine ⟨k, h1, matrix_zmod_iff_lem_18.2 ?_, matrix_zmod_iff_lem_18.2 ?_, ideal_matrix_prime_iff_lem_2.2 ?_⟩
  · rw [MatrixLinearNs1366, artin_galois_eq_lem_2758 K (CoreArithmeticNs626 _ _ _ _ _), core_arithmetic_eq_of_matrix_lem_284, core_arithmetic_eq_of_matrix_lem_208]; exact a
  · rw [map_mul, map_mul, matrix_zmod_iff_lem]; exact b
  · rw [core_arithmetic_eq_of_matrix_lem_208, Matrix.map_sub _ (map_sub _)]; exact c
theorem CoreArithmeticNs3660.artinGaloisDef_58 (M : CoreArithmeticNs3660 Ω σ Θ witt_fld v v' s s' U) (D' : SchemesCurvesNs262 Ω χ' J' witt_fld) (V : Val σ (CoreArithmeticNs3092 Ω Θ v s) (CoreArithmeticNs3092 Ω witt_fld v' s') U κ) :
    Val σ Θ witt_fld (fun N => (U N).toBlocks₁₁) κ ∧ MatrixLinearNs1674 Ω σ Θ witt_fld (fun N => (U N).toBlocks₁₁) ∧
      CombinatoricsGraphNs392 Ω σ Θ witt_fld (fun N => (U N).toBlocks₁₁) κ v v' s s' (fun N => matrixDef_610 (U N)) fun N => IsMatrixIffPred2 (U N) := by
  have z : ∀ c : ℂ, c • (0 : ρ → ℂ) ∈ complexAnalyticDef_22 ρ := fun c => by simpa using zero_mem (complexAnalyticDef_22 ρ)
  have a : ∀ N K : ℕ, 0 < K → 2 * N ^ 2 ∣ K → ∀ x m, (N : ℂ) • x ∈ complexAnalyticDef_22 ι → (N : ℂ) • m ∈ complexAnalyticDef_22 ρ → _ := fun N K hK hd x m hx hm =>
    (core_arithmetic_iff_of_matrix_lem_26 D'.form hK hd (M.sum_exists_of_lin_indep_lem D'.form hK).choose_spec.1 hm (z _)).1 ((V.2 N K hK hd _ (core_arithmetic_iff_lem_144.2 ⟨hx, z _, hm⟩)).trans
      (congrArg _ (core_arithmetic_eq_lem_18870 D' (M.row K) (core_arithmetic_prop_of_matrix_lem_30 _ _ _ _ _) (M.sum_exists_of_lin_indep_lem D'.form hK).choose_spec.2.1 hd (core_arithmetic_iff_lem_144.2 ⟨hx, z _, hm⟩))))
  have b : Val σ Θ witt_fld (fun N => (U N).toBlocks₁₁) κ := ⟨V.1, fun N K hK hd x hx => by
    simpa [complex_analytic_eq_of_matrix_lem, matrix_eq_zero_lem_200, torus_fourier_ne_zero_lem] using a N K hK hd x 0 hx (z _)⟩
  have c : ∀ N N', 0 < N' → N ∣ N' → MatrixLinearNs774 N (U N).toBlocks₁₁ (U N').toBlocks₁₁ := fun N N' p q i j =>
    M.am.core_arithmetic_ne_zero_lem_468 N N' p q (.inl i) (.inl j)
  exact ⟨b, ⟨c, fun K hK => let ⟨k, p, _, q, _⟩ := M.sum_exists_of_lin_indep_lem D'.form hK; ⟨k, p, q⟩, κ, b⟩, fun N K hK hd m hm x hx => by
    rw [a N K hK hd x m hx hm, D'.matrix_linear_eq_of_matrix_lem_408 (c _ _ hK hd) dvd_rfl hx]⟩
theorem core_arithmetic_eq_of_matrix_lem_290 (h : MatrixLinearNs1674 Ω σ Θ witt_fld u) (D' : SchemesCurvesNs262 Ω χ' J' witt_fld) (hκ : κ ≠ 0) {B : ℕ → Matrix ι ρ ℤ} {C : ℕ → Matrix ρ ρ ℤ}
    (core_arithmetic_ne_zero_lem_468 : ∀ N N', 0 < N' → N ∣ N' → IsMatrixMatrixMemPred N (B N) (B N') ∧ IsMatrixMatrixMemPred N (C N) (C N'))
    (sk : ∀ N, 0 < N → IsMatrixMatrixMemPred N (C N - (C N)ᵀ) (-((B N)ᵀ * Ω * B N))) (l : CombinatoricsGraphNs392 Ω σ Θ witt_fld u κ v v' s s' B C) :
    ∃ k : ℕ → ℤ, CoreArithmeticNs3660 Ω σ Θ witt_fld v v' s s' fun N => MatrixLinearNs1366 Ω (u N) (B N) (k N) (C N) := by
  choose! k h1 h2 using h.mul
  refine ⟨k, ⟨fun N N' a b => matrix_zmod_iff_lem_18.2 ?_, fun N hN => ⟨k N, h1 N hN, matrix_zmod_iff_lem_18.2 ?_⟩, κ, hκ, fun N K hK hd y hy => ?_⟩,
    fun N => core_arithmetic_prop_of_matrix_lem_30 _ _ _ _ _⟩
  · have hN := Nat.pos_of_dvd_of_pos b a
    have e := zmod_eq_lem_1032 hN ((h1 N hN).symm.trans (core_arithmetic_eq_lem_20338 a b (h1 N' a)))
    simp only [MatrixLinearNs1366, artin_galois_eq_lem_2758, core_arithmetic_eq_of_matrix_lem_284, core_arithmetic_eq_of_matrix_lem_208, ideal_matrix_prime_iff_lem_2.1 (core_arithmetic_ne_zero_lem_468 N N' a b).1, ideal_matrix_prime_iff_lem_2.1 (core_arithmetic_ne_zero_lem_468 N N' a b).2,
      ideal_matrix_prime_iff_lem_2.1 (h.core_arithmetic_ne_zero_lem_468 N N' a b), eq_intCast, e]
  · have e1 := matrix_zmod_iff_lem_18.1 (h2 N hN)
    have e2 := ideal_matrix_prime_iff_lem_2.1 (sk N hN)
    have matrix_linear_eq_lem_9940 : (rho N Ω)ᵀ = -rho N Ω := by rw [← matrix_zmod_eq_lem_50, D'.form.mvpolyPolySumDef_28, map_neg]
    rw [core_arithmetic_eq_of_matrix_lem_208, Matrix.map_sub _ (map_sub _), transpose_map] at e2
    rw [map_mul, map_mul, matrix_zmod_eq_lem_50, matrix_zmod_iff_lem] at e1 ⊢
    simp only [artin_galois_eq_lem_2758] at e1 matrix_linear_eq_lem_9940
    simp only [MatrixLinearNs1366, artin_galois_eq_lem_2758, core_arithmetic_eq_of_matrix_lem_284, core_arithmetic_eq_of_matrix_lem_566, core_arithmetic_eq_of_matrix_lem_208, eq_intCast]
    rw [CoreArithmeticNs626, core_arithmetic_iff_of_matrix_lem_20]
    generalize Int.castRingHom (ZMod N) = f at e1 e2 matrix_linear_eq_lem_9940 ⊢
    simp [e1, e2, matrix_linear_eq_lem_9940, ← Matrix.mul_assoc]
  · obtain ⟨x, t, m, rfl⟩ := abs_iff_lem_168 y
    obtain ⟨a, b, c⟩ := core_arithmetic_iff_lem_144.1 hy
    have hN : 0 < N := Nat.pos_of_ne_zero (by rintro rfl; simp at hd; omega)
    exact (core_arithmetic_iff_of_matrix_lem_26 D'.form hK hd (h1 K hK) c b).2 ((l N K hK hd m c).at h D' hN dvd_rfl hK hd a)
theorem CoreArithmeticNs3660.core_arithmetic_eq_lem_90 (M : CoreArithmeticNs3660 Ω σ Θ witt_fld v v' s s' U) (D' : SchemesCurvesNs262 Ω χ' J' witt_fld) :
    ∃ W, CoreArithmeticNs3660 Ω σ.symm witt_fld Θ v' v s' s W ∧ ∀ N, 0 < N → rho N (W N) * rho N (U N) = 1 ∧ rho N (U N) * rho N (W N) = 1 := by
  have F := D'.form.core_arithmetic_le_lem_1400 (ρ := ρ)
  have : ∀ N, ∃ w, CoreArithmeticNs1118 w ∧ (0 < N → rho N (U N) * rho N w = 1) := fun N => by
    rcases N.eq_zero_or_pos with rfl | hN
    · exact ⟨_, M.row 0, by simp⟩
    obtain ⟨k, hk, hu⟩ := M.am.mul N hN
    obtain ⟨k', hk'⟩ := matrix_linear_eq_lem_5910 σ.symm hN
    rw [matrix_zmod_iff_lem_18, map_mul, map_mul, matrix_zmod_eq_lem_50, matrix_zmod_iff_lem] at hu
    have h1 : rho N (U N) * rho N ((-k') • (CoreArithmeticNs1448 ρ Ω * ((U N)ᵀ * CoreArithmeticNs1448 ρ Ω))) = 1 := mul_eq_one_comm.1 (by
      rw [matrix_zmod_iff_lem, map_mul, map_mul, matrix_zmod_eq_lem_50, smul_mul_assoc, mul_assoc, hu, mul_smul_comm, ← map_mul, F.sq, smul_smul]
      simp [zmod_eq_lem_62 hN hk hk'])
    generalize (-k') • (CoreArithmeticNs1448 ρ Ω * ((U N)ᵀ * CoreArithmeticNs1448 ρ Ω)) = w at h1
    refine ⟨Matrix.of (matrix_linear_ne_zero_lem_4 (fun i => w (.inl i)) (fun i => w (.inr (.inl i))) fun j => Pi.single (.inr (.inr j)) 1),
      fun j => rfl, fun _ => Eq.trans (congrArg _ ?_) h1⟩
    ext (i | i | i) a
    exacts [rfl, rfl, by
      rw [← ((M.row N).map _).mul (rho N w) i, ← artin_galois_eq_lem_2758, h1]; simp [matrix_linear_iff_lem_812, one_apply, Pi.single_apply, eq_comm]]
  choose w r hw using this
  have hw' := fun N hN => mul_eq_one_comm.1 (hw N hN)
  have cg : ∀ N, 0 < N → MatrixLinearNs774 N (U N * w N) 1 := fun N hN => matrix_zmod_iff_lem_18.2 (by simpa using hw N hN)
  obtain ⟨κ, hκ, core_arithmetic_eq_lem_15176⟩ := M.am.val
  refine ⟨w, ⟨⟨fun N N' hN' hd => ?_, fun N hN => ?_, σ.symm κ⁻¹, by simpa using hκ, fun N N' hN' hd y hy => ?_⟩, r⟩,
    fun N hN => ⟨hw' N hN, hw N hN⟩⟩
  · have h2 := matrix_zmod_iff_lem_18.1 ((cg N' hN').polynomial_rings_eq_lem_88 hd)
    rw [map_mul, map_one, ← matrix_zmod_iff_lem_18.1 (M.am.core_arithmetic_ne_zero_lem_468 N N' hN' hd)] at h2
    rw [matrix_zmod_iff_lem_18, ← mul_one (rho N (w N)), ← h2, ← mul_assoc, hw' N (Nat.pos_of_dvd_of_pos hd hN'), one_mul]
  · obtain ⟨k, hk, hu⟩ := M.am.mul N hN
    obtain ⟨k', hk'⟩ := matrix_linear_eq_lem_5910 σ.symm hN
    refine ⟨k', hk', ?_⟩
    rw [matrix_zmod_iff_lem_18, map_mul, map_mul, matrix_zmod_eq_lem_50, matrix_zmod_iff_lem] at hu ⊢
    calc _ = (k' : ZMod N) • ((rho N (w N))ᵀ * ((k : ZMod N) • rho N (CoreArithmeticNs1448 ρ Ω)) * rho N (w N)) := by
          rw [mul_smul_comm, smul_mul_assoc, smul_smul, zmod_eq_lem_62 hN hk hk', one_smul]
      _ = (k' : ZMod N) • ((rho N (U N) * rho N (w N))ᵀ * rho N (CoreArithmeticNs1448 ρ Ω) * (rho N (U N) * rho N (w N))) := by
          rw [← hu, transpose_mul]; simp only [mul_assoc]
      _ = _ := by rw [hw N hN]; simp
  · have := core_arithmetic_eq_lem_15176 N N' hN' hd _ (complex_analytic_mem_of_matrix_lem_2 (w N') hy)
    rw [mulVec_mulVec, ← map_mul, core_arithmetic_eq_lem_18870 D' (fun j => ((M.row N').mul _ j).trans (r N' j))
      (fun j => by ext; simp [one_apply, Pi.single_apply, eq_comm]) (cg N' hN') hd hy, map_one, one_mulVec] at this
    apply σ.injective
    rw [map_mul, this]; simp [hκ]
theorem core_arithmetic_eq_of_matrix_lem_810 (F : PolynomialRingsNs232 Ω) {γ : Matrix ι ι ℂ} (hγ : γᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * γ = polynomial_rings_eq_of_matrix_lem_166 Ω) (b : Matrix ι ρ ℂ) (c : Matrix ρ ρ ℂ)
    (y : coreArithmeticDef_2008 ι ρ → ℂ) : CoreArithmeticNs3092 Ω Θ (γ * v + b) (s + (c + (2 : ℂ)⁻¹ • ((γ * v)ᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * b - bᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * (γ * v))))
      (CoreArithmeticNs626 γ b (-(bᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * γ)) 1 (c - (2 : ℂ)⁻¹ • (bᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * b)) *ᵥ y) = CoreArithmeticNs3092 Ω (fun y => Θ (γ *ᵥ y)) v s y := by
  obtain ⟨x, t, m, rfl⟩ := abs_iff_lem_168 y
  have d : ∀ p q : Matrix ι ρ ℂ, m ⬝ᵥ (pᵀ * polynomial_rings_eq_of_matrix_lem_166 Ω * q) *ᵥ m = artinGaloisDef_26 Ω (p *ᵥ m) (q *ᵥ m) := fun p q => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec m, vecMul_transpose, artinGaloisDef_26]
  rw [core_arithmetic_eq_of_matrix_lem_166 F, core_arithmetic_eq_lem_4534, complex_analytic_eq_of_matrix_lem_14 hγ, add_sub_cancel_right, mulVec_mulVec, ← artin_galois_eq_lem_10166]
  congr 2
  simp only [sub_mulVec, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, d, complex_analytic_eq_lem_866, F.self,
    smul_eq_mul]
  linear_combination (1 / 4) * F.matrix_linear_mem_lem_14 (b *ᵥ m) ((γ * v) *ᵥ m)

end MatrixLinearNs2372.CoreArithmeticNs4000
