import Proofs.AbelianHeights.RelativeFormConvexMeasureNs1172
import Proofs.AbelianHeights.CoreArithmeticNs2522SumProdEqPart2

namespace CoreArithmeticNs2522.RelativeForm

open CoreArithmeticNs1168.K PolynomialRingsNs410 Matrix SchemesCurvesGaloisNs4 NumberField Height Module PolynomialRingsNs1366 AbelianHeightsNs4 Arithmetic2.AbelianHeights.RelativeForm
open scoped Polynomial AlgebraicGeometry

namespace SchemesCurvesNs686

open CoreArithmeticNs1168.K.PolynomialRingsNs1402

open private sum_prod_eq_lem_16 sum_eq_lem_364 abelian_heights_ne_zero_lem_16 from Proofs.AbelianHeights.CoreArithmeticNs2522SumProdEqPart2

variable {g N : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem schemes_curves_eq_lem_1658 {F : Type} [Field F] [IsAlgClosed F] [CharZero F] (φ : F →+* ℂ) {u : ℂ} (hu : IsOfFinOrder u) :
    ∃ ζ : F, IsIntegral ℤ ζ ∧ φ ζ = u := by
  obtain ⟨n, n₀, hn⟩ := isOfFinOrder_iff_pow_eq_one.1 hu
  have : NeZero n := ⟨n₀.ne'⟩
  have : NeZero (n : F) := ⟨Nat.cast_ne_zero.2 n₀.ne'⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n F)
    (Polynomial.degree_cyclotomic_pos n F n₀).ne'
  have hp : IsPrimitiveRoot z n := (Polynomial.isRoot_cyclotomic_iff).1 hz
  obtain ⟨i, -, hi⟩ := (hp.map_of_injective φ.injective).eq_pow_of_pow_eq_one hn
  refine ⟨z ^ i, IsIntegral.of_pow n₀ ?_, by rw [map_pow, hi]⟩
  rw [← pow_mul, mul_comm, pow_mul, hp.pow_eq_one, one_pow]
  exact isIntegral_one

theorem sum_mem_lem_1806 {δ ι R : Type} [Fintype δ] [Fintype ι] [DecidableEq ι] [CommRing R] [Algebra R ℂ]
    (f : δ → ι) (X : δ → R) (F : ι → ℂ) :
    ∑ s, (∑ d ∈ Finset.univ.filter fun d => f d = s, X d) • F s = ∑ d, X d • F (f d) := by
  refine Eq.trans ?_ (Finset.sum_fiberwise Finset.univ f fun d => X d • F (f d))
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun d hd => by rw [(Finset.mem_filter.1 hd).2]

noncomputable def schemesCurvesDef_644 (g N : ℕ) : AddSubgroup (V (Fin g)) :=
  (AddMonoidHom.mk' (core_arithmetic_eq_lem_118 N) fun l l' => by rw [core_arithmetic_eq_lem_118, matrix_linear_lt_lem_124, smul_add, core_arithmetic_eq_lem_118, core_arithmetic_eq_lem_118]).range

theorem artin_galois_mem_lem_414 (b : MatrixLinearNs1568 (Fin g) N) : IsConvexMeasureExistsPred2 b ∈ schemesCurvesDef_644 g N := ⟨up b, (witt_eq_of_prime_lem_20 b).symm⟩

theorem abelian_heights_iff_lem_62 (N₀ : N ≠ 0) (hN : 4 ∣ N) (p : MatrixLinearNs1568 (Fin g) 2) : (2 : ℝ)⁻¹ • IsConvexMeasureExistsPred2 p ∈ schemesCurvesDef_644 g N := by
  obtain ⟨k, hk⟩ := hN
  refine ⟨(k : ℤ) • up p, ?_⟩
  have k₀ : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul (hk ▸ N₀))
  rw [AddMonoidHom.mk'_apply, core_arithmetic_eq_lem_118, matrix_linear_eq_zero_lem_1018, witt_eq_of_prime_lem_20, smul_smul, smul_smul, hk]
  congr 1
  push_cast
  field_simp
  norm_num

theorem schemes_curves_exists_lem_146 (N₀ : N ≠ 0) (hN : 4 ∣ N) (p : MatrixLinearNs1568 (Fin g) 2) : IsConvexMeasureExistsPred2 p ∈ schemesCurvesDef_644 g N := by
  rw [show IsConvexMeasureExistsPred2 p = (2 : ℝ)⁻¹ • IsConvexMeasureExistsPred2 p + (2 : ℝ)⁻¹ • IsConvexMeasureExistsPred2 p by module]
  exact add_mem (abelian_heights_iff_lem_62 N₀ hN p) (abelian_heights_iff_lem_62 N₀ hN p)

theorem wittSubspaceDef_16 (h : MatrixLinearNs1282 Ω) (N₀ : N ≠ 0) {β : V (Fin g)} (hβ : β ∈ schemesCurvesDef_644 g N) :
    ∃ (u : ℂ) (r : MatrixLinearNs1568 (Fin g) N), IsOfFinOrder u ∧ ∀ a, mvpoly_poly_eq_lem_4 1 β (CoreArithmeticNs1748 Ω) a = u * core_arithmetic_nonempty_lem N Ω a r :=
  hβ.elim fun l e => e ▸ abelian_heights_exists_lem_100 h N₀ l

theorem sum_eq_lem_160 (h : MatrixLinearNs1282 Ω) : ∃ c : MatrixLinearNs1568 (Fin g) 2 → ℚ, ∀ x y i j : V (Fin g),
    (2 : ℂ) ^ g * (mvpoly_poly_eq_lem_4 1 i (CoreArithmeticNs1748 Ω) x ^ 2 * mvpoly_poly_eq_lem_4 1 j (CoreArithmeticNs1748 Ω) y ^ 2) =
      ∑ b, ex (c b) * ex ((2 : ℤ) * sym (IsConvexMeasureExistsPred2 b) i) * (mvpoly_poly_eq_lem_4 1 (i + j + IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) (x + y) *
        mvpoly_poly_eq_lem_4 1 (i - j + IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) (x - y) * mvpoly_poly_eq_lem_4 1 (IsConvexMeasureExistsPred2 b) (CoreArithmeticNs1748 Ω) 0 ^ 2) := by
  obtain ⟨c, hc⟩ := sum_prod_eq_lem_16 h
  refine ⟨c, fun x y i j => ?_⟩
  have e := hc ![x + y + (i + j), x - y + (i - j), 0, 0]
  have sum : x + y + (i + j) + (x - y + (i - j)) + 0 + 0 = (2 : ℝ) • (x + i) := by module
  simp only [Fin.sum_univ_four, Fin.prod_univ_four, Matrix.cons_val, sum,
    inv_smul_smul₀ (two_ne_zero (α := ℝ))] at e
  rw [show x + y + (i + j) - (x + i) = y + j by abel, show x - y + (i - j) - (x + i) = -(y + j) by abel,
    show (0 : V (Fin g)) - (x + i) = -(x + i) by abel, complex_analytic_eq_lem_968, complex_analytic_eq_lem_968] at e
  simp only [mvpoly_poly_eq_lem_4, Complex.ofReal_one, one_mul]
  refine Eq.trans (b := ex (sym i x) * ex (sym i x) * (ex (sym j y) * ex (sym j y)) * _) ?_
    ((congrArg _ e).trans ?_)
  · ring
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  have phase : ex (sym i x) * ex (sym i x) * (ex (sym j y) * ex (sym j y)) *
      ex (c b + sym (IsConvexMeasureExistsPred2 b) ((2 : ℝ) • (x + i))) = ex (c b) * ex ((2 : ℤ) * sym (IsConvexMeasureExistsPred2 b) i) *
        (ex (sym (i + j + IsConvexMeasureExistsPred2 b) (x + y)) * ex (sym (i - j + IsConvexMeasureExistsPred2 b) (x - y)) * ex (sym (IsConvexMeasureExistsPred2 b) 0) ^ 2) := by
    have minus (u v : V (Fin g)) : sym u (-v) = -sym u v := by rw [matrix_linear_eq_zero_lem_214, matrix_linear_eq_lem_13944, ← matrix_linear_eq_zero_lem_214, matrix_linear_eq_zero_lem_214]
    simp only [complex_analytic_eq_zero_lem_28, Complex.ofReal_zero, torus_fourier_ne_zero_lem, one_pow, mul_one, ← artin_galois_eq_lem_10166]
    congr 1
    simp only [sub_eq_add_neg, matrix_linear_eq_lem_10454, matrix_linear_eq_lem_9632, matrix_linear_eq_lem_13944, minus, matrix_linear_eq_lem_7888]
    push_cast
    ring
  rw [← mul_assoc, phase, zero_add, add_assoc (x + y), add_assoc (x - y)]
  ring

theorem sum_exists_lem_92 (h : MatrixLinearNs1282 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) : ∃ w : MatrixLinearNs1568 (Fin g) N → MatrixLinearNs1568 (Fin g) N,
    (∀ b, core_arithmetic_nonempty_lem N Ω 0 (w b) ≠ 0) ∧ ∀ b : MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N, ∃ (u : MatrixLinearNs1568 (Fin g) 2 → ℂ)
      (t : _ → (MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N) × MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N), (∀ d, IsOfFinOrder (u d)) ∧ ∀ x y,
      2 ^ g * (core_arithmetic_nonempty_lem N Ω (x + y) b.1 * core_arithmetic_nonempty_lem N Ω 0 (w b.1) * (core_arithmetic_nonempty_lem N Ω (x - y) b.2 * core_arithmetic_nonempty_lem N Ω 0 (w b.2))) =
        ∑ d, u d * (core_arithmetic_nonempty_lem N Ω y (t d).1.1 * core_arithmetic_nonempty_lem N Ω y (t d).1.2 *
          (core_arithmetic_nonempty_lem N Ω x (t d).2.1 * core_arithmetic_nonempty_lem N Ω x (t d).2.2)) := by
  have mem := artin_galois_mem_lem_414 (g := g) (N := N)
  have det_eq_lem_278 := abelian_heights_iff_lem_62 (g := g) N₀ hN
  have two := schemes_curves_exists_lem_146 (g := g) N₀ hN
  choose p hp using fun b : MatrixLinearNs1568 (Fin g) N => abelian_heights_ne_zero_lem_16 h (IsConvexMeasureExistsPred2 b)
  choose v w core_arithmetic_eq_lem_15176 e using fun b => wittSubspaceDef_16 h N₀ (add_mem (mem b) (two (p b)))
  have null (b) : CoreArithmeticNs1748 Ω (IsConvexMeasureExistsPred2 b + IsConvexMeasureExistsPred2 (p b)) = v b * core_arithmetic_nonempty_lem N Ω 0 (w b) := by simpa [mvpoly_poly_eq_lem_4, sym, torus_fourier_ne_zero_lem] using e b 0
  have inv (b) : IsOfFinOrder (v b)⁻¹ := by
    obtain ⟨n, n₀, q⟩ := isOfFinOrder_iff_pow_eq_one.1 (core_arithmetic_eq_lem_15176 b)
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, n₀, by rw [inv_pow, q, inv_one]⟩
  have ne (b) : v b ≠ 0 := left_ne_zero_of_mul (null b ▸ hp b)
  obtain ⟨c, hc⟩ := sum_eq_lem_364 h
  refine ⟨w, fun b => right_ne_zero_of_mul (null b ▸ hp b), fun ⟨b₁, b₂⟩ => ?_⟩
  obtain ⟨σ, hσ, sum⟩ : ∃ σ ∈ schemesCurvesDef_644 g N, IsConvexMeasureExistsPred2 b₁ + IsConvexMeasureExistsPred2 b₂ + (IsConvexMeasureExistsPred2 b₁ + IsConvexMeasureExistsPred2 (p b₁)) + (IsConvexMeasureExistsPred2 b₂ + IsConvexMeasureExistsPred2 (p b₂)) = σ + σ :=
    ⟨_, add_mem (add_mem (mem b₁) (mem b₂)) (add_mem (det_eq_lem_278 (p b₁)) (det_eq_lem_278 (p b₂))), by module⟩
  have shift {β} (hβ : β ∈ schemesCurvesDef_644 g N) (d : MatrixLinearNs1568 (Fin g) 2) : β - σ + IsConvexMeasureExistsPred2 d ∈ schemesCurvesDef_644 g N :=
    add_mem (sub_mem hβ hσ) (two d)
  choose u₁ r₁ f₁ e₁ using fun d => wittSubspaceDef_16 h N₀ (shift (mem b₁) d)
  choose tensorLiouvilleDef_56 r₂ f₂ e₂ using fun d => wittSubspaceDef_16 h N₀ (neg_mem (shift (mem b₂) d))
  choose u₃ r₃ f₃ e₃ using fun d => wittSubspaceDef_16 h N₀ (neg_mem (shift (add_mem (mem b₁) (two (p b₁))) d))
  choose u₄ r₄ f₄ e₄ using fun d => wittSubspaceDef_16 h N₀ (neg_mem (shift (add_mem (mem b₂) (two (p b₂))) d))
  have rat {β} (hβ : β ∈ schemesCurvesDef_644 g N) : IsRat β :=
    hβ.elim fun l e => e ▸ ⟨N, l, N₀, smul_inv_smul₀ (Nat.cast_ne_zero.2 N₀) _⟩
  refine ⟨fun d => (v b₁)⁻¹ * (v b₂)⁻¹ * (ex (c d) * ex ((-2 : ℤ) * sym (IsConvexMeasureExistsPred2 d) σ)) * (u₁ d * tensorLiouvilleDef_56 d * (u₃ d * u₄ d)),
    fun d => ((r₁ d, r₂ d), r₃ d, r₄ d), fun d => (((inv b₁).mul (inv b₂)).mul
      ((combinatorics_graph_prop_lem_1286 (c d)).mul (core_arithmetic_prop_lem_2496 (matrix_linear_exists_lem_354 d) (rat hσ) (-2)))).mul
        (((f₁ d).mul (f₂ d)).mul ((f₃ d).mul (f₄ d))), fun x y => mul_left_cancel₀ (mul_ne_zero (ne b₁) (ne b₂)) ?_⟩
  have key := hc x y _ _ _ _ σ sum
  simp only [e₁, e₂, e₃, e₄, null, ← witt_subspace_ne_zero_lem_248 h] at key
  rw [Finset.mul_sum]
  refine Eq.trans (by ring) (key.trans (Finset.sum_congr rfl fun d _ => ?_))
  have := ne b₁
  have := ne b₂
  field_simp

theorem sum_exists_lem_28 (h : MatrixLinearNs1282 Ω) (N₀ : N ≠ 0) (hN : 4 ∣ N) (t : MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N) :
    ∃ (v : MatrixLinearNs1568 (Fin g) 2 → ℂ) (r : MatrixLinearNs1568 (Fin g) 2 → (MatrixLinearNs1568 (Fin g) N × MatrixLinearNs1568 (Fin g) N) × MatrixLinearNs1568 (Fin g) N),
      (∀ d, IsOfFinOrder (v d)) ∧ ∀ x y, 2 ^ g * (core_arithmetic_nonempty_lem N Ω x t.1 ^ 2 * core_arithmetic_nonempty_lem N Ω y t.2 ^ 2) =
        ∑ d, v d * (core_arithmetic_nonempty_lem N Ω (x + y) (r d).1.1 * core_arithmetic_nonempty_lem N Ω (x - y) (r d).1.2 * core_arithmetic_nonempty_lem N Ω 0 (r d).2 ^ 2) := by
  obtain ⟨c, hc⟩ := sum_eq_lem_160 h
  have two := schemes_curves_exists_lem_146 (g := g) N₀ hN
  choose u₁ r₁ f₁ e₁ using fun d => wittSubspaceDef_16 h N₀ (add_mem (add_mem (artin_galois_mem_lem_414 t.1) (artin_galois_mem_lem_414 t.2)) (two d))
  choose tensorLiouvilleDef_56 r₂ f₂ e₂ using fun d => wittSubspaceDef_16 h N₀ (add_mem (sub_mem (artin_galois_mem_lem_414 t.1) (artin_galois_mem_lem_414 t.2)) (two d))
  choose u₃ r₃ f₃ e₃ using fun d => wittSubspaceDef_16 h N₀ (two d)
  refine ⟨fun d => ex (c d) * ex ((2 : ℤ) * sym (IsConvexMeasureExistsPred2 d) (IsConvexMeasureExistsPred2 t.1)) * (u₁ d * tensorLiouvilleDef_56 d * u₃ d ^ 2),
    fun d => ((r₁ d, r₂ d), r₃ d), fun d => ((combinatorics_graph_prop_lem_1286 (c d)).mul
      (core_arithmetic_prop_lem_2496 (matrix_linear_exists_lem_354 d) (matrix_linear_exists_lem_354 t.1) 2)).mul (((f₁ d).mul (f₂ d)).mul (f₃ d).pow), fun x y => ?_⟩
  rw [witt_subspace_ne_zero_lem_248 h, witt_subspace_ne_zero_lem_248 h, hc x y]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [e₁, e₂, e₃]
  ring

end SchemesCurvesNs686

open SchemesCurvesNs686 in
theorem schemes_curves_eq_lem_3618 : IsMatrixNeZeroPred := by
  intro _ G Ω o m h ho hd
  obtain ⟨κ, -, hκ⟩ := ho
  have N₀ : (4 : ℕ) ≠ 0 := four_ne_zero
  obtain ⟨w, hw, fwd⟩ := sum_exists_lem_92 h N₀ dvd_rfl
  choose u t hu hut using fwd
  choose v r core_arithmetic_eq_lem_15176 h_step_hyp_868 using sum_exists_lem_28 h N₀ dvd_rfl
  have val (b) : core_arithmetic_nonempty_lem 4 Ω 0 b = κ * algebraMap AlgebraicNumbers ℂ (o b) := congrFun hκ b
  choose o' ho' h_step_hyp_56806 using fun b => (hd (w b)).2 fun e => hw b (by rw [val, e, map_zero, mul_zero])
  choose ζ hζ h_step_hyp_18788 using fun a d => schemes_curves_eq_lem_1658 (algebraMap AlgebraicNumbers ℂ) (hu a d)
  choose η hη h_mem_hyp_140 using fun s d => schemes_curves_eq_lem_1658 (algebraMap AlgebraicNumbers ℂ) (core_arithmetic_eq_lem_15176 s d)
  have inv (b) : algebraMap AlgebraicNumbers ℂ (o (w b)) * algebraMap AlgebraicNumbers ℂ (o' b) = m := by rw [← map_mul, h_step_hyp_56806, map_natCast]
  have matrix_linear_eq_lem_11828 (b : V (Fin G)) (i) : matrixDef_636 Ω b i = core_arithmetic_nonempty_lem 4 Ω (((4 : ℕ) : ℝ) • b) i := rfl
  set φ := algebraMap AlgebraicNumbers ℂ
  have matrix_linear_le_lem_2338 (q : AlgebraicNumbers) (z : ℂ) : q • z = φ q * z := Algebra.smul_def q z
  refine ⟨fun a s => ∑ d ∈ Finset.univ.filter fun d => (t a d).swap = s, ζ a d * (o' a.1 * o' a.2),
    fun s a => ∑ d ∈ Finset.univ.filter fun d => (r s d).1 = a, η s d * o (r s d).2 ^ 2,
    fun a s => IsIntegral.sum _ fun d _ => (hζ a d).mul ((ho' _).mul (ho' _)),
    fun s a => IsIntegral.sum _ fun d _ => (hη s d).mul ((hd _).1.pow 2), fun b c => ?_⟩
  refine ⟨fun a => 2 ^ G * m ^ 2 * κ ^ 2 * matrixDef_636 Ω (b - c) a, fun a => ?_, fun s => ?_⟩
  · rw [sum_mem_lem_1806]
    have e := hut a (((4 : ℕ) : ℝ) • b) (((4 : ℕ) : ℝ) • c)
    rw [val, val] at e
    simp only [matrix_linear_eq_lem_11828, smul_add, smul_sub, matrix_linear_le_lem_2338, map_mul, h_step_hyp_18788, Prod.fst_swap, Prod.snd_swap]
    set X : V (Fin G) := ((4 : ℕ) : ℝ) • b
    set Y : V (Fin G) := ((4 : ℕ) : ℝ) • c
    rw [Finset.sum_congr rfl fun d _ => show u a d * (φ (o' a.1) * φ (o' a.2)) * (core_arithmetic_nonempty_lem 4 Ω X (t a d).2.1 *
        core_arithmetic_nonempty_lem 4 Ω X (t a d).2.2 * (core_arithmetic_nonempty_lem 4 Ω Y (t a d).1.1 * core_arithmetic_nonempty_lem 4 Ω Y (t a d).1.2)) = u a d *
          (core_arithmetic_nonempty_lem 4 Ω Y (t a d).1.1 * core_arithmetic_nonempty_lem 4 Ω Y (t a d).1.2 * (core_arithmetic_nonempty_lem 4 Ω X (t a d).2.1 * core_arithmetic_nonempty_lem 4 Ω X (t a d).2.2)) *
            (φ (o' a.1) * φ (o' a.2)) by ring, ← Finset.sum_mul, ← e]
    linear_combination (-(2 ^ G * κ ^ 2 * core_arithmetic_nonempty_lem 4 Ω (X + Y) a.1 * core_arithmetic_nonempty_lem 4 Ω (X - Y) a.2) * φ (o (w a.2)) *
      φ (o' a.2)) * inv a.1 + (-(2 ^ G * κ ^ 2 * core_arithmetic_nonempty_lem 4 Ω (X + Y) a.1 * core_arithmetic_nonempty_lem 4 Ω (X - Y) a.2) * m) * inv a.2
  · rw [sum_mem_lem_1806]
    have e := h_step_hyp_868 s (((4 : ℕ) : ℝ) • b) (((4 : ℕ) : ℝ) • c)
    simp only [val] at e
    simp only [matrix_linear_eq_lem_11828, smul_add, smul_sub, matrix_linear_le_lem_2338, map_mul, map_pow, h_mem_hyp_140]
    set X : V (Fin G) := ((4 : ℕ) : ℝ) • b
    set Y : V (Fin G) := ((4 : ℕ) : ℝ) • c
    rw [Finset.sum_congr rfl fun d _ => show v s d * φ (o (r s d).2) ^ 2 * (core_arithmetic_nonempty_lem 4 Ω (X + Y) (r s d).1.1 *
        (2 ^ G * m ^ 2 * κ ^ 2 * core_arithmetic_nonempty_lem 4 Ω (X - Y) (r s d).1.2)) = 2 ^ G * m ^ 2 * (v s d *
          (core_arithmetic_nonempty_lem 4 Ω (X + Y) (r s d).1.1 * core_arithmetic_nonempty_lem 4 Ω (X - Y) (r s d).1.2 * (κ * φ (o (r s d).2)) ^ 2)) by ring,
      ← Finset.mul_sum, ← e]
    push_cast
    rw [show (4 : ℂ) ^ G = 2 ^ G * 2 ^ G by rw [← mul_pow]; norm_num]
    ring

end CoreArithmeticNs2522.RelativeForm
