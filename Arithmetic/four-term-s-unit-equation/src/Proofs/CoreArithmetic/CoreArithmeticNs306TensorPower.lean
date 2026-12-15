import Proofs.CoreArithmetic.CoreArithmeticNs862PrimeExists40
import Proofs.CoreArithmetic.CoreArithmeticNs862CoreArithmeticExists

noncomputable section
namespace Arithmetic2.CoreArithmeticNs862.CoreArithmeticNs306
open Classical Arithmetic2.CoreArithmeticNs2070 Arithmetic2.ArtinGaloisNs304 Arithmetic2.LevelSeven Equiv

macro "mon" : tactic => `(tactic| (apply Additive.ofMul.injective; simp only [ofMul_mul, ofMul_pow]; module))

theorem tensorPower {a b : Γ} (h : a ≤ b) (n : ℕ) : a ^ n ≤ b ^ n := pow_le_pow_left₀ zero_le' h n

theorem drop {a b c : Γ} (e : c = a * b) (h : b ≤ 1) : c ≤ a := e ▸ mul_le_of_le_one_right' h

theorem core_arithmetic_ne_zero_lem_168 {a b : Γ} (h : a ^ 7 ≤ b ^ 7) : a ≤ b := (pow_le_pow_iff_left₀ zero_le' zero_le' (by norm_num)).1 h

theorem witt_subspace_prop_lem_2 {a b c : Γ} (hc : c ≠ 0) (h : a * c ≤ b * c) : a ≤ b := le_of_mul_le_mul_right h (zero_lt_iff.2 hc)

theorem low {a t τ Θ μ : Γ} (ha : a ≤ 1) (hτ : τ ≤ 1) (h1 : Θ ≤ 1) (h2 : Θ ≤ μ)
    (h : a * t ^ 7 ≤ max (τ ^ 7 * Θ ^ 4 / μ ^ 3) (Θ ^ 7)) {n : ℕ} (hn : n ≤ 7) : a * t ^ n ≤ 1 := by
  rcases le_total t 1 with z | z
  · exact mul_le_one' ha (pow_le_one₀ zero_le' z)
  refine (mul_le_mul' le_rfl (pow_le_pow_right₀ z hn)).trans (h.trans (max_le (div_le_one_of_le₀ ?_ zero_le')
    (pow_le_one₀ zero_le' h1)))
  exact (drop (mul_comm _ _) (pow_le_one₀ zero_le' hτ)).trans ((drop (pow_succ Θ 3) h1).trans (tensorPower h2 3))

theorem sum_eq_lem_26 {τ Θ μ L y l : Γ} (h0 : Θ ≠ 0) (h1 : Θ ≤ 1) (h2 : Θ ≤ μ) (hl : l ≤ L)
    (h : μ ^ 2 * y ^ 7 ≤ τ ^ 7 * Θ ^ 4 * L ^ 7) : μ ^ 2 * (τ * l * y ^ 2) ^ 4 ≤ τ ^ 12 * Θ ^ 2 * L ^ 12 := by
  have q : Θ ^ 2 ≤ 1 := pow_le_one₀ zero_le' h1
  have hy : y ≤ τ * L := core_arithmetic_ne_zero_lem_168 (witt_subspace_prop_lem_2 (pow_ne_zero 2 h0) (((mul_le_mul' le_rfl (tensorPower h2 2)).trans_eq
    (mul_comm _ _)).trans (h.trans (drop (by mon) q))))
  calc μ ^ 2 * (τ * l * y ^ 2) ^ 4 = τ ^ 4 * l ^ 4 * (μ ^ 2 * y ^ 7) * y := by mon
    _ ≤ τ ^ 4 * L ^ 4 * (τ ^ 7 * Θ ^ 4 * L ^ 7) * (τ * L) :=
      mul_le_mul' (mul_le_mul' (mul_le_mul' le_rfl (tensorPower hl 4)) h) hy
    _ ≤ _ := drop (by mon) q

theorem coreArithmeticDef_14 {a τ Θ L k z : Γ} (hk : k ≤ L) (h : a * z ^ 4 ≤ L ^ 4) :
    a * Θ ^ 2 * (τ * L * k * z) ^ 4 ≤ τ ^ 4 * Θ ^ 2 * L ^ 12 :=
  calc a * Θ ^ 2 * (τ * L * k * z) ^ 4 = τ ^ 4 * Θ ^ 2 * L ^ 4 * k ^ 4 * (a * z ^ 4) := by mon
    _ ≤ τ ^ 4 * Θ ^ 2 * L ^ 4 * L ^ 4 * L ^ 4 := mul_le_mul' (mul_le_mul' le_rfl (tensorPower hk 4)) h
    _ = _ := by mon

section
variable {K F : Type} [Field K] [Field F] [Algebra K F] (D : Derivation K F F) (w : Valuation F Γ)
  (b : Fin 4 → F) (κ : F)
def matrix_linear_le_lem_2040 : F := artinGaloisDef_26 D (b 0 / b 1)
def MatrixLinearNs332 (c : F) : F :=
  lam D b ^ 2 * matrix_linear_le_lem_2040 D b + (lam D b * D (matrix_linear_le_lem_2040 D b) - matrix_linear_le_lem_2040 D b * D (lam D b)) + c * lam D b * matrix_linear_le_lem_2040 D b ^ 2
def wt : F := b 0 / b 1 * ((b 1 / b 3) ^ 2 / (b 2 / b 3) ^ 3)
def coreArithmeticDef_1504 : F := 6 / 7 * lam D b * (matrix_linear_le_lem_2040 D b + κ) ^ 2
def ConvexMeasureNs736 : F := wt b * MatrixLinearNs332 D b 1 ^ 4
def PolynomialRingsNs8 : F := wt b * (MatrixLinearNs332 D b 1 - coreArithmeticDef_1504 D b κ) ^ 4
def MatrixLinearNs766 : F := lam D b * matrix_linear_le_lem_2040 D b ^ 2 / 56
def artin_galois_exists_lem_268 : F := b 0 / b 3 * (b 1 / b 3) / (b 2 / b 3) * (matrix_linear_le_lem_2040 D b + κ) ^ 7
def IsMatrixLinearExistsPred212 : List F :=
  [κ, lam D b, (matrix_linear_le_lem_2040 D b + κ) ^ 7, artin_galois_exists_lem_268 D b κ, PolynomialRingsNs8 D b κ, MatrixLinearNs766 D b / (MatrixLinearNs332 D b 1 - coreArithmeticDef_1504 D b κ - MatrixLinearNs766 D b)]
def primeDef_258 (m : Fin 4) : Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 2, 3], ![2, 3, 0, 1], ![3, 2, 0, 1]] m
def complex_analytic_eq_lem_4 (m : Fin 4) : Fin 4 → F := fun j => b (primeDef_258 m j)
def sumDef_8 (m : Fin 4) : F := ![κ, -κ, -κ, κ] m
def matrix_det_sum_eq_lem (x y z : F) : F := x * (D y * D (D z) - D z * D (D y)) - y * (D x * D (D z) - D z * D (D x)) +
  z * (D x * D (D y) - D y * D (D x))
def ArtinGaloisNs2926 : Prop := w (b 0) < w (b 3) ∧ w (b 1) < w (b 3)
structure MatrixLinearNs466 (N : Γ) : Prop where
  le : ∀ i, w (b i) ≤ N
  t0 : w (b 0) = N ↔ w (b 1) = N
  t2 : w (b 2) = N ↔ w (b 3) = N
  ex : w (b 1) = N ∨ w (b 3) = N

theorem core_arithmetic_exists_lem_136 : ∀ m i, ∃ j, primeDef_258 m j = i := by decide

theorem core_arithmetic_ne_zero_lem_610 (a x y : F) (n : ℕ) : w (a * (x + y) ^ n) ≤ max (w (a * x ^ n)) (w (a * y ^ n)) := by
  simp only [map_mul, map_pow]
  exact (le_max_iff.1 (w.map_add x y)).elim (fun h => le_max_of_le_left (mul_le_mul' le_rfl (tensorPower h n)))
    fun h => le_max_of_le_right (mul_le_mul' le_rfl (tensorPower h n))

variable {D w b κ}
theorem core_arithmetic_ne_zero_lem_718 {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) : artinGaloisDef_26 D (x / y) = artinGaloisDef_26 D x - artinGaloisDef_26 D y := by
  rw [artinGaloisDef_26, artinGaloisDef_26, artinGaloisDef_26, D.leibniz_div]; simp only [smul_eq_mul]; field_simp

theorem matrix_linear_prop_of_mvpoly_poly_lem_2 {x : F} (hx : x ≠ 0) : D (artinGaloisDef_26 D x) = D (D x) / x - artinGaloisDef_26 D x ^ 2 := by
  rw [artinGaloisDef_26, D.leibniz_div]; simp only [smul_eq_mul]; field_simp

theorem matrix_linear_eq_lem_120 (hb : ∀ i, b i ≠ 0) (h : ∃ i j, D (b i / b j) ≠ 0) :
    D (b 2 / b 0) ≠ 0 ∨ D (b 3 / b 0) ≠ 0 ∨ D (b 3 / b 1) ≠ 0 := by
  by_contra z
  simp only [not_or, not_not] at z
  have e : ∀ i j, D (b i / b j) = 0 ↔ artinGaloisDef_26 D (b i) = artinGaloisDef_26 D (b j) := fun i j => by
    rw [← sub_eq_zero (a := artinGaloisDef_26 D (b i)), ← core_arithmetic_ne_zero_lem_718 (hb i) (hb j), artinGaloisDef_26, div_eq_zero_iff,
      or_iff_left (div_ne_zero (hb i) (hb j))]
  obtain ⟨i, j, h⟩ := h
  rw [e, e, e] at z
  have a : ∀ i, artinGaloisDef_26 D (b i) = artinGaloisDef_26 D (b 0) := fun i => by
    fin_cases i
    exacts [rfl, z.2.2.symm.trans z.2.1, z.1, z.2.1]
  exact h ((e i j).2 ((a i).trans (a j).symm))

theorem core_arithmetic_lt_lem_706 (hb : ∀ i, b i ≠ 0) (convexMeasureDef_642 : lam D b ≠ 0) : polynomialRingsDef_754 D w b * w (lam D b) ^ 12 =
    w (wt b * MatrixLinearNs332 D b (if w (b 0) < w (b 1) then 1 / 7 else 1) ^ 4) := by
  have e : ∀ c, IsAbsPropPred2 D b c = MatrixLinearNs332 D b c / lam D b ^ 3 := fun c => by
    rw [IsAbsPropPred2, artinGaloisDef_970, D.leibniz_div, MatrixLinearNs332, matrix_linear_le_lem_2040]; simp only [smul_eq_mul]; field_simp
  have := hb 1
  have := hb 2
  have := hb 3
  rw [polynomialRingsDef_754, e, ← map_pow, ← map_mul, wt]
  congr 1; field_simp

theorem core_arithmetic_eq_lem_13004 (hb : ∀ i, b i ≠ 0) : ConvexMeasureNs736 D b = matrix_det_sum_eq_lem D (b 0) (b 1) (b 3) ^ 4 / (b 0 * b 1 * (b 2 * b 3)) ^ 3 := by
  have := hb 0
  have := hb 1
  have := hb 2
  have := hb 3
  have e : matrix_det_sum_eq_lem D (b 0) (b 1) (b 3) = -(b 0 * b 1 * b 3 * MatrixLinearNs332 D b 1) := by
    rw [MatrixLinearNs332, lam, matrix_linear_le_lem_2040, core_arithmetic_ne_zero_lem_718 (hb 0) (hb 1), core_arithmetic_ne_zero_lem_718 (hb 1) (hb 3), map_sub, map_sub, matrix_linear_prop_of_mvpoly_poly_lem_2 (hb 0), matrix_linear_prop_of_mvpoly_poly_lem_2 (hb 1), matrix_linear_prop_of_mvpoly_poly_lem_2 (hb 3), matrix_det_sum_eq_lem]
    simp only [artinGaloisDef_26]; field_simp; ring
  rw [e, ConvexMeasureNs736, wt]; field_simp

theorem core_arithmetic_ne_zero_lem_38 (s : LevelSeven.CoreArithmeticOneNs D b) (m : Fin 4) : (∀ i, complex_analytic_eq_lem_4 b m i ≠ 0) ∧ complex_analytic_eq_lem_4 b m 0 + complex_analytic_eq_lem_4 b m 1 + complex_analytic_eq_lem_4 b m 2 + complex_analytic_eq_lem_4 b m 3 = 0 ∧
    ConvexMeasureNs736 D (complex_analytic_eq_lem_4 b m) = ConvexMeasureNs736 D b := by
  have e := s.eq
  rw [Fin.sum_univ_four] at e
  have e2 : b 2 = -(b 0 + b 1 + b 3) := by linear_combination e
  have n : ∀ i, complex_analytic_eq_lem_4 b m i ≠ 0 := fun _ => s.ne _
  refine ⟨n, ?_, ?_⟩
  · fin_cases m
    exacts [e, (by ring : b 1 + b 0 + b 2 + b 3 = _).trans e, (by ring : b 2 + b 3 + b 0 + b 1 = _).trans e,
      (by ring : b 3 + b 2 + b 0 + b 1 = _).trans e]
  rw [core_arithmetic_eq_lem_13004 n, core_arithmetic_eq_lem_13004 s.ne]
  have a1 : matrix_det_sum_eq_lem D (b 1) (b 0) (b 3) = -matrix_det_sum_eq_lem D (b 0) (b 1) (b 3) := by simp only [matrix_det_sum_eq_lem]; ring
  have a2 : matrix_det_sum_eq_lem D (b 2) (b 3) (b 1) = matrix_det_sum_eq_lem D (b 0) (b 1) (b 3) := by simp only [matrix_det_sum_eq_lem, e2, map_neg, map_add]; ring
  have a3 : matrix_det_sum_eq_lem D (b 3) (b 2) (b 1) = -matrix_det_sum_eq_lem D (b 0) (b 1) (b 3) := by simp only [matrix_det_sum_eq_lem, e2, map_neg, map_add]; ring
  fin_cases m
  · rfl
  · show matrix_det_sum_eq_lem D (b 1) (b 0) (b 3) ^ 4 / (b 1 * b 0 * (b 2 * b 3)) ^ 3 = _
    rw [a1]; ring
  · show matrix_det_sum_eq_lem D (b 2) (b 3) (b 1) ^ 4 / (b 2 * b 3 * (b 0 * b 1)) ^ 3 = _
    rw [a2]; ring
  · show matrix_det_sum_eq_lem D (b 3) (b 2) (b 1) ^ 4 / (b 3 * b 2 * (b 0 * b 1)) ^ 3 = _
    rw [a3]; ring

theorem core_arithmetic_eq_lem_14846 {x y : F} {N : Γ} (hy : w y ≤ N) (h : w (x + y) < N) (e : w x = N) : w y = N :=
  hy.eq_of_not_lt fun z => h.ne (by rw [Valuation.map_add_eq_of_lt_left _ (e ▸ z), e])

theorem core_arithmetic_le_lem_5684 (s : LevelSeven.CoreArithmeticOneNs D b) (h : w (b 0 + b 1) < norm_le_lem w b) : MatrixLinearNs466 w b (norm_le_lem w b) := by
  have le : ∀ i, w (b i) ≤ norm_le_lem w b := fun i => Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ i)
  have h' : w (b 2 + b 3) < norm_le_lem w b := by
    have e := s.eq
    rw [Fin.sum_univ_four] at e
    rwa [show b 2 + b 3 = -(b 0 + b 1) by linear_combination e, w.map_neg]
  refine ⟨le, ⟨core_arithmetic_eq_lem_14846 (le 1) h, core_arithmetic_eq_lem_14846 (le 0) (add_comm (b 0) _ ▸ h)⟩, ⟨core_arithmetic_eq_lem_14846 (le 3) h', core_arithmetic_eq_lem_14846 (le 2) (add_comm (b 2) _ ▸ h')⟩, ?_⟩
  obtain ⟨i, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => w (b i)
  fin_cases i
  exacts [.inl (core_arithmetic_eq_lem_14846 (le 1) h e.symm), .inl e.symm, .inr (core_arithmetic_eq_lem_14846 (le 3) h' e.symm), .inr e.symm]

variable {N : Γ} (h : MatrixLinearNs466 w b N)
include h
theorem MatrixLinearNs466.complex_analytic_eq_lem_4 (m : Fin 4) : MatrixLinearNs466 w (complex_analytic_eq_lem_4 b m) N := by
  fin_cases m
  exacts [⟨fun _ => h.le _, h.t0, h.t2, h.ex⟩, ⟨fun _ => h.le _, h.t0.symm, h.t2, h.ex.imp_left h.t0.2⟩,
    ⟨fun _ => h.le _, h.t2, h.t0, h.ex.symm⟩, ⟨fun _ => h.le _, h.t2.symm, h.t0, h.ex.symm.imp_left h.t2.2⟩]

theorem MatrixLinearNs466.sum_le_lem_288 : norm_le_lem w b = N := le_antisymm (Finset.sup_le fun i _ => h.le i) (h.ex.elim
  (fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 1))
  fun e => e ▸ Finset.le_sup (f := fun i => w (b i)) (Finset.mem_univ 3))

theorem MatrixLinearNs466.small (z : w (b 0) < N) : w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N :=
  have a := fun e => z.ne (h.t0.2 e)
  ⟨(h.le 1).lt_of_ne a, h.t2.2 (h.ex.resolve_left a), h.ex.resolve_left a⟩

theorem MatrixLinearNs466.sum_eq_of_mvpoly_poly_lem (z : w (b 0) < w (b 1)) : w (b 1) < N ∧ w (b 2) = N ∧ w (b 3) = N := h.small (z.trans_le (h.le 1))

theorem MatrixLinearNs466.all (z : ¬ ArtinGaloisNs2926 w b) (e : w (b 3) = N) (i : Fin 4) : w (b i) = N := by
  have a : w (b 0) = N := (h.le 0).eq_of_not_lt fun y => z ⟨e ▸ y, e ▸ (h.small y).1⟩
  fin_cases i
  exacts [a, h.t0.1 a, h.t2.2 e, e]

theorem MatrixLinearNs466.matrix_linear_eq_of_mvpoly_poly_lem_8 {m m' : Fin 4} (s : w (CoreArithmeticNs306.complex_analytic_eq_lem_4 b m 0) < w (CoreArithmeticNs306.complex_analytic_eq_lem_4 b m 1)) (s' : w (CoreArithmeticNs306.complex_analytic_eq_lem_4 b m' 0) < w (CoreArithmeticNs306.complex_analytic_eq_lem_4 b m' 1)) :
    m = m' := by
  have a := (h.complex_analytic_eq_lem_4 m).sum_eq_of_mvpoly_poly_lem s
  have a' := (h.complex_analytic_eq_lem_4 m').sum_eq_of_mvpoly_poly_lem s'
  fin_cases m <;> fin_cases m' <;>
    first | rfl | exact (lt_asymm s s').elim | exact absurd a'.2.1 a.1.ne | exact absurd a'.2.2 a.1.ne

theorem MatrixLinearNs466.core_arithmetic_eq_lem_22340 {m : Fin 4} (s : w (CoreArithmeticNs306.complex_analytic_eq_lem_4 b m 0) < w (CoreArithmeticNs306.complex_analytic_eq_lem_4 b m 1)) :
    CoreArithmeticNs306.complex_analytic_eq_lem_4 b m = if w (b 2) = w (b 3) then core_arithmetic_eq_lem_22340 w b else core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w b) := by
  have a := (h.complex_analytic_eq_lem_4 m).sum_eq_of_mvpoly_poly_lem s
  have e := a.2.1.trans a.2.2.symm
  unfold LevelSeven.core_arithmetic_eq_lem_22340
  fin_cases m
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_neg (show ¬ w (b 1) < w (b 0) from s.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_pos (show w (b 2) = w (b 3) from e), if_pos (show w (b 1) < w (b 0) from s),
      if_neg (show ¬ w (b 3) < w (b 2) from e.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_neg (show ¬ w (b 3) < w (b 2) from s.not_gt)]
    funext i; fin_cases i <;> rfl
  · rw [if_neg (show ¬ w (b 2) = w (b 3) from s.ne'), if_neg (show ¬ w (b 1) < w (b 0) from e.not_gt),
      if_pos (show w (b 3) < w (b 2) from s)]
    funext i; fin_cases i <;> rfl

omit h in
theorem core_arithmetic_le_lem_4194 (z : ¬ ∃ m, w (complex_analytic_eq_lem_4 b m 0) < w (complex_analytic_eq_lem_4 b m 1)) : core_arithmetic_eq_lem_22340 w b = b ∧ w (b 0) = w (b 1) ∧ w (b 2) = w (b 3) := by
  have a : ∀ m, w (complex_analytic_eq_lem_4 b m 1) ≤ w (complex_analytic_eq_lem_4 b m 0) := fun m => not_lt.1 fun y => z ⟨m, y⟩
  refine ⟨?_, le_antisymm (a 1) (a 0), le_antisymm (a 3) (a 2)⟩
  unfold core_arithmetic_eq_lem_22340
  rw [if_neg (show ¬ w (b 1) < w (b 0) from (a 1).not_gt), if_neg (show ¬ w (b 3) < w (b 2) from (a 3).not_gt)]
  rfl

theorem MatrixLinearNs466.abs_le_of_sum_lem {c : Fin 4 → F} (hc : c ∈ [LevelSeven.core_arithmetic_eq_lem_22340 w b, core_arithmetic_prop_lem_170 (LevelSeven.core_arithmetic_eq_lem_22340 w b)]) (n : w (c 0) ≠ w (c 1)) :
    ∃ m, w (CoreArithmeticNs306.complex_analytic_eq_lem_4 b m 0) < w (CoreArithmeticNs306.complex_analytic_eq_lem_4 b m 1) ∧ c = CoreArithmeticNs306.complex_analytic_eq_lem_4 b m := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  by_cases z : ∃ m, w (CoreArithmeticNs306.complex_analytic_eq_lem_4 b m 0) < w (CoreArithmeticNs306.complex_analytic_eq_lem_4 b m 1)
  · obtain ⟨m, s⟩ := z
    have a := (h.complex_analytic_eq_lem_4 m).sum_eq_of_mvpoly_poly_lem s
    have e := a.2.1.trans a.2.2.symm
    have r := h.core_arithmetic_eq_lem_22340 s
    refine ⟨m, s, ?_⟩
    split_ifs at r <;> rw [r] at e ⊢ <;> rcases hc with rfl | rfl
    exacts [rfl, absurd e n, absurd e n, rfl]
  · obtain ⟨a, a1, a2⟩ := core_arithmetic_le_lem_4194 z
    rw [a] at hc
    rcases hc with rfl | rfl
    exacts [absurd a1 n, absurd a2 n]
end

variable {K F : Type} [Field K] [Field F] [CharZero F] [Algebra K F] {D : Derivation K F F} {w : Valuation F Γ}
  {δ : F → F} {u b : Fin 4 → F} {κ : F} {L Θ : Γ}

theorem core_arithmetic_eq_lem_9966 (h : w 2 < 1) : w 7 = 1 ∧ w (6 / 7) = w 2 := by
  have a : w 3 = 1 := by
    rw [show (3 : F) = 1 + 2 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one]), map_one]
  have c : w 6 = w 2 := by rw [show (6 : F) = 2 * 3 by norm_num, map_mul, a, mul_one]
  have e : w 7 = 1 := by
    rw [show (7 : F) = 1 + 6 by norm_num, Valuation.map_add_eq_of_lt_left _ (by rwa [map_one, c]), map_one]
  exact ⟨e, by rw [map_div₀, e, c, div_one]⟩

omit [CharZero F] in
theorem matrix_lt_lem_42 {x y : F} (hy : y ≠ 0) (e : w x = w y) : w (x / y) = 1 := by
  rw [map_div₀, e, div_self ((Valuation.ne_zero_iff w).2 hy)]

omit [CharZero F] in
theorem abs_ne_zero_lem_118 {x y : F} (e : w x ≤ w y) : w (x / y) ≤ 1 := by
  rw [map_div₀]; exact div_le_one_of_le₀ e zero_le'

omit [CharZero F] in
theorem core_arithmetic_mem_lem_962 (s : LevelSeven.CoreArithmeticOneNs D u) (h : One D w δ u L Θ) {m : Fin 4} (z : w (complex_analytic_eq_lem_4 u m 0) < w (complex_analytic_eq_lem_4 u m 1)) :
    complex_analytic_eq_lem_4 u m ∈ [core_arithmetic_eq_lem_22340 w u, core_arithmetic_prop_lem_170 (core_arithmetic_eq_lem_22340 w u)] ∧ submoduleDef_176 D w u = polynomialRingsDef_754 D w (complex_analytic_eq_lem_4 u m) ∧ w (lam D (complex_analytic_eq_lem_4 u m)) = L ∧
      MatrixLinearNs2836 D w δ (complex_analytic_eq_lem_4 u m) Θ := by
  have r := (core_arithmetic_le_lem_5684 s h.2.1).core_arithmetic_eq_lem_22340 z
  have n : ∀ i, core_arithmetic_eq_lem_22340 w u i ≠ 0 := fun _ => s.ne _
  unfold submoduleDef_176
  split_ifs at r ⊢ <;> rw [r]
  · exact ⟨by simp, rfl, h.1, h.2.2.1⟩
  · refine ⟨by simp, rfl, ?_, h.2.2.2⟩
    rw [← h.1, ← w.map_neg, lam, lam, core_arithmetic_ne_zero_lem_718 (n 1) (n 3)]
    show w (-artinGaloisDef_26 D (core_arithmetic_eq_lem_22340 w u 3 / core_arithmetic_eq_lem_22340 w u 1)) = _
    rw [core_arithmetic_ne_zero_lem_718 (n 3) (n 1), neg_sub]

theorem convex_measure_le_lem_3740 (hb : ∀ i, b i ≠ 0) (h2 : w 2 < 1) (e0 : w (b 0) = w (b 1)) (e2 : w (b 2) = w (b 3)) (h0 : Θ ≠ 0)
    (h1 : Θ ≤ 1) (hμ : Θ ≤ w (b 1 / b 3)) (hl : w (lam D b) ≤ L) (h : w (artin_galois_exists_lem_268 D b κ) ≤ w 2 ^ 7 * Θ ^ 4 * L ^ 7) :
    w (wt b * coreArithmeticDef_1504 D b κ ^ 4) ≤ w 2 ^ 12 * Θ ^ 2 * L ^ 12 := by
  have e : w (b 0 / b 3) = w (b 1 / b 3) := by rw [map_div₀, map_div₀, e0]
  rw [artin_galois_exists_lem_268, map_mul, map_div₀ w (_ * _), map_mul, map_pow, matrix_lt_lem_42 (hb 3) e2, div_one, e, ← sq] at h
  rw [wt, coreArithmeticDef_1504, map_mul, map_mul, map_div₀ w (_ ^ 2), map_pow, map_pow, map_pow, map_mul, map_mul, map_pow,
    matrix_lt_lem_42 (hb 3) e2, matrix_lt_lem_42 (hb 1) e0, (core_arithmetic_eq_lem_9966 h2).2, one_pow, div_one, one_mul]
  exact sum_eq_lem_26 h0 h1 hμ hl h

omit [CharZero F] in
theorem matrix_linear_le_lem_2158 (hb : ∀ i, b i ≠ 0) (e : b 0 + b 1 + b 2 + b 3 = 0) (h2 : w 2 < 1) {N : Γ} (z : MatrixLinearNs466 w b N)
    (matrix_linear_le_lem_662 : w (b 0) ≤ w (b 1)) (matrix_linear_eq_lem_9940 : w (b 3) = N) (convexMeasureDef_642 : lam D b ≠ 0) (h1 : Θ ≤ 1) (h : MatrixLinearNs2836 D w δ b Θ) :
    w (artinGaloisDef_26 D (b 2 / b 3)) ≤ w (lam D b) := by
  obtain ⟨c1, -, matrix_linear_eq_lem_12938, -⟩ := h (matrix_linear_eq_lem_9940.trans z.sum_le_lem_288.symm)
  have n0 := hb 0
  have n1 := hb 1
  have convexMeasureDef_106 := hb 3
  have derivDef_58 : D (b 1 / b 3) = b 1 / b 3 * lam D b := by rw [lam, artinGaloisDef_26]; field_simp
  have dA : D (b 0 / b 1) = b 0 / b 1 * lam D b * artinGaloisDef_970 D b := by rw [artinGaloisDef_970, artinGaloisDef_26]; field_simp
  have d2 : D (b 2 / b 3) = -(lam D b * (b 1 / b 3 * (1 + b 0 / b 1 + b 0 / b 1 * artinGaloisDef_970 D b))) := by
    rw [show b 2 / b 3 = -(1 + b 1 / b 3 * (1 + b 0 / b 1)) by field_simp; linear_combination e, map_neg, map_add,
      D.map_one_eq_zero, D.leibniz, map_add, D.map_one_eq_zero, dA, derivDef_58, smul_eq_mul, smul_eq_mul]
    ring
  rw [map_mul, map_pow] at matrix_linear_eq_lem_12938
  have a := low (abs_ne_zero_lem_118 matrix_linear_le_lem_662) h2.le h1 c1 matrix_linear_eq_lem_12938 (n := 1) (by norm_num)
  rw [pow_one, ← map_mul] at a
  rw [artinGaloisDef_26, map_div₀, matrix_lt_lem_42 convexMeasureDef_106 ((z.t2.2 matrix_linear_eq_lem_9940).trans matrix_linear_eq_lem_9940.symm), div_one, d2, w.map_neg, map_mul, map_mul]
  exact drop rfl (mul_le_one' (abs_ne_zero_lem_118 (matrix_linear_eq_lem_9940 ▸ z.le 1)) (w.map_add_le (w.map_add_le w.map_one.le (abs_ne_zero_lem_118 matrix_linear_le_lem_662)) a))

theorem core_arithmetic_le_lem_3052 (hb : ∀ i, b i ≠ 0) (h2 : w 2 < 1) {N : Γ} (z : MatrixLinearNs466 w b N) (s : w (b 0) < w (b 1)) (h_eq_hyp_7516 : L ≠ 0)
    (hl : w (lam D b) = L) (h1 : Θ ≤ 1) (h : MatrixLinearNs2836 D w δ b Θ) (hk : w κ ≤ L)
    (hp : w (PolynomialRingsNs8 D b κ) ≤ w 2 ^ 12 * Θ ^ 2 * L ^ 12) : polynomialRingsDef_754 D w b ≤ w 2 ^ 4 * Θ ^ 2 := by
  obtain ⟨-, e2, matrix_linear_eq_lem_9940⟩ := z.sum_eq_of_mvpoly_poly_lem s
  obtain ⟨c1, -, matrix_linear_eq_lem_12938, -, combinatoricsGraphDef_290⟩ := h (matrix_linear_eq_lem_9940.trans z.sum_le_lem_288.symm)
  rw [if_neg (Valuation.map_add_eq_of_lt_right _ s).not_lt] at combinatoricsGraphDef_290
  have convexMeasureDef_642 : lam D b ≠ 0 := fun e => h_eq_hyp_7516 (by rw [← hl, e, map_zero])
  refine witt_subspace_prop_lem_2 (pow_ne_zero 12 h_eq_hyp_7516) ?_
  have e := core_arithmetic_lt_lem_706 (w := w) hb convexMeasureDef_642
  rw [hl, if_pos s, show MatrixLinearNs332 D b (1 / 7) = MatrixLinearNs332 D b 1 - coreArithmeticDef_1504 D b κ + 6 / 7 * lam D b * κ * (2 * matrix_linear_le_lem_2040 D b + κ) by
    simp only [MatrixLinearNs332, coreArithmeticDef_1504]; ring] at e
  rw [map_mul, map_pow] at matrix_linear_eq_lem_12938
  refine e.trans_le ((core_arithmetic_ne_zero_lem_610 w _ _ _ 4).trans (max_le (hp.trans (mul_le_mul' (mul_le_mul'
    (pow_le_pow_of_le_one zero_le' h2.le (by norm_num)) le_rfl) le_rfl)) ?_))
  rw [wt, map_mul, map_mul, map_div₀ w (_ ^ 2), map_pow, map_pow, map_pow, map_mul, map_mul, map_mul,
    matrix_lt_lem_42 (hb 3) (e2.trans matrix_linear_eq_lem_9940.symm), (core_arithmetic_eq_lem_9966 h2).2, one_pow, div_one, combinatoricsGraphDef_290, hl]
  refine coreArithmeticDef_14 hk ?_
  rw [← map_pow, ← map_mul]
  refine (core_arithmetic_ne_zero_lem_610 w _ _ _ 4).trans (max_le ?_ ?_)
  · rw [show b 0 / b 1 * (2 * matrix_linear_le_lem_2040 D b) ^ 4 = lam D b ^ 4 * (2 ^ 4 * (b 0 / b 1 * artinGaloisDef_970 D b ^ 4)) by
      rw [artinGaloisDef_970, matrix_linear_le_lem_2040]; field_simp, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hl]
    exact drop rfl (mul_le_one' (pow_le_one₀ zero_le' h2.le) (low (abs_ne_zero_lem_118 s.le) h2.le h1 c1 matrix_linear_eq_lem_12938 (by norm_num)))
  · rw [map_mul, map_pow]
    exact (drop (mul_comm _ _) (abs_ne_zero_lem_118 s.le)).trans (tensorPower hk 4)

end Arithmetic2.CoreArithmeticNs862.CoreArithmeticNs306
