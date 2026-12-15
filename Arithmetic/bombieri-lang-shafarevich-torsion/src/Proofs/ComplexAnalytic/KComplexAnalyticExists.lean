import Proofs.MatrixLinear.KArtinGaloisEq

namespace CoreArithmeticNs1168.K

open Complex Matrix Topology

theorem complex_analytic_exists_lem_106 {E A : Type} [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [CommGroup A] {S : Set E} (ho : IsOpen S) (hd : Dense S) {h : E → A} {s₀ : E} {c : A}
    (H : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S, x + y + z + w = s₀ → h x * h y * h z * h w = c) :
    ∃ (χ : E → A) (C : A), (∀ x y, χ (x + y) = χ x * χ y) ∧ ∀ w ∈ S, h w = C * χ w := by
  have matrix_linear_le_lem_2040 : ∀ s : E, IsOpen {z | s - z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d1 : ∀ s : E, Dense {z | s - z ∈ S} := fun s =>
    hd.preimage (Homeomorph.subLeft s).isOpenMap
  have polynomial_rings_le_lem_1078 : ∀ s : E, IsOpen {z | s + z ∈ S} := fun s => ho.preimage (by fun_prop)
  have d2 : ∀ s : E, Dense {z | s + z ∈ S} := fun s =>
    hd.preimage (Homeomorph.addLeft s).isOpenMap
  have e1 : ∀ s : E, ∃ z, z ∈ S ∧ s - z ∈ S := fun s =>
    (hd.inter_of_isOpen_left (d1 s) ho).nonempty
  choose w hw using e1
  let φ : E → A := fun s => h (w s) * h (s - w s)
  have core_arithmetic_le_lem_4728 : ∀ s z, z ∈ S → s - z ∈ S → h z * h (s - z) * φ (s₀ - s) = c := by
    intro s z a b
    rw [← H z a (s - z) b _ (hw (s₀ - s)).1 _ (hw (s₀ - s)).2 (by abel)]
    simp only [φ, mul_assoc]
  have core_arithmetic_le_lem_2850 : ∀ x y, x ∈ S → y ∈ S → φ (x + y) = h x * h y := by
    intro x y a b
    have p := core_arithmetic_le_lem_4728 (x + y) x a (by simpa using b)
    have q := core_arithmetic_le_lem_4728 (x + y) _ (hw _).1 (hw _).2
    rw [← q] at p
    have := mul_right_cancel p
    simp only [add_sub_cancel_left] at this
    exact this.symm
  have core_arithmetic_le_lem_3670 : ∀ s t, φ s * φ t = φ 0 * φ (s + t) := by
    intro s t
    obtain ⟨z, ⟨⟨matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩, matrix_linear_mem_lem_616⟩, polynomialRingsDef_754⟩ := (((hd.inter_of_isOpen_left (d1 s) ho).inter_of_isOpen_right
      (d1 0) (matrix_linear_le_lem_2040 0)).inter_of_isOpen_right (d2 t) (polynomial_rings_le_lem_1078 t)).nonempty
    have a := core_arithmetic_le_lem_2850 _ _ matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38
    have b := core_arithmetic_le_lem_2850 _ _ matrix_linear_mem_lem_616 polynomialRingsDef_754
    have c := core_arithmetic_le_lem_2850 _ _ matrix_linear_mem_lem_1776 matrix_linear_mem_lem_616
    have d := core_arithmetic_le_lem_2850 _ _ matrix_linear_ne_zero_lem_38 polynomialRingsDef_754
    rw [show z + (s - z) = s by abel] at a
    rw [show 0 - z + (t + z) = t by abel] at b
    rw [show z + (0 - z) = 0 by abel] at c
    rw [show s - z + (t + z) = s + t by abel] at d
    rw [a, b, c, d]
    exact mul_mul_mul_comm _ _ _ _
  refine ⟨fun s => φ s / φ 0, φ (w 0) / h (w 0), fun x y => ?_, fun x hx => ?_⟩
  · rw [div_mul_div_comm, core_arithmetic_le_lem_3670, mul_div_mul_left_eq_div]
  · rw [div_mul_div_comm, core_arithmetic_le_lem_3670, core_arithmetic_le_lem_2850 _ _ (hw 0).1 hx, mul_comm (φ 0), mul_div_mul_right_eq_div,
      mul_div_cancel_left]

theorem abs_ne_zero_of_diff_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    analytic_prop_of_diff_on_diff_lem_2 isOpen_univ hf.differentiableOn
  intro z
  by_contra hz
  apply hn
  have : f =ᶠ[𝓝 z] 0 := by
    rw [mem_closure_iff_frequently, Filter.not_frequently] at hz
    filter_upwards [hz] with y hy
    simpa using hy
  funext y
  exact ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ z)
    this (Set.mem_univ y)

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Matrix n n ℂ} {m : ℕ}

theorem complex_analytic_ne_zero_lem_32 (s t : ℂ) : ex (s + t) = ex s * ex t := by
  simp only [ex, mul_add, Complex.exp_add]

theorem complex_analytic_ne_zero_lem_34 (s : ℂ) : ex s ≠ 0 := Complex.exp_ne_zero _

theorem complex_analytic_eq_lem_160 : ex 0 = 1 := by simp [ex]

omit [DecidableEq n] in
theorem complex_analytic_eq_lem_122 (a b c : V n) : sym (a + b) c = sym a c + sym b c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem complex_analytic_eq_lem_440 (a b c : V n) : sym a (b + c) = sym a b + sym a c := by
  simp only [sym, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem complex_analytic_eq_lem_472 (r : ℝ) (a b : V n) : sym (r • a) b = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem complex_analytic_eq_lem_562 (r : ℝ) (a b : V n) : sym a (r • b) = r * sym a b := by
  simp only [sym, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem complex_analytic_eq_zero_lem_68 (a b : V n) : sym a b = - sym b a := by
  simp only [sym]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem complex_analytic_eq_zero_lem_28 (a : V n) : sym a 0 = 0 := by simp [sym]

theorem complex_analytic_eq_lem_502 (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem complex_analytic_eq_lem_492 (h : MatrixLinearNs1282 Ω) (l : (n → ℤ) × (n → ℤ)) (y : V n) :
    CoreArithmeticNs1748 Ω (y + polynomial_rings_ne_zero_of_matrix_abs_lem l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * ex (-(sym (polynomial_rings_ne_zero_of_matrix_abs_lem l) y : ℝ)) * CoreArithmeticNs1748 Ω y := by
  have := congrFun (h.complex_analytic_eq_lem_544 l) y
  simp only [mvpoly_poly_eq_lem_4, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← complex_analytic_ne_zero_lem_32]
  simp [complex_analytic_eq_lem_160]

theorem complex_analytic_eq_lem_610 (h : MatrixLinearNs1282 Ω) {a b c d : V n} (hs : a + b + c + d = 0) :
    ComplexAnalyticNs154 Ω 1 fun x => CoreArithmeticNs1748 Ω ((1 / 2 : ℝ) • x + a) * CoreArithmeticNs1748 Ω ((1 / 2 : ℝ) • x + b) *
      CoreArithmeticNs1748 Ω ((1 / 2 : ℝ) • x + c) * CoreArithmeticNs1748 Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.polynomial_rings_prop_lem_1754
  have := ComplexAnalyticNs154.sum_prod_mem_of_mvpoly_poly_lem (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ => h) (l := fun _ => 1)
    (G := fun i => mvpoly_poly_eq_lem_4 1 (![a, b, c, d] i) (CoreArithmeticNs1748 Ω)) (fun i => h.artin_galois_prop_lem_1672.mvpoly_poly_eq_lem_4 h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, complex_analytic_eq_lem_472,
        complex_analytic_eq_lem_562, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, mvpoly_poly_eq_lem_4, LinearMap.smul_apply, LinearMap.id_apply, ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : ex (sym a y) * ex (sym b y) * ex (sym c y) * ex (sym d y) = 1 := by
    rw [← complex_analytic_ne_zero_lem_32, ← complex_analytic_ne_zero_lem_32, ← complex_analytic_ne_zero_lem_32, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← complex_analytic_eq_lem_122, ← complex_analytic_eq_lem_122, ← complex_analytic_eq_lem_122, hs, complex_analytic_eq_zero_lem_68,
      complex_analytic_eq_zero_lem_28]
    simp [complex_analytic_eq_lem_160]
  linear_combination (-(CoreArithmeticNs1748 Ω (y + a) * CoreArithmeticNs1748 Ω (y + b) * CoreArithmeticNs1748 Ω (y + c) * CoreArithmeticNs1748 Ω (y + d))) * e

theorem sum_eq_lem_1466 (h : MatrixLinearNs1282 Ω) (hm : Even m) (h0 : m ≠ 0) {a b c d : V n} (hs : a + b + c + d = 0) :
    ∃ e : MatrixLinearNs1568 n m → ℂ, ∀ x : V n, ∑ i, e i * suppCoeffDef m Ω x i =
      CoreArithmeticNs1748 Ω ((m / 2 : ℝ) • x + a) * CoreArithmeticNs1748 Ω ((m / 2 : ℝ) • x + b) *
      CoreArithmeticNs1748 Ω ((m / 2 : ℝ) • x + c) * CoreArithmeticNs1748 Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ := h.submodule_abs_le_of_matrix_lem hm h0 (complex_analytic_eq_lem_610 h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l) =
        (1 / 2 : ℝ) • x + polynomial_rings_ne_zero_of_matrix_abs_lem ((k : ℤ) • l) := by
      ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l = (2 : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem ((k : ℤ) • l) := by
      ext i <;> simp [polynomial_rings_ne_zero_of_matrix_abs_lem] <;> ring
    simp only [mvpoly_poly_eq_lem_4, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have matrix_linear_eq_lem_9940 : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at matrix_linear_eq_lem_9940
    subst matrix_linear_eq_lem_9940
    simp only [add_right_comm y (polynomial_rings_ne_zero_of_matrix_abs_lem l'), complex_analytic_eq_lem_492 h]
    have s := complex_analytic_eq_lem_502 (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : ex ((1 : ℝ) * sym ((2 : ℝ) • polynomial_rings_ne_zero_of_matrix_abs_lem l') ((2 : ℝ) • y)) * ex (-(sym (polynomial_rings_ne_zero_of_matrix_abs_lem l') (y + a) : ℝ)) *
        ex (-(sym (polynomial_rings_ne_zero_of_matrix_abs_lem l') (y + b) : ℝ)) * ex (-(sym (polynomial_rings_ne_zero_of_matrix_abs_lem l') (y + c) : ℝ)) *
        ex (-(sym (polynomial_rings_ne_zero_of_matrix_abs_lem l') (y + d) : ℝ)) = 1 := by
      have z : sym (polynomial_rings_ne_zero_of_matrix_abs_lem l') a + sym (polynomial_rings_ne_zero_of_matrix_abs_lem l') b + sym (polynomial_rings_ne_zero_of_matrix_abs_lem l') c + sym (polynomial_rings_ne_zero_of_matrix_abs_lem l') d = 0 := by
        rw [← complex_analytic_eq_lem_440, ← complex_analytic_eq_lem_440, ← complex_analytic_eq_lem_440, hs, complex_analytic_eq_zero_lem_28]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← complex_analytic_ne_zero_lem_32, ← complex_analytic_ne_zero_lem_32, ← complex_analytic_ne_zero_lem_32, ← complex_analytic_ne_zero_lem_32, ← complex_analytic_eq_lem_160]
      congr 1
      simp only [complex_analytic_eq_lem_440, complex_analytic_eq_lem_472, complex_analytic_eq_lem_562]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (CoreArithmeticNs1748 Ω (y + a) * CoreArithmeticNs1748 Ω (y + b) * CoreArithmeticNs1748 Ω (y + c) * CoreArithmeticNs1748 Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end CoreArithmeticNs1168.K
