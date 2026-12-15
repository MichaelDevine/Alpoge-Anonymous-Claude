import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
import Proofs.CoreArithmetic.TorusFourierNs22CoreArithmeticEq

section

open ExplicitBounds.ConvexMeasureNs1662
namespace ExplicitBounds.TorusFourierNs22

open Complex Matrix Topology

theorem complex_analytic_exists_lem_78 {E A : Type} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E]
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

theorem abs_ne_zero_of_diff_lem_2 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {f : E → ℂ} (hf : Differentiable ℂ f) (hn : f ≠ 0) : Dense {z | f z ≠ 0} := by
  have ha : AnalyticOnNhd ℂ f Set.univ :=
    analytic_prop_of_diff_on_diff_lem isOpen_univ hf.differentiableOn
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

omit [DecidableEq n] in
theorem complex_analytic_eq_lem_794 (a b c : MatrixStruct42 n) :
    wittSubspaceDef_82 (a + b) c = wittSubspaceDef_82 a c + wittSubspaceDef_82 b c := by
  simp only [wittSubspaceDef_82, Prod.fst_add, Prod.snd_add, add_dotProduct]; ring

omit [DecidableEq n] in
theorem complex_analytic_eq_lem_120 (a b c : MatrixStruct42 n) :
    wittSubspaceDef_82 a (b + c) = wittSubspaceDef_82 a b + wittSubspaceDef_82 a c := by
  simp only [wittSubspaceDef_82, Prod.fst_add, Prod.snd_add, dotProduct_add]; ring

omit [DecidableEq n] in
theorem complex_analytic_eq_lem_86 (r : ℝ) (a b : MatrixStruct42 n) :
    wittSubspaceDef_82 (r • a) b = r * wittSubspaceDef_82 a b := by
  simp only [wittSubspaceDef_82, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem complex_analytic_eq_lem_856 (r : ℝ) (a b : MatrixStruct42 n) :
    wittSubspaceDef_82 a (r • b) = r * wittSubspaceDef_82 a b := by
  simp only [wittSubspaceDef_82, Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring

omit [DecidableEq n] in
theorem complex_analytic_eq_lem_500 (a b : MatrixStruct42 n) :
    wittSubspaceDef_82 a b = - wittSubspaceDef_82 b a := by
  simp only [wittSubspaceDef_82]; rw [dotProduct_comm a.1, dotProduct_comm a.2]; ring

omit [DecidableEq n] in
theorem complex_analytic_eq_zero_lem_40 (a : MatrixStruct42 n) : wittSubspaceDef_82 a 0 = 0 := by simp [wittSubspaceDef_82]

theorem complex_analytic_eq_lem_988 (k : ℤ) : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
  rw [← mul_zpow]; simp

theorem complex_analytic_eq_lem_534 (h : ComplexAnalyticNs12 Ω) (l : (n → ℤ) × (n →
    ℤ)) (y : MatrixStruct42 n) :
    matrixDef_518 Ω (y + wittSubspaceDef_170 l) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) * wittSubspaceDef_304
      (-(wittSubspaceDef_82 (wittSubspaceDef_170 l) y : ℝ)) * matrixDef_518 Ω y := by
  have := congrFun (h.complex_analytic_eq_lem_76 l) y
  simp only [complex_analytic_prop_lem_48, Pi.smul_apply, smul_eq_mul, ofReal_one, one_mul] at this
  rw [mul_right_comm, ← this, mul_right_comm, ← matrix_linear_eq_lem_13108]
  simp [matrix_linear_ne_zero_lem_794]

theorem complex_analytic_eq_lem_34 (h : ComplexAnalyticNs12 Ω) {a b c d : MatrixStruct42 n}
    (hs : a + b + c + d = 0) :
    ComplexAnalyticNs112 Ω 1 fun x => matrixDef_518 Ω ((1 / 2 : ℝ) • x + a) * matrixDef_518 Ω
      ((1 / 2 : ℝ) • x + b) *
      matrixDef_518 Ω ((1 / 2 : ℝ) • x + c) * matrixDef_518 Ω ((1 / 2 : ℝ) • x + d) := by
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  have := ComplexAnalyticNs112.sum_prod_mem_of_mvpoly_poly_lem (k := 1) h (α := Fin 4) (W := fun _ => Ω) (fun _ =>
    h) (l := fun _ => 1)
    (G := fun i => complex_analytic_prop_lem_48 1 (![a, b, c, d] i) (matrixDef_518 Ω)) (fun i =>
      h.complex_analytic_prop_lem_72.complex_analytic_prop_lem_48 h _)
    (fun _ => (1 / 2 : ℝ) • LinearMap.id) (fun _ => (1 / 2 : ℂ) • (1 : Matrix n n ℂ))
    (fun _ x => by
      rw [← hP, Matrix.smul_mulVec, Matrix.one_mulVec]
      simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      funext i
      simp)
    (fun x y => by
      simp only [LinearMap.smul_apply, LinearMap.id_apply, complex_analytic_eq_lem_86,
        complex_analytic_eq_lem_856, Fin.sum_univ_four]
      ring)
  convert this using 2 with x
  simp only [Fin.prod_univ_four, complex_analytic_prop_lem_48, LinearMap.smul_apply, LinearMap.id_apply,
    ofReal_one, one_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set y := (1 / 2 : ℝ) • x
  have e : wittSubspaceDef_304 (wittSubspaceDef_82 a y) * wittSubspaceDef_304 (wittSubspaceDef_82 b y) * wittSubspaceDef_304
    (wittSubspaceDef_82 c y) * wittSubspaceDef_304 (wittSubspaceDef_82 d y) = 1 := by
    rw [← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← ofReal_add, ← ofReal_add, ← ofReal_add,
      ← complex_analytic_eq_lem_794, ← complex_analytic_eq_lem_794, ← complex_analytic_eq_lem_794, hs, complex_analytic_eq_lem_500,
      complex_analytic_eq_zero_lem_40]
    simp [matrix_linear_ne_zero_lem_794]
  linear_combination (-(matrixDef_518 Ω (y + a) * matrixDef_518 Ω (y + b) * matrixDef_518 Ω
    (y + c) * matrixDef_518 Ω (y + d))) * e

theorem sum_eq_lem_1008 (h : ComplexAnalyticNs12 Ω) (hm : Even m) (h0 : m ≠ 0)
    {a b c d : MatrixStruct42 n} (hs : a + b + c + d = 0) :
    ∃ e : CoreArithmeticStruct10 n m → ℂ, ∀ x : MatrixStruct42 n, ∑ i, e i * combinatoricsGraphDef_348 m Ω x i =
      matrixDef_518 Ω ((m / 2 : ℝ) • x + a) * matrixDef_518 Ω ((m / 2 : ℝ) • x + b) *
      matrixDef_518 Ω ((m / 2 : ℝ) • x + c) * matrixDef_518 Ω ((m / 2 : ℝ) • x + d) := by
  obtain ⟨e, he⟩ :=
    h.sum_eq_lem_942 hm h0 (complex_analytic_eq_lem_34 h hs) (fun l => by
    obtain ⟨k, rfl⟩ := hm
    funext x
    have e1 : (1 / 2 : ℝ) • (x + ((k + k : ℕ) : ℝ) • wittSubspaceDef_170 l) =
        (1 / 2 : ℝ) • x + wittSubspaceDef_170 ((k : ℤ) • l) := by
      ext i <;> simp [wittSubspaceDef_170] <;> ring
    have e2 : ((k + k : ℕ) : ℝ) • wittSubspaceDef_170 l = (2 : ℝ) • wittSubspaceDef_170 ((k : ℤ) • l) := by
      ext i <;> simp [wittSubspaceDef_170] <;> ring
    simp only [complex_analytic_prop_lem_48, e1]
    rw [e2]
    generalize (k : ℤ) • l = l'
    have matrix_linear_eq_lem_9940 : x = (2 : ℝ) • (1 / 2 : ℝ) • x := by rw [smul_smul]; simp
    generalize (1 / 2 : ℝ) • x = y at matrix_linear_eq_lem_9940
    subst matrix_linear_eq_lem_9940
    simp only [add_right_comm y (wittSubspaceDef_170 l'), complex_analytic_eq_lem_534 h]
    have s := complex_analytic_eq_lem_988 (l'.1 ⬝ᵥ l'.2)
    generalize (-1 : ℂ) ^ (l'.1 ⬝ᵥ l'.2) = ε at s
    have e : wittSubspaceDef_304 ((1 : ℝ) * wittSubspaceDef_82 ((2 : ℝ) • wittSubspaceDef_170 l') ((2 : ℝ) • y)) * wittSubspaceDef_304
      (-(wittSubspaceDef_82 (wittSubspaceDef_170 l') (y + a) : ℝ)) *
        wittSubspaceDef_304 (-(wittSubspaceDef_82 (wittSubspaceDef_170 l') (y + b) : ℝ)) * wittSubspaceDef_304
          (-(wittSubspaceDef_82 (wittSubspaceDef_170 l') (y + c) : ℝ)) *
        wittSubspaceDef_304 (-(wittSubspaceDef_82 (wittSubspaceDef_170 l') (y + d) : ℝ)) = 1 := by
      have z : wittSubspaceDef_82 (wittSubspaceDef_170 l') a + wittSubspaceDef_82
        (wittSubspaceDef_170 l') b + wittSubspaceDef_82 (wittSubspaceDef_170 l') c + wittSubspaceDef_82
        (wittSubspaceDef_170 l') d = 0 := by
        rw [← complex_analytic_eq_lem_120, ← complex_analytic_eq_lem_120, ← complex_analytic_eq_lem_120, hs,
          complex_analytic_eq_zero_lem_40]
      have z' := congrArg (fun r : ℝ => (r : ℂ)) z
      rw [← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← matrix_linear_ne_zero_lem_794]
      congr 1
      simp only [complex_analytic_eq_lem_120, complex_analytic_eq_lem_86, complex_analytic_eq_lem_856]
      push_cast at z' ⊢
      linear_combination -z'
    have s2 : ε * ε * ε * ε = 1 := by rw [s, one_mul, s]
    linear_combination (matrixDef_518 Ω (y + a) * matrixDef_518 Ω (y + b) * matrixDef_518 Ω
      (y + c) * matrixDef_518 Ω (y + d)) *
      (ε * ε * ε * ε * e + s2))
  refine ⟨e, fun x => ?_⟩
  have := congrFun he ((m : ℝ) • x)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, smul_smul] at this
  rw [show (m / 2 : ℝ) = 1 / 2 * m by ring, this]
  rfl

end ExplicitBounds.TorusFourierNs22

end

section

open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22

open Complex ComplexConjugate NumberField
variable {σ σ' : RingAut ℂ} {τ τ' : ℂ} {κ N M M₀ L : ℕ} {F G W : ℂ → ℂ} {e : artinGaloisDef_782 →+* ℂ}

open Matrix in
theorem complex_analytic_prop_of_matrix_lem {n : Type} [Fintype n] [DecidableEq n]
    {Ω Ω' : Matrix n n ℂ} {m : ℕ} [NeZero m]
    {F F' : MatrixStruct42 n → ℂ} (h : ComplexAnalyticNs12 Ω) (h' : ComplexAnalyticNs12 Ω') (hm : Even m)
      (hF : ComplexAnalyticNs112 Ω 1 F) (hF' : ComplexAnalyticNs112 Ω' 1 F')
    (hn : F ≠ 0) (hl : ∀ l, complex_analytic_prop_lem_48 1 ((m : ℝ) • wittSubspaceDef_170 l) F = F) (hl' : ∀ l,
      complex_analytic_prop_lem_48 1 ((m : ℝ) • wittSubspaceDef_170 l) F' = F')
    (T : MatrixStruct42 n →ₗ[ℝ] MatrixStruct42 n) (Λ : AddSubgroup (MatrixStruct42 n)) {c : ℂ}
    (h₁ : ∀ l, ∃ l', T (wittSubspaceDef_170 l) = wittSubspaceDef_170 (l + (2 : ℤ) • l'))
    (h₂ : ∀ l l', T (wittSubspaceDef_170 l) = (m : ℝ) • wittSubspaceDef_170 l' → ∃ l'',
      wittSubspaceDef_170 l = (m : ℝ) • wittSubspaceDef_170 l'')
    (h₃ : ∀ a ∈ Λ, σ (F a) = c * F' (T a))
    (h₄ : ∀ a ∈ Λ, ∀ b ∈ Λ, σ (wittSubspaceDef_304 (wittSubspaceDef_82 a b)) = wittSubspaceDef_304 (wittSubspaceDef_82 (T a) (T b)))
    (h₅ : ∀ l, wittSubspaceDef_170 l ∈ Λ) (h₆ : ∀ b : CoreArithmeticStruct10 n m, matrixDef_680 b ∈ Λ) :
    ∃ d : ℂ, ∀ a ∈ Λ, σ (matrixDef_518 Ω a) = d * matrixDef_518 Ω' (T a) := by
  have k : (Fintype.card (CoreArithmeticStruct10 n m) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    ((card_eq_of_sum_lem_8 (m := m) (F := F)).trans_ne (smul_ne_zero k hn))
  obtain ⟨c₀, hc⟩ := core_arithmetic_eq_lem_20392 h hm hF hl b
  have c0 : c₀ ≠ 0 := by
    rintro rfl
    exact hb (by rw [hc, zero_smul])
  choose U hU using h₁
  obtain ⟨u, hu⟩ := core_arithmetic_exists_lem_294 b
  have hu' : (m : ℝ) • T (matrixDef_680 b) = wittSubspaceDef_170 (u + (2 : ℤ) • U u) := by
    rw [← map_smul, hu, hU]
  obtain ⟨c₁, hc'⟩ := core_arithmetic_eq_lem_19258 h' hm hF' hl' hu'
  choose r hr using fun c : CoreArithmeticStruct10 n m => core_arithmetic_exists_lem_252 (m := m)
    (coreArithmeticDef_2590 c + (2 : ℤ) • U (coreArithmeticDef_2590 c))
  choose w hw using fun c => hr c 0
  simp only [show coreArithmeticDef_2590 (0 : CoreArithmeticStruct10 n m) = 0 from rfl, zero_add] at hw
  have inj : Function.Injective r := fun c c' e => by
    obtain ⟨l, hl⟩ := h₂ (coreArithmeticDef_2590 c + (-1 : ℤ) • coreArithmeticDef_2590 c') (w c + (-1 : ℤ) • w c') (by
      rw [core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986, map_add, map_smul, hU, hU, hw, hw, e]
      simp only [core_arithmetic_lt_lem_298, core_arithmetic_eq_zero_lem_986]
      push_cast
      module)
    rw [← Int.cast_natCast, ← core_arithmetic_eq_zero_lem_986] at hl
    exact core_arithmetic_eq_lem_24292 (l := l) (by rw [← inj_eq_lem_108 hl]; simp)
  have key : ∀ a ∈ Λ, σ c₀ * σ (matrixDef_518 Ω a) = c * c₁ * matrixDef_518 Ω' (T a) := fun a ha => by
    have y := sub_mem ha (h₆ b)
    have e := congrArg σ (congrFun hc (a - matrixDef_680 b))
    have e' := congrFun hc' (T (a - matrixDef_680 b))
    rw [coreArithmeticDef_1606, ← (Finite.injective_iff_bijective.1 inj).sum_comp
      fun c => wittSubspaceDef_304 (-2 * wittSubspaceDef_82 (T (matrixDef_680 b))
        (wittSubspaceDef_170 (coreArithmeticDef_2590 c))) • coreArithmeticDef_124 (coreArithmeticDef_2590 c) F'] at e'
    rw [Finset.sum_congr rfl fun c _ =>
      (core_arithmetic_eq_lem_22390 hm hl' hu' (coreArithmeticDef_2590 (r c)) (w c)).symm] at e'
    simp only [← hw] at e'
    simp only [IsSubmoduleIffPred22, coreArithmeticDef_124, complex_analytic_prop_lem_48, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, sub_add_cancel, map_sum,
      map_mul, ← hU, ← map_add, ofReal_one, one_mul] at e e'
    rw [h₄ _ (h₆ b) _ y] at e
    refine mul_left_cancel₀ (matrix_linear_ne_zero_lem_250 (wittSubspaceDef_82 (T (matrixDef_680 b))
      (T (a - matrixDef_680 b)))) ?_
    rw [mul_left_comm, ← e, mul_left_comm, mul_assoc, ← e', Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    have a1 := h₄ _ (neg_mem (add_mem (h₆ b) (h₆ b))) _ (h₅ (coreArithmeticDef_2590 l))
    rw [map_neg, map_add, core_arithmetic_eq_lem_17940, core_arithmetic_eq_lem_17940, core_arithmetic_eq_lem_16490,
      core_arithmetic_eq_lem_16490, ← two_mul,
      ← two_mul] at a1
    push_cast at a1
    rw [neg_mul, neg_mul, a1, h₄ _ (h₅ _) _ y, h₃ _ (add_mem y (h₅ _)), core_arithmetic_eq_lem_17550,
      map_zpow₀, map_neg,
      map_one, ← core_arithmetic_eq_lem_17550,
        core_arithmetic_eq_lem_5658 (s := ((coreArithmeticDef_2590 l + (2 : ℤ) • U (coreArithmeticDef_2590 l)).1 ⬝ᵥ
        (coreArithmeticDef_2590 l + (2 : ℤ) • U (coreArithmeticDef_2590 l)).2 :
          ℤ)) (t := ((coreArithmeticDef_2590 l).1 ⬝ᵥ (coreArithmeticDef_2590 l).2 : ℤ))
        ((coreArithmeticDef_2590 l).1 ⬝ᵥ (U (coreArithmeticDef_2590 l)).2 + (U (coreArithmeticDef_2590 l)).1 ⬝ᵥ
          (coreArithmeticDef_2590 l).2 + 2 * ((U (coreArithmeticDef_2590 l)).1 ⬝ᵥ (U (coreArithmeticDef_2590 l)).2)) (by
      simp only [Prod.fst_add, Prod.snd_add, add_dotProduct, dotProduct_add, Prod.smul_fst,
        Prod.smul_snd, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      push_cast
      ring)]
    ring
  exact ⟨(σ c₀)⁻¹ * (c * c₁), fun a ha => by
    rw [mul_assoc, ← key a ha, inv_mul_cancel_left₀ ((map_ne_zero σ).2 c0)]⟩

end ExplicitBounds.TorusFourierNs22

end
