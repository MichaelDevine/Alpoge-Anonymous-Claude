import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Proofs.ArtinGalois.PlaceUltraNormLe822
import Proofs.ConvexMeasure.ConvexMeasureNs1662DiffDiffOn
import Proofs.MatrixLinear.TorusFourierNs22MatrixLinearEq

namespace ExplicitBounds.TorusFourierNs22

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r m : ℕ} {e : ℚ →
    k} {θ : WittSubspaceStruct296 n → k}
  {a b c l : WittSubspaceStruct296 n}

omit [Fintype n] [DecidableEq n] in
theorem complex_analytic_eq_lem_222 : a ∈ submoduleMatrixPrimeDef n ↔ (∀ i, ∃ z : ℤ, a.1 i = z) ∧
    ∀ i, ∃ z : ℤ, a.2 i = z := by
  simp [submoduleMatrixPrimeDef, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    eq_comm]

omit [DecidableEq n] in
theorem complex_analytic_eq_lem_446 {u v : n → ℚ} (hu : ∀ i, ∃ z : ℤ, u i = z) (core_arithmetic_eq_lem_15176 : ∀ i, ∃ z : ℤ,
    v i = z) :
    ∃ z : ℤ, u ⬝ᵥ v = z := by
  choose s hs using hu
  choose t ht using core_arithmetic_eq_lem_15176
  exact ⟨∑ i, s i * t i, by simp [dotProduct, hs, ht]⟩

omit [DecidableEq n] in
theorem complex_analytic_eq_lem_670 (ha : a ∈ submoduleMatrixPrimeDef n) (hb : b ∈ submoduleMatrixPrimeDef n) :
    ∃ z : ℤ, wittSubspaceDef_194 a b = z := by
  obtain ⟨s, hs⟩ :=
    complex_analytic_eq_lem_446 (complex_analytic_eq_lem_222.1 ha).1
    (complex_analytic_eq_lem_222.1 hb).2
  obtain ⟨t, ht⟩ :=
    complex_analytic_eq_lem_446 (complex_analytic_eq_lem_222.1 ha).2
    (complex_analytic_eq_lem_222.1 hb).1
  exact ⟨s - t, by rw [wittSubspaceDef_194, hs, ht, Int.cast_sub]⟩

omit [Fintype n] [DecidableEq n] in
theorem complex_analytic_mem_lem_52 {M N : ℕ} (h : M ∣ N) (ha : M • a ∈ submoduleMatrixPrimeDef n) :
    N • a ∈ submoduleMatrixPrimeDef n := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem complex_analytic_mem_lem_92 (hm : m ≠ 0) (h : m • c ∈ submoduleMatrixPrimeDef n) :
    ∃ b : CoreArithmeticStruct10 n m, c - wittSubspaceDef_624 b ∈ submoduleMatrixPrimeDef n := by
  have m0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hm
  have : ∀ x : ℚ, (∃ z : ℤ, m • x = z) → ∃ y : Fin m, ∃ z : ℤ, x - y / m = z := by
    rintro x ⟨z, hz⟩
    obtain ⟨y, hy⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg z (Int.natCast_ne_zero.2 hm))
    have := Int.emod_lt_of_pos z (Int.natCast_pos.2 (Nat.pos_of_ne_zero hm))
    refine ⟨⟨y, by omega⟩, z / m, ?_⟩
    have e := Int.emod_add_mul_ediv z m
    rw [hy] at e
    have e' : (y : ℚ) + m * (z / m : ℤ) = z := by exact_mod_cast e
    rw [nsmul_eq_mul] at hz
    field_simp
    linear_combination hz - e'
  choose s hs using fun i => this _ ((complex_analytic_eq_lem_222.1 h).1 i)
  choose t ht using fun i => this _ ((complex_analytic_eq_lem_222.1 h).2 i)
  exact ⟨(s, t), complex_analytic_eq_lem_222.2 ⟨hs, ht⟩⟩

theorem complex_analytic_ne_zero_lem_28 (h : ArtinGaloisNs1016 r e θ) (z : ℤ) (s : ℚ) :
    e (z * s) = e s ^ z ∧ e s ≠ 0 := by
  have e0 : e 0 = 1 := by
    have := h.add 1 0
    rw [add_zero, h.one] at this
    linear_combination this
  let ε : Multiplicative ℚ →* k := ⟨⟨fun x => e x.toAdd, e0⟩, fun x y => h.add _ _⟩
  exact ⟨by simpa [ε] using map_zpow ε (.ofAdd s) z,
    left_ne_zero_of_mul_eq_one ((h.add s (-s)).symm.trans (by rw [add_neg_cancel, e0]))⟩

end ExplicitBounds.TorusFourierNs22

section

open ExplicitBounds.PolynomialRingsNs24
namespace ExplicitBounds.TorusFourierNs22

open Complex Polynomial Matrix

theorem norm_eq_of_prime_lem_6 {q : ℕ} [Fact q.Prime] (ε : artinGaloisDef_782 →+* PadicAlgCl q)
    (K : artinGaloisDef_1604) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K artinGaloisDef_782)
  obtain ⟨π, hπ⟩ := (Place.primeSpectrumIdealDef_10 j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((Place.primeSpectrumIdealDef_10 j).valuation K w), ?_⟩⟩
  · rw [← Place.val_norm_iff_lem_10, map_inv₀, hπ, ← WithZero.exp_neg,
      ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact Place.val_norm_eq_lem_2 j hπ hw

section
variable {n : Type}

theorem complex_analytic_eq_lem_902 {a : WittSubspaceStruct296 n} :
    a ∈ submoduleMatrixPrimeDef n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem inj_eq_lem_38 : Function.Injective (wittSubspaceDef_998 : WittSubspaceStruct296 n → MatrixStruct42 n) :=
  fun _a _b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem complex_analytic_iff_lem_10 {a : WittSubspaceStruct296 n} :
    a ∈ submoduleMatrixPrimeDef n ↔ ∃ l, wittSubspaceDef_998 a = wittSubspaceDef_170 l :=
  complex_analytic_eq_lem_902.trans (exists_congr fun l => by
    rw [← inj_eq_lem_38.eq_iff]
    exact Eq.congr_right (by ext <;> simp [wittSubspaceDef_998, wittSubspaceDef_170]))

theorem complex_analytic_exists_lem_112 {x : MatrixStruct42 n} (h : IsMatrixExistsPred50 x) :
    ∃ a, wittSubspaceDef_998 a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [wittSubspaceDef_998, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [wittSubspaceDef_998, ← this, m0]

variable [Fintype n]

theorem complex_analytic_ne_zero_lem_14 (a : WittSubspaceStruct296 n) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ submoduleMatrixPrimeDef n := by
  classical
  have key : ∀ (x : ℚ) (m : ℕ), x.den ∣ m → m • x ∈ AddSubgroup.zmultiples (1 : ℚ) := by
    rintro x _ ⟨c, rfl⟩
    refine ⟨c * x.num, ?_⟩
    simp only [zsmul_eq_mul, nsmul_eq_mul, mul_one]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring
  refine ⟨(∏ i, (a.1 i).den) * ∏ i, (a.2 i).den, by positivity, fun i _ => key _ _ ?_,
    fun i _ => key _ _ ?_⟩
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_right _
  · exact (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)).mul_left _

theorem complex_analytic_eq_lem_374 {a b : WittSubspaceStruct296 n} (ha : a ∈ submoduleMatrixPrimeDef n)
    (hb : b ∈ submoduleMatrixPrimeDef n) :
    ∃ s t : ℤ, wittSubspaceDef_194 a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := complex_analytic_eq_lem_902.1 ha
  obtain ⟨y, rfl⟩ := complex_analytic_eq_lem_902.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by
    simp [wittSubspaceDef_194, dotProduct], by simp [dotProduct]⟩

end

end ExplicitBounds.TorusFourierNs22

end

section

section

open ExplicitBounds.ConvexMeasureNs1662
namespace ExplicitBounds.TorusFourierNs22

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : MatrixStruct42 n → ℂ}

theorem analytic_eq_of_diff_on_diff_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (h_step_hyp_61992 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, ComplexAnalyticNs12 (Ω u)) :
      AnalyticOnNhd ℂ (fun u => matrixSumMatrixDef_28 (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold matrixSumMatrixDef_28
  refine analytic_sum_eq_of_diff_on_diff_lem_2 hU (fun l => ?_) fun u hu => ?_
  · refine diff_eq_lem_22.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (h_step_hyp_61992 i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := abs_sum_le_of_matrix_lem_2 (h u hu).2
    have hn := hU.mem_nhds hu
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |(Ω x i j).im - ((Ω u).map im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((continuous_im.continuousAt).comp ((h_step_hyp_61992 i j).continuousOn.continuousAt hn)).tendsto
        (c / 2) (by positivity)
      filter_upwards [this] with x hx
      exact le_of_lt (by simpa [Real.dist_eq] using hx)
    have h2 : ∀ᶠ x in nhds u, ∀ i, |(z x i).im| ≤ ‖z u‖ + 1 := by
      have := Metric.tendsto_nhds.1 (hz.continuousOn.continuousAt hn).tendsto 1 one_pos
      filter_upwards [this] with x hx i
      rw [dist_eq_norm] at hx
      have h3 := norm_le_norm_add_norm_sub' (z x) (z u)
      have h4 := norm_le_pi_norm (z x) i
      have h5 := abs_im_le_norm (z x i)
      linarith
    refine ⟨fun l => Real.exp (Real.pi * ((2 * (‖z u‖ + 1) + 1) ^ 2 / (4 * (c / 2)))) *
      Real.exp (-∑ i, |(l i : ℝ)|), exp_abs_sum_eq_lem_6.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact norm_prod_le_of_mvpoly_poly_lem (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem analytic_eq_of_diff_on_diff_lem_4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (h_step_hyp_61992 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, ComplexAnalyticNs12 (Ω u)) (m : ℕ) :
      AnalyticOnNhd ℂ (fun u => matrixDef_642 m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => matrixDef_640 (Ω u) (matrixDef_680 b) i) U := by
    intro i
    simp only [matrixDef_640, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (h_step_hyp_61992 i j).mul_const _).add_const _
  unfold matrixDef_642
  refine AnalyticOnNhd.mul (analytic_prop_of_diff_on_diff_lem hU ?_)
    (analytic_eq_of_diff_on_diff_lem hU h_step_hyp_61992 ?_ h)
  · refine diff_eq_lem_22.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem ComplexAnalyticNs12.complex_analytic_eq_lem_676 (h : ComplexAnalyticNs12 Ω) :
    ∃ P : MatrixStruct42 n ≃L[ℝ] (n → ℂ), ⇑P = matrixDef_640 Ω := by
  let L : MatrixStruct42 n →ₗ[ℝ] (n → ℂ) :=
    { toFun := matrixDef_640 Ω
      map_add' := matrix_linear_eq_lem_7166
      map_smul' := fun c a => by
        rw [matrix_linear_eq_lem_10492]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : matrixDef_640 Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← matrix_linear_eq_lem_6370]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [matrixDef_640, matrixDef_856] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [matrixDef_640, h2, matrixDef_856, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (MatrixStruct42 n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem complex_analytic_eq_lem_106 (k : ℝ) (a b : MatrixStruct42 n) (F : MatrixStruct42 n → ℂ) :
    complex_analytic_prop_lem_48 k a (complex_analytic_prop_lem_48 k b F) = wittSubspaceDef_304 (k * wittSubspaceDef_82 b a) • complex_analytic_prop_lem_48 k
      (a + b) F := by
  funext x
  simp only [complex_analytic_prop_lem_48, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, matrix_linear_eq_lem_12140,
    matrix_linear_eq_lem_11398, add_assoc x]
  congr 2
  push_cast; ring

theorem ComplexAnalyticNs112.complex_analytic_prop_lem_48 (h : ComplexAnalyticNs12 Ω) (hF : ComplexAnalyticNs112 Ω k F)
    (b : MatrixStruct42 n) : ComplexAnalyticNs112 Ω k (TorusFourierNs22.complex_analytic_prop_lem_48 k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z =>
    wittSubspaceDef_304 (k * (2 * (matrixDef_856 b.1 ⬝ᵥ z) + matrixDef_856 b.1 ⬝ᵥ matrixDef_640 Ω b)) * f
      (z + matrixDef_640 Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (diff_eq_lem_22.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [TorusFourierNs22.complex_analytic_prop_lem_48]
    rw [e, matrix_linear_eq_lem_7166, ← mul_assoc, ← mul_assoc, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108]
    congr 2
    rw [Prod.fst_add, matrix_linear_eq_lem_12696, add_dotProduct, dotProduct_add, dotProduct_add,
      matrix_linear_eq_lem_1098 h.1 a b, matrix_linear_eq_lem_2926 a b]
    push_cast; ring

theorem ComplexAnalyticNs112.cont_eq_lem_16 (hF : ComplexAnalyticNs112 Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (matrixDef_640 Ω) := by
    refine continuous_pi fun i => ?_
    simp only [matrixDef_640, matrixDef_856, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (diff_eq_lem_22.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, matrixDef_856]; fun_prop

theorem ComplexAnalyticNs112.add {G : MatrixStruct42 n → ℂ} (hF : ComplexAnalyticNs112 Ω k F)
    (hG : ComplexAnalyticNs112 Ω k G) : ComplexAnalyticNs112 Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem ComplexAnalyticNs112.smul (hF : ComplexAnalyticNs112 Ω k F) (c : ℂ) :
    ComplexAnalyticNs112 Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem ComplexAnalyticNs112.core_arithmetic_ne_zero_lem_12 (h : ComplexAnalyticNs12 Ω) {k' : ℝ} {G : MatrixStruct42 n →
    ℂ} (hF : ComplexAnalyticNs112 Ω k F) (hG : ComplexAnalyticNs112 Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have matrix_eq_lem_2288 : f (matrixDef_640 Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [matrix_linear_ne_zero_lem_250, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    analytic_prop_of_diff_on_diff_lem isOpen_univ hg.differentiableOn
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : g =ᶠ[nhds (matrixDef_640 Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne matrix_eq_lem_2288] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) matrix_linear_eq_of_mvpoly_poly_lem_12
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem ComplexAnalyticNs112.sum_prod_mem_of_mvpoly_poly_lem (h : ComplexAnalyticNs12 Ω) {α n' : Type} [Fintype α] [Fintype n']
    [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, ComplexAnalyticNs12 (W i)) {l : α → ℝ} {G : α → MatrixStruct42 n' →
      ℂ}
    (hG : ∀ i, ComplexAnalyticNs112 (W i) (l i) (G i)) (T : α → MatrixStruct42 n →ₗ[ℝ] MatrixStruct42 n')
      (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, matrixDef_640 (W i) (T i a) = M i *ᵥ matrixDef_640 Ω a)
    (hs : ∀ a b, ∑ i, l i * wittSubspaceDef_82 (T i a) (T i b) = k * wittSubspaceDef_82 a b) :
    ComplexAnalyticNs112 Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.complex_analytic_eq_lem_676
  let v : MatrixStruct42 n → n → ℂ :=
    fun a => ∑ i, (l i : ℂ) • (matrixDef_856 (T i a).1 ᵥ* M i) - (k : ℂ) • matrixDef_856 a.1
  have core_arithmetic_eq_lem_15176 : ∀ a b, v a ⬝ᵥ matrixDef_640 Ω b =
      ∑ i, (l i : ℂ) * (matrixDef_856 (T i a).1 ⬝ᵥ matrixDef_640 (W i) (T i b)) - k *
        (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ matrixDef_640 Ω b = v b ⬝ᵥ matrixDef_640 Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (wittSubspaceDef_82 (T i a) (T i b) : ℝ) = k *
      (wittSubspaceDef_82 a b : ℝ) := by
      exact_mod_cast hs a b
    rw [core_arithmetic_eq_lem_15176, core_arithmetic_eq_lem_15176, matrix_linear_eq_lem_1098 h.1 a b]
    simp only [fun i => matrix_linear_eq_lem_1098 (hW i).1 (T i a) (T i b), mul_add,
      Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (matrixDef_640 Ω a) = v a ⬝ᵥ matrixDef_640 Ω a := by
    intro a
    change _ = ∑ j, v a j * matrixDef_640 Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => wittSubspaceDef_304 (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (diff_eq_lem_22.comp ?_) ?_
    · simp only [q, dotProduct]; fun_prop
    · have hd : ∀ i, Differentiable ℂ fun z => g i (M i *ᵥ z) := by
        intro i
        refine (hg i).comp ?_
        rw [differentiable_pi]
        intro j
        simp only [mulVec, dotProduct]; fun_prop
      intro z
      exact (HasFDerivAt.finsetProd fun i _ => (hd i z).hasFDerivAt).differentiableAt
  · simp only [e]
    rw [Finset.prod_mul_distrib, ← sum_prod_mem_lem_238, ← mul_assoc, ← matrix_linear_eq_lem_13108, hq, core_arithmetic_eq_lem_15176]
    simp only [hM]
    congr 2
    ring

theorem ComplexAnalyticNs12.complex_analytic_prop_lem_72 (h : ComplexAnalyticNs12 Ω) :
    ComplexAnalyticNs112 Ω 1 (matrixDef_518 Ω) := by
  refine ⟨matrixSumMatrixDef_28 Ω, ?_, fun a => by simp [matrixDef_518]⟩
  have := analytic_eq_of_diff_on_diff_lem (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem ComplexAnalyticNs12.complex_analytic_eq_lem_76 (h : ComplexAnalyticNs12 Ω) (l : (n →
    ℤ) × (n → ℤ)) :
    complex_analytic_prop_lem_48 1 (wittSubspaceDef_170 l) (matrixDef_518 Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • matrixDef_518 Ω := by
  funext a
  simp only [complex_analytic_prop_lem_48, matrixDef_518, Pi.smul_apply, smul_eq_mul]
  rw [matrix_linear_eq_lem_7166, matrix_linear_eq_lem_1992 h.1, ← matrix_linear_eq_lem_10804, ← mul_assoc, ← mul_assoc,
    ← mul_assoc,
    ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108]
  congr 2
  have e : matrixDef_856 (wittSubspaceDef_170 l).1 ⬝ᵥ matrixDef_640 Ω (wittSubspaceDef_170 l) =
      matrixDef_856 (wittSubspaceDef_170 l).1 ⬝ᵥ Ω *ᵥ matrixDef_856 (wittSubspaceDef_170 l).1 +
        ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [matrixDef_640, dotProduct_add]; simp [matrixDef_856, wittSubspaceDef_170, dotProduct]
  rw [Prod.fst_add, matrix_linear_eq_lem_12696, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_add,
    matrix_linear_eq_lem_1098 h.1 a (wittSubspaceDef_170 l), matrix_linear_eq_lem_2926 a (wittSubspaceDef_170 l), e,
      two_smul, dotProduct_add]
  push_cast; ring

theorem complex_analytic_eq_lem_130 (a : MatrixStruct42 n) : matrixDef_518 Ω (-a) = matrixDef_518 Ω a := by
  simp only [matrixDef_518, matrix_linear_eq_lem_2030, matrix_linear_eq_lem_746, Prod.fst_neg, matrix_linear_eq_lem_2420,
    neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem ComplexAnalyticNs12.complex_analytic_eq_lem_366 (h : ComplexAnalyticNs12 Ω) (m : ℕ)
    (a : MatrixStruct42 n) :
    combinatoricsGraphDef_348 m Ω a = wittSubspaceDef_304
      (m ^ 2 * (matrixDef_856 a.1 ⬝ᵥ matrixDef_640 Ω a)) • matrixDef_642 m Ω
      (matrixDef_640 Ω a) := by
  funext b
  simp only [combinatoricsGraphDef_348, matrixDef_642, complex_analytic_prop_lem_48, matrixDef_518, Pi.smul_apply,
    smul_eq_mul]
  have e := matrix_linear_eq_lem_1098 h.1 ((m : ℝ) • a) (matrixDef_680 b)
  rw [matrix_linear_eq_lem_7166, ← mul_assoc, ← mul_assoc, ← matrix_linear_eq_lem_13108, ← matrix_linear_eq_lem_13108, Prod.fst_add,
    matrix_linear_eq_lem_12696, add_dotProduct, dotProduct_add, dotProduct_add, e,
    matrix_linear_eq_lem_2926 ((m : ℝ) • a) (matrixDef_680 b), matrix_linear_eq_lem_10492, Prod.smul_fst,
      matrix_linear_eq_lem_13950]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem ComplexAnalyticNs12.complex_analytic_eq_lem_894 (h : ComplexAnalyticNs12 Ω) {m : ℕ}
    (hm : Even m) (a : MatrixStruct42 n) (l : (n → ℤ) × (n → ℤ)) :
    combinatoricsGraphDef_348 m Ω (a + wittSubspaceDef_170 l) = wittSubspaceDef_304 (m ^ 2 * wittSubspaceDef_82 a
      (wittSubspaceDef_170 l)) • combinatoricsGraphDef_348 m Ω a := by
  funext b
  have e1 : (m : ℝ) • wittSubspaceDef_170 l = wittSubspaceDef_170 ((m : ℤ) • l) := by
    ext i <;> simp [wittSubspaceDef_170]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have matrix_linear_eq_lem_9940 := congrFun (h.complex_analytic_eq_lem_76 ((m : ℤ) • l))
    ((m : ℝ) • a + matrixDef_680 b)
  rw [e2, one_smul, ← e1] at matrix_linear_eq_lem_9940
  obtain ⟨N, hN⟩ :
    ∃ N : ℤ, (m : ℝ) * wittSubspaceDef_82 (matrixDef_680 b) (wittSubspaceDef_170 l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • matrixDef_680 b = wittSubspaceDef_170 (fun i => (b.1 i : ℤ), fun i =>
        (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [wittSubspaceDef_170, matrixDef_680] <;> field_simp
      exact ⟨_, by rw [← matrix_linear_eq_lem_7970, this, matrix_linear_eq_lem_1750]⟩
  simp only [combinatoricsGraphDef_348, complex_analytic_prop_lem_48, Pi.smul_apply, smul_eq_mul] at matrix_linear_eq_lem_9940 ⊢
  rw [← matrix_linear_eq_lem_9940, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← matrix_linear_eq_lem_13108,
    ← matrix_linear_eq_lem_13108]
  congr 1
  rw [← mul_one (wittSubspaceDef_304 (_ + _ + _)), ← sum_prod_mem_lem_124 N, ← matrix_linear_eq_lem_13108]
  congr 1
  simp only [matrix_linear_eq_lem_11398, matrix_linear_eq_lem_7970, matrix_linear_eq_lem_5358,
    matrix_linear_eq_lem_2926 a (wittSubspaceDef_170 l),
      matrix_linear_eq_lem_2926 (matrixDef_680 b) (wittSubspaceDef_170 l)]
  have : (N : ℂ) = (m : ℂ) * (wittSubspaceDef_82 (matrixDef_680 b) (wittSubspaceDef_170 l) : ℝ) := by
    exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem abs_eq_lem_900 : Dense {a : MatrixStruct42 n | IsMatrixExistsPred50 a} := by
  rw [Metric.dense_iff]
  intro a ε ε0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ε0
  have m0 : (0 : ℝ) < m + 1 := by positivity
  have key : ∀ x : ℝ, dist ((⌊(m + 1) * x⌋ : ℝ) / (m + 1)) x < ε := by
    intro x
    refine lt_of_le_of_lt ?_ hm
    have h1 := Int.floor_le ((m + 1) * x)
    have h2 := Int.lt_floor_add_one ((m + 1) * x)
    rw [Real.dist_eq, show (⌊(m + 1) * x⌋ : ℝ) / (m + 1) - x =
      (⌊(m + 1) * x⌋ - (m + 1) * x) / (m + 1) by field_simp, abs_div, abs_of_pos m0]
    refine div_le_div_of_nonneg_right (abs_le.2 ⟨?_, ?_⟩) m0.le <;> linarith
  refine ⟨(fun i => (⌊(m + 1) * a.1 i⌋ : ℝ) / (m + 1), fun i => (⌊(m + 1) * a.2 i⌋ : ℝ) / (m + 1)),
    ?_, m + 1, (fun i => ⌊(m + 1) * a.1 i⌋, fun i => ⌊(m + 1) * a.2 i⌋), m.succ_ne_zero, ?_⟩
  · rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(dist_pi_lt_iff ε0).2 fun i => key _, (dist_pi_lt_iff ε0).2 fun i => key _⟩
  · ext i <;> simp [wittSubspaceDef_170] <;> field_simp

end ExplicitBounds.TorusFourierNs22

end

namespace ExplicitBounds.TorusFourierNs22

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem complex_analytic_eq_lem_426 (t : ℂ) (n : ℕ) : wittSubspaceDef_304 (n * t) = wittSubspaceDef_304 t ^ n := by
  rw [wittSubspaceDef_304, wittSubspaceDef_304, ← exp_nat_mul, mul_left_comm]

end ExplicitBounds.TorusFourierNs22

end
