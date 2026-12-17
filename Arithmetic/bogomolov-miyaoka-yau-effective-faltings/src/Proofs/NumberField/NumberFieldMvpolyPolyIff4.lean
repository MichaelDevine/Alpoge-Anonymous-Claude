import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Proofs.Galois.GaloisIntermediateFieldNumberFieldLt2
import Proofs.Measure.MeasureIntegralMvpoly6
import Proofs.MvPolynomial.MvpolyMatrixLinearMapEq12

namespace aux_sym_4781.AuxNs5210

open Matrix MvPolynomial
variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {r m : ℕ} {e : ℚ →
    k} {θ : auxDef_12653 n → k}
  {a b c l : auxDef_12653 n}

omit [Fintype n] [DecidableEq n] in
theorem aux_iff_lem_500 : a ∈ auxDef_6338 n ↔ (∀ i, ∃ z : ℤ, a.1 i = z) ∧
    ∀ i, ∃ z : ℤ, a.2 i = z := by
  simp [auxDef_6338, AddSubgroup.mem_prod, AddSubgroup.mem_pi, AddSubgroup.mem_zmultiples_iff,
    eq_comm]

omit [DecidableEq n] in
theorem aux_eq_lem_7212 {u v : n → ℚ} (hu : ∀ i, ∃ z : ℤ, u i = z) (aux_sym_6589 : ∀ i, ∃ z : ℤ,
    v i = z) :
    ∃ z : ℤ, u ⬝ᵥ v = z := by
  choose s hs using hu
  choose t ht using aux_sym_6589
  exact ⟨∑ i, s i * t i, by simp [dotProduct, hs, ht]⟩

omit [DecidableEq n] in
theorem aux_eq_lem_10841 (ha : a ∈ auxDef_6338 n) (hb : b ∈ auxDef_6338 n) :
    ∃ z : ℤ, auxDef_2073 a b = z := by
  obtain ⟨s, hs⟩ :=
    aux_eq_lem_7212 (aux_iff_lem_500.1 ha).1
    (aux_iff_lem_500.1 hb).2
  obtain ⟨t, ht⟩ :=
    aux_eq_lem_7212 (aux_iff_lem_500.1 ha).2
    (aux_iff_lem_500.1 hb).1
  exact ⟨s - t, by rw [auxDef_2073, hs, ht, Int.cast_sub]⟩

omit [Fintype n] [DecidableEq n] in
theorem aux_mem_lem_1008 {M N : ℕ} (h : M ∣ N) (ha : M • a ∈ auxDef_6338 n) :
    N • a ∈ auxDef_6338 n := by
  obtain ⟨c, rfl⟩ := h
  rw [mul_comm, mul_smul]
  exact nsmul_mem ha c

omit [Fintype n] [DecidableEq n] in
theorem aux_mem_lem_1571 (hm : m ≠ 0) (h : m • c ∈ auxDef_6338 n) :
    ∃ b : auxDef_246 n m, c - auxDef_8180 b ∈ auxDef_6338 n := by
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
  choose s hs using fun i => this _ ((aux_iff_lem_500.1 h).1 i)
  choose t ht using fun i => this _ ((aux_iff_lem_500.1 h).2 i)
  exact ⟨(s, t), aux_iff_lem_500.2 ⟨hs, ht⟩⟩

theorem aux_ne_zero_lem_350 (h : AuxNs2352 r e θ) (z : ℤ) (s : ℚ) :
    e (z * s) = e s ^ z ∧ e s ≠ 0 := by
  have e0 : e 0 = 1 := by
    have := h.add 1 0
    rw [add_zero, h.one] at this
    linear_combination this
  let ε : Multiplicative ℚ →* k := ⟨⟨fun x => e x.toAdd, e0⟩, fun x y => h.add _ _⟩
  exact ⟨by simpa [ε] using map_zpow ε (.ofAdd s) z,
    left_ne_zero_of_mul_eq_one ((h.add s (-s)).symm.trans (by rw [add_neg_cancel, e0]))⟩

end aux_sym_4781.AuxNs5210

section

open aux_sym_4781.AuxNs92
namespace aux_sym_4781.AuxNs5210

open Complex Polynomial Matrix

theorem norm_ne_zero_of_number_field_ring_hom_lem {q : ℕ} [Fact q.Prime] (ε : auxDef_6726 →+* PadicAlgCl q)
    (K : intermediateFieldDef_80) [NumberField K] :
    ∃ ρ : ℝ, 1 < ρ ∧ ∀ w : K, w ≠ 0 → ∃ z : ℤ, ‖ε w‖ = ρ ^ z := by
  let j : K →+* PadicAlgCl q := ε.comp (algebraMap K auxDef_6726)
  obtain ⟨π, hπ⟩ := (aux_sym_9762.idealAlgHomNormDef_2 j).valuation_exists_uniformizer K
  refine ⟨‖j π⁻¹‖, not_le.1 fun k => ?_, fun w hw =>
    ⟨WithZero.log ((aux_sym_9762.idealAlgHomNormDef_2 j).valuation K w), ?_⟩⟩
  · rw [← aux_sym_9762.norm_iff_lem_17, map_inv₀, hπ, ← WithZero.exp_neg,
      ← WithZero.exp_zero,
      WithZero.exp_le_exp] at k
    omega
  · rw [map_inv₀, norm_inv, _root_.inv_zpow']
    exact aux_sym_9762.norm_log_eq_of_exp_lem_2 j hπ hw

section
variable {n : Type}

theorem aux_iff_lem_1842 {a : auxDef_12653 n} :
    a ∈ auxDef_6338 n ↔ ∃ l : (n → ℤ) × (n → ℤ),
    a = (fun i => (l.1 i : ℚ), fun i => (l.2 i : ℚ)) := by
  constructor
  · rintro ⟨h₁, h₂⟩
    choose x hx using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₁ i trivial)
    choose y hy using fun i => AddSubgroup.mem_zmultiples_iff.1 (h₂ i trivial)
    exact ⟨(x, y), Prod.ext (funext fun i => by simp [← hx]) (funext fun i => by simp [← hy])⟩
  · rintro ⟨l, rfl⟩
    exact ⟨fun i _ => ⟨l.1 i, by simp⟩, fun i _ => ⟨l.2 i, by simp⟩⟩

theorem aux_injective_lem_33 : Function.Injective (aux_sym_10426 : auxDef_12653 n → auxDef_5114 n) :=
  fun _a _b h =>
  Prod.ext (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.fst h) i))
    (funext fun i => Rat.cast_injective (α := ℝ) (congrFun (congrArg Prod.snd h) i))

theorem aux_iff_lem_353 {a : auxDef_12653 n} :
    a ∈ auxDef_6338 n ↔ ∃ l, aux_sym_10426 a = aux_sym_1429 l :=
  aux_iff_lem_1842.trans (exists_congr fun l => by
    rw [← aux_injective_lem_33.eq_iff]
    exact Eq.congr_right (by ext <;> simp [aux_sym_10426, aux_sym_1429]))

theorem aux_eq_lem_14696 {x : auxDef_5114 n} (h : auxDef_3480 x) :
    ∃ a, aux_sym_10426 a = x := by
  obtain ⟨m, l, m0, h⟩ := h
  have m0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 m0
  refine ⟨(fun i => l.1 i / m, fun i => l.2 i / m), Prod.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · have : (m : ℝ) * x.1 i = l.1 i := congrFun (congrArg Prod.fst h) i
    simp [aux_sym_10426, ← this, m0]
  · have : (m : ℝ) * x.2 i = l.2 i := congrFun (congrArg Prod.snd h) i
    simp [aux_sym_10426, ← this, m0]

variable [Fintype n]

theorem aux_ne_zero_lem_182 (a : auxDef_12653 n) :
    ∃ m : ℕ, m ≠ 0 ∧ m • a ∈ auxDef_6338 n := by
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

theorem aux_eq_lem_5918 {a b : auxDef_12653 n} (ha : a ∈ auxDef_6338 n)
    (hb : b ∈ auxDef_6338 n) :
    ∃ s t : ℤ, auxDef_2073 a b = s ∧ b.1 ⬝ᵥ b.2 = t := by
  obtain ⟨x, rfl⟩ := aux_iff_lem_1842.1 ha
  obtain ⟨y, rfl⟩ := aux_iff_lem_1842.1 hb
  exact ⟨x.1 ⬝ᵥ y.2 - x.2 ⬝ᵥ y.1, y.1 ⬝ᵥ y.2, by
    simp [auxDef_2073, dotProduct], by simp [dotProduct]⟩

end

end aux_sym_4781.AuxNs5210

end

section

section

open aux_sym_4781.AuxNs5192
namespace aux_sym_4781.AuxNs5210

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : auxDef_5114 n → ℂ}

theorem complex_of_matrix_deriv_lem {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (h_step_54887 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, AuxNs628 (Ω u)) :
      AnalyticOnNhd ℂ (fun u => matrixComplexSumDef_18 (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold matrixComplexSumDef_18
  refine complex_sum_of_deriv_lem_2 hU (fun l => ?_) fun u hu => ?_
  · refine complex_deriv_lem_52.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (h_step_54887 i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := sum_le_of_matrix_lem_5 (h u hu).2
    have hn := hU.mem_nhds hu
    have h1 : ∀ᶠ x in nhds u, ∀ i j, |(Ω x i j).im - ((Ω u).map im) i j| ≤ c / 2 := by
      simp only [Filter.eventually_all]
      intro i j
      have := Metric.tendsto_nhds.1
        ((continuous_im.continuousAt).comp ((h_step_54887 i j).continuousOn.continuousAt hn)).tendsto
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
      Real.exp (-∑ i, |(l i : ℝ)|), exp_sum_lem_4.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact norm_le_lem_200 (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem complex_of_matrix_deriv_lem_3 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (h_step_54887 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, AuxNs628 (Ω u)) (m : ℕ) :
      AnalyticOnNhd ℂ (fun u => matrixComplexDef_132 m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => matrixComplexDef_131 (Ω u) (auxDef_9866 b) i) U := by
    intro i
    simp only [matrixComplexDef_131, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (h_step_54887 i j).mul_const _).add_const _
  unfold matrixComplexDef_132
  refine AnalyticOnNhd.mul (complex_of_deriv_lem_2 hU ?_)
    (complex_of_matrix_deriv_lem hU h_step_54887 ?_ h)
  · refine complex_deriv_lem_52.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem AuxNs628.complex_eq_lem_496 (h : AuxNs628 Ω) :
    ∃ P : auxDef_5114 n ≃L[ℝ] (n → ℂ), ⇑P = matrixComplexDef_131 Ω := by
  let L : auxDef_5114 n →ₗ[ℝ] (n → ℂ) :=
    { toFun := matrixComplexDef_131 Ω
      map_add' := aux_eq_lem_8354
      map_smul' := fun c a => by
        rw [complex_eq_lem_556]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : matrixComplexDef_131 Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← aux_eq_lem_7457]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [matrixComplexDef_131, complexDef_592] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [matrixComplexDef_131, h2, complexDef_592, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (auxDef_5114 n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem eq_of_complex_lem_118 (k : ℝ) (a b : auxDef_5114 n) (F : auxDef_5114 n → ℂ) :
    aux_decl_655 k a (aux_decl_655 k b F) = complexExpDef_7 (k * auxDef_850 b a) • aux_decl_655 k
      (a + b) F := by
  funext x
  simp only [aux_decl_655, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, aux_eq_lem_14358,
    aux_eq_lem_13444, add_assoc x]
  congr 2
  push_cast; ring

theorem AuxNs4011.aux_decl_655 (h : AuxNs628 Ω) (hF : AuxNs4011 Ω k F)
    (b : auxDef_5114 n) : AuxNs4011 Ω k (AuxNs5210.aux_decl_655 k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z =>
    complexExpDef_7 (k * (2 * (complexDef_592 b.1 ⬝ᵥ z) + complexDef_592 b.1 ⬝ᵥ matrixComplexDef_131 Ω b)) * f
      (z + matrixComplexDef_131 Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (complex_deriv_lem_52.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [AuxNs5210.aux_decl_655]
    rw [e, aux_eq_lem_8354, ← mul_assoc, ← mul_assoc, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045]
    congr 2
    rw [Prod.fst_add, aux_eq_lem_15005, add_dotProduct, dotProduct_add, dotProduct_add,
      aux_eq_lem_1375 h.1 a b, aux_eq_lem_3594 a b]
    push_cast; ring

theorem AuxNs4011.continuous_lem_6 (hF : AuxNs4011 Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (matrixComplexDef_131 Ω) := by
    refine continuous_pi fun i => ?_
    simp only [matrixComplexDef_131, complexDef_592, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (complex_deriv_lem_52.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, complexDef_592]; fun_prop

theorem AuxNs4011.add {G : auxDef_5114 n → ℂ} (hF : AuxNs4011 Ω k F)
    (hG : AuxNs4011 Ω k G) : AuxNs4011 Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem AuxNs4011.smul (hF : AuxNs4011 Ω k F) (c : ℂ) :
    AuxNs4011 Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem AuxNs4011.aux_ne_zero_lem_26 (h : AuxNs628 Ω) {k' : ℝ} {G : auxDef_5114 n →
    ℂ} (hF : AuxNs4011 Ω k F) (hG : AuxNs4011 Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have aux_sym_8343 : f (matrixComplexDef_131 Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [ne_zero_of_complex_lem_14, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    complex_of_deriv_lem_2 isOpen_univ hg.differentiableOn
  have aux_sym_398 : g =ᶠ[nhds (matrixComplexDef_131 Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne aux_sym_8343] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) aux_sym_398
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem AuxNs4011.aux_decl_100 (h : AuxNs628 Ω) {α n' : Type} [Fintype α] [Fintype n']
    [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, AuxNs628 (W i)) {l : α → ℝ} {G : α → auxDef_5114 n' →
      ℂ}
    (hG : ∀ i, AuxNs4011 (W i) (l i) (G i)) (T : α → auxDef_5114 n →ₗ[ℝ] auxDef_5114 n')
      (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, matrixComplexDef_131 (W i) (T i a) = M i *ᵥ matrixComplexDef_131 Ω a)
    (hs : ∀ a b, ∑ i, l i * auxDef_850 (T i a) (T i b) = k * auxDef_850 a b) :
    AuxNs4011 Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.complex_eq_lem_496
  let v : auxDef_5114 n → n → ℂ :=
    fun a => ∑ i, (l i : ℂ) • (complexDef_592 (T i a).1 ᵥ* M i) - (k : ℂ) • complexDef_592 a.1
  have aux_sym_6589 : ∀ a b, v a ⬝ᵥ matrixComplexDef_131 Ω b =
      ∑ i, (l i : ℂ) * (complexDef_592 (T i a).1 ⬝ᵥ matrixComplexDef_131 (W i) (T i b)) - k *
        (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ matrixComplexDef_131 Ω b = v b ⬝ᵥ matrixComplexDef_131 Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (auxDef_850 (T i a) (T i b) : ℝ) = k *
      (auxDef_850 a b : ℝ) := by
      exact_mod_cast hs a b
    rw [aux_sym_6589, aux_sym_6589, aux_eq_lem_1375 h.1 a b]
    simp only [fun i => aux_eq_lem_1375 (hW i).1 (T i a) (T i b), mul_add,
      Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (matrixComplexDef_131 Ω a) = v a ⬝ᵥ matrixComplexDef_131 Ω a := by
    intro a
    change _ = ∑ j, v a j * matrixComplexDef_131 Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => complexExpDef_7 (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (complex_deriv_lem_52.comp ?_) ?_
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
    rw [Finset.prod_mul_distrib, ← sum_prod_eq_of_complex_lem_13, ← mul_assoc, ← eq_of_complex_lem_1045, hq, aux_sym_6589]
    simp only [hM]
    congr 2
    ring

theorem AuxNs628.aux_lem_17611 (h : AuxNs628 Ω) :
    AuxNs4011 Ω 1 (matrixComplexDef_110 Ω) := by
  refine ⟨matrixComplexSumDef_18 Ω, ?_, fun a => by simp [matrixComplexDef_110]⟩
  have := complex_of_matrix_deriv_lem (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem AuxNs628.complex_eq_lem_72 (h : AuxNs628 Ω) (l : (n →
    ℤ) × (n → ℤ)) :
    aux_decl_655 1 (aux_sym_1429 l) (matrixComplexDef_110 Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • matrixComplexDef_110 Ω := by
  funext a
  simp only [aux_decl_655, matrixComplexDef_110, Pi.smul_apply, smul_eq_mul]
  rw [aux_eq_lem_8354, of_complex_lem_117 h.1, ← complex_eq_lem_578, ← mul_assoc, ← mul_assoc,
    ← mul_assoc,
    ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045]
  congr 2
  have e : complexDef_592 (aux_sym_1429 l).1 ⬝ᵥ matrixComplexDef_131 Ω (aux_sym_1429 l) =
      complexDef_592 (aux_sym_1429 l).1 ⬝ᵥ Ω *ᵥ complexDef_592 (aux_sym_1429 l).1 +
        ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [matrixComplexDef_131, dotProduct_add]; simp [complexDef_592, aux_sym_1429, dotProduct]
  rw [Prod.fst_add, aux_eq_lem_15005, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_add,
    aux_eq_lem_1375 h.1 a (aux_sym_1429 l), aux_eq_lem_3594 a (aux_sym_1429 l), e,
      two_smul, dotProduct_add]
  push_cast; ring

theorem aux_eq_lem_2197 (a : auxDef_5114 n) : matrixComplexDef_110 Ω (-a) = matrixComplexDef_110 Ω a := by
  simp only [matrixComplexDef_110, aux_eq_lem_2546, eq_of_complex_lem_61, Prod.fst_neg, aux_eq_lem_3020,
    neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem AuxNs628.aux_eq_lem_5758 (h : AuxNs628 Ω) (m : ℕ)
    (a : auxDef_5114 n) :
    auxDef_6720 m Ω a = complexExpDef_7
      (m ^ 2 * (complexDef_592 a.1 ⬝ᵥ matrixComplexDef_131 Ω a)) • matrixComplexDef_132 m Ω
      (matrixComplexDef_131 Ω a) := by
  funext b
  simp only [auxDef_6720, matrixComplexDef_132, aux_decl_655, matrixComplexDef_110, Pi.smul_apply,
    smul_eq_mul]
  have e := aux_eq_lem_1375 h.1 ((m : ℝ) • a) (auxDef_9866 b)
  rw [aux_eq_lem_8354, ← mul_assoc, ← mul_assoc, ← eq_of_complex_lem_1045, ← eq_of_complex_lem_1045, Prod.fst_add,
    aux_eq_lem_15005, add_dotProduct, dotProduct_add, dotProduct_add, e,
    aux_eq_lem_3594 ((m : ℝ) • a) (auxDef_9866 b), complex_eq_lem_556, Prod.smul_fst,
      complex_eq_lem_749]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem AuxNs628.aux_eq_lem_14488 (h : AuxNs628 Ω) {m : ℕ}
    (hm : Even m) (a : auxDef_5114 n) (l : (n → ℤ) × (n → ℤ)) :
    auxDef_6720 m Ω (a + aux_sym_1429 l) = complexExpDef_7 (m ^ 2 * auxDef_850 a
      (aux_sym_1429 l)) • auxDef_6720 m Ω a := by
  funext b
  have e1 : (m : ℝ) • aux_sym_1429 l = aux_sym_1429 ((m : ℤ) • l) := by
    ext i <;> simp [aux_sym_1429]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have aux_sym_7858 := congrFun (h.complex_eq_lem_72 ((m : ℤ) • l))
    ((m : ℝ) • a + auxDef_9866 b)
  rw [e2, one_smul, ← e1] at aux_sym_7858
  obtain ⟨N, hN⟩ :
    ∃ N : ℤ, (m : ℝ) * auxDef_850 (auxDef_9866 b) (aux_sym_1429 l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • auxDef_9866 b = aux_sym_1429 (fun i => (b.1 i : ℤ), fun i =>
        (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [aux_sym_1429, auxDef_9866] <;> field_simp
      exact ⟨_, by rw [← aux_eq_lem_9340, this, aux_lem_4236]⟩
  simp only [auxDef_6720, aux_decl_655, Pi.smul_apply, smul_eq_mul] at aux_sym_7858 ⊢
  rw [← aux_sym_7858, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← eq_of_complex_lem_1045,
    ← eq_of_complex_lem_1045]
  congr 1
  rw [← mul_one (complexExpDef_7 (_ + _ + _)), ← aux_eq_lem_8318 N, ← eq_of_complex_lem_1045]
  congr 1
  simp only [aux_eq_lem_13444, aux_eq_lem_9340, aux_eq_lem_6360,
    aux_eq_lem_3594 a (aux_sym_1429 l),
      aux_eq_lem_3594 (auxDef_9866 b) (aux_sym_1429 l)]
  have : (N : ℂ) = (m : ℂ) * (auxDef_850 (auxDef_9866 b) (aux_sym_1429 l) : ℝ) := by
    exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem aux_lem_19598 : Dense {a : auxDef_5114 n | auxDef_3480 a} := by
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
  · ext i <;> simp [aux_sym_1429] <;> field_simp

end aux_sym_4781.AuxNs5210

end

namespace aux_sym_4781.AuxNs5210

open Complex ComplexConjugate
open MvPolynomial
variable {κ N : ℕ} {σ : RingAut ℂ} {τ τ' : ℂ}

theorem eq_of_complex_lem_453 (t : ℂ) (n : ℕ) : complexExpDef_7 (n * t) = complexExpDef_7 t ^ n := by
  rw [complexExpDef_7, complexExpDef_7, ← exp_nat_mul, mul_left_comm]

end aux_sym_4781.AuxNs5210

end
