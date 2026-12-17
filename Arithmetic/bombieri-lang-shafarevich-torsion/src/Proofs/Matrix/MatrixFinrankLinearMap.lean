import Proofs.Matrix.MatrixComplexDeriv14
import Proofs.Measure.MeasureIntegralFinrank2
import Proofs.Matrix.MatrixComplexDerivEq9

namespace AuxNs2092.K

open Complex Matrix

variable {n : Type} [Fintype n] [DecidableEq n] {Ω Ω' : Matrix n n ℂ} {k : ℝ} {F : V n → ℂ}

theorem complex_of_matrix_deriv_lem_4 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (h_step_54887 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, aux_sym_4990 (Ω u)) : AnalyticOnNhd ℂ (fun u => aux_sym_153 (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  unfold aux_sym_153
  refine complex_sum_of_deriv_lem hU (fun l => ?_) fun u hu => ?_
  · refine complex_deriv_lem_148.comp_differentiableOn ?_
    simp only [dotProduct, mulVec, Pi.add_apply, two_smul]
    refine DifferentiableOn.fun_sum fun i _ => DifferentiableOn.const_mul ?_ _
    refine DifferentiableOn.add ?_ ((hz' i).add (hz' i))
    exact DifferentiableOn.fun_sum fun j _ => (h_step_54887 i j).mul_const _
  · obtain ⟨c, c0, hc⟩ := sum_le_of_matrix_lem (h u hu).2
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
      Real.exp (-∑ i, |(l i : ℝ)|), exp_sum_lem_2.mul_left _, ?_⟩
    filter_upwards [h1, h2] with x hx1 hx2 l
    exact complex_norm_le_of_matrix_lem_8 (by positivity) (fun y => by
      have := hc y
      rwa [show 2 * (c / 2) = c by ring]) hx1 hx2 l

theorem complex_of_matrix_deriv_lem_6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {U : Set E} (hU : IsOpen U) {Ω : E → Matrix n n ℂ} {z : E → n → ℂ}
    (h_step_54887 : ∀ i j, DifferentiableOn ℂ (fun u => Ω u i j) U) (hz : DifferentiableOn ℂ z U)
    (h : ∀ u ∈ U, aux_sym_4990 (Ω u)) (m : ℕ) : AnalyticOnNhd ℂ (fun u => aux_sym_7047 m (Ω u) (z u)) U := by
  have hz' : ∀ i, DifferentiableOn ℂ (fun u => z u i) U := differentiableOn_pi.1 hz
  rw [analyticOnNhd_pi_iff]
  intro b
  have hp : ∀ i, DifferentiableOn ℂ (fun u => aux_sym_5201 (Ω u) (aux_sym_283 b) i) U := by
    intro i
    simp only [aux_sym_5201, dotProduct, mulVec, Pi.add_apply]
    exact (DifferentiableOn.fun_sum fun j _ => (h_step_54887 i j).mul_const _).add_const _
  unfold aux_sym_7047
  refine AnalyticOnNhd.mul (complex_of_deriv_lem_4 hU ?_) (complex_of_matrix_deriv_lem_4 hU h_step_54887 ?_ h)
  · refine complex_deriv_lem_148.comp_differentiableOn ?_
    simp only [dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact DifferentiableOn.fun_sum fun i _ =>
      ((hp i).add ((hz' i).const_mul _)).const_mul _
  · rw [differentiableOn_pi]
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ((hz' i).const_mul _).add (hp i)

theorem aux_sym_4990.aux_lem_29120 (h : aux_sym_4990 Ω) : ∃ P : V n ≃L[ℝ] (n → ℂ), ⇑P = aux_sym_5201 Ω := by
  let L : V n →ₗ[ℝ] (n → ℂ) :=
    { toFun := aux_sym_5201 Ω
      map_add' := aux_eq_lem_8190
      map_smul' := fun c a => by
        rw [complex_eq_lem_304]; funext i; simp }
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have ha' : aux_sym_5201 Ω a = 0 := ha
    have h1 : Ω.map im *ᵥ a.1 = 0 := by
      rw [← aux_eq_lem_14910]
      funext i
      have := congrArg (fun v => (v i).im) ha'
      simpa [aux_sym_5201, aux_sym_822] using this
    have h2 : a.1 = 0 := by
      by_contra h0
      have := h.2.dotProduct_mulVec_pos h0
      rw [h1] at this; simp at this
    have h3 : a.2 = 0 := by
      funext i
      have := congrFun ha' i
      simpa [aux_sym_5201, h2, aux_sym_822, mulVec, dotProduct] using this
    exact Prod.ext h2 h3
  have hd : Module.finrank ℝ (V n) = Module.finrank ℝ (n → ℂ) := by
    rw [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype]
    simp; ring
  exact ⟨(L.linearEquivOfInjective hi hd).toContinuousLinearEquiv, rfl⟩

theorem eq_of_complex_lem_1000 (k : ℝ) (a b : V n) (F : V n → ℂ) :
    aux_sym_79 k a (aux_sym_79 k b F) = ex (k * sym b a) • aux_sym_79 k (a + b) F := by
  funext x
  simp only [aux_sym_79, Pi.smul_apply, smul_eq_mul]
  rw [← mul_assoc, ← mul_assoc, ← eq_of_complex_lem_376, ← eq_of_complex_lem_376, aux_eq_lem_5068,
    aux_eq_lem_12309, add_assoc x]
  congr 2
  push_cast; ring

theorem aux_sym_8435.aux_sym_79 (h : aux_sym_4990 Ω) (hF : aux_sym_8435 Ω k F) (b : V n) : aux_sym_8435 Ω k (aux_sym_79 k b F) := by
  obtain ⟨f, hf, e⟩ := hF
  refine ⟨fun z => ex (k * (2 * (aux_sym_822 b.1 ⬝ᵥ z) + aux_sym_822 b.1 ⬝ᵥ aux_sym_5201 Ω b)) * f (z + aux_sym_5201 Ω b), ?_,
    fun a => ?_⟩
  · refine Differentiable.mul (complex_deriv_lem_148.comp ?_) (hf.comp (by fun_prop))
    simp only [dotProduct]; fun_prop
  · simp only [K.aux_sym_79]
    rw [e, aux_eq_lem_8190, ← mul_assoc, ← mul_assoc, ← eq_of_complex_lem_376, ← eq_of_complex_lem_376]
    congr 2
    rw [Prod.fst_add, aux_eq_lem_8917, add_dotProduct, dotProduct_add, dotProduct_add,
      aux_eq_lem_1677 h.1 a b, aux_eq_lem_11395 a b]
    push_cast; ring

theorem aux_sym_8435.continuous_lem_6 (hF : aux_sym_8435 Ω k F) : Continuous F := by
  obtain ⟨f, hf, e⟩ := hF
  have hp : Continuous (aux_sym_5201 Ω) := by
    refine continuous_pi fun i => ?_
    simp only [aux_sym_5201, aux_sym_822, mulVec, dotProduct, Pi.add_apply]; fun_prop
  rw [show F = _ from funext e]
  refine Continuous.mul (complex_deriv_lem_148.continuous.comp ?_) (hf.continuous.comp hp)
  simp only [dotProduct, aux_sym_822]; fun_prop

theorem aux_sym_8435.add {G : V n → ℂ} (hF : aux_sym_8435 Ω k F) (hG : aux_sym_8435 Ω k G) : aux_sym_8435 Ω k (F + G) := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  exact ⟨f + g, hf.add hg, fun a => by simp only [Pi.add_apply, e, e', mul_add]⟩

theorem aux_sym_8435.smul (hF : aux_sym_8435 Ω k F) (c : ℂ) : aux_sym_8435 Ω k (c • F) := by
  obtain ⟨f, hf, e⟩ := hF
  exact ⟨c • f, hf.const_smul c, fun a => by
    simp only [Pi.smul_apply, e, smul_eq_mul]; ring⟩

theorem aux_sym_8435.aux_ne_zero_lem_26 (h : aux_sym_4990 Ω) {k' : ℝ} {G : V n → ℂ} (hF : aux_sym_8435 Ω k F) (hG : aux_sym_8435 Ω k' G)
    (h₁ : F ≠ 0) (h₂ : G ≠ 0) : F * G ≠ 0 := by
  obtain ⟨f, hf, e⟩ := hF
  obtain ⟨g, hg, e'⟩ := hG
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  intro h0
  obtain ⟨a, ha⟩ := Function.ne_iff.1 h₁
  have aux_sym_8343 : f (aux_sym_5201 Ω a) ≠ 0 := fun h => ha (by rw [e, h]; simp)
  have hfg : ∀ z, f z ≠ 0 → g z = 0 := by
    intro z hz
    obtain ⟨x, rfl⟩ := P.surjective z
    have := congrFun h0 x
    rw [Pi.mul_apply, e, e', ← hP] at this
    simpa [ne_zero_of_complex_lem_37, hz] using this
  have hga : AnalyticOnNhd ℂ g Set.univ :=
    complex_of_deriv_lem_4 isOpen_univ hg.differentiableOn
  have aux_sym_398 : g =ᶠ[nhds (aux_sym_5201 Ω a)] 0 := by
    filter_upwards [hf.continuous.continuousAt.eventually_ne aux_sym_8343] with z hz using hfg z hz
  have hg0 := hga.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ _) aux_sym_398
  apply h₂
  funext x
  rw [e', hg0 (Set.mem_univ _)]; simp

theorem aux_sym_8435.aux_decl_100 (h : aux_sym_4990 Ω) {α n' : Type} [Fintype α] [Fintype n'] [DecidableEq n']
    {W : α → Matrix n' n' ℂ} (hW : ∀ i, aux_sym_4990 (W i)) {l : α → ℝ} {G : α → V n' → ℂ}
    (hG : ∀ i, aux_sym_8435 (W i) (l i) (G i)) (T : α → V n →ₗ[ℝ] V n') (M : α → Matrix n' n ℂ)
    (hM : ∀ i a, aux_sym_5201 (W i) (T i a) = M i *ᵥ aux_sym_5201 Ω a)
    (hs : ∀ a b, ∑ i, l i * sym (T i a) (T i b) = k * sym a b) :
    aux_sym_8435 Ω k fun a => ∏ i, G i (T i a) := by
  classical
  choose g hg e using hG
  obtain ⟨P, hP⟩ := h.aux_lem_29120
  let v : V n → n → ℂ := fun a => ∑ i, (l i : ℂ) • (aux_sym_822 (T i a).1 ᵥ* M i) - (k : ℂ) • aux_sym_822 a.1
  have aux_sym_6589 : ∀ a b, v a ⬝ᵥ aux_sym_5201 Ω b =
      ∑ i, (l i : ℂ) * (aux_sym_822 (T i a).1 ⬝ᵥ aux_sym_5201 (W i) (T i b)) - k * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω b) := by
    intro a b
    simp only [v, sub_dotProduct, sum_dotProduct, smul_dotProduct, smul_eq_mul, hM,
      dotProduct_mulVec]
  have hsym : ∀ a b, v a ⬝ᵥ aux_sym_5201 Ω b = v b ⬝ᵥ aux_sym_5201 Ω a := by
    intro a b
    have h1 : ∑ i, (l i : ℂ) * (sym (T i a) (T i b) : ℝ) = k * (sym a b : ℝ) := by
      exact_mod_cast hs a b
    rw [aux_sym_6589, aux_sym_6589, aux_eq_lem_1677 h.1 a b]
    simp only [fun i => aux_eq_lem_1677 (hW i).1 (T i a) (T i b), mul_add, Finset.sum_add_distrib, h1]
    ring
  let q : (n → ℂ) → ℂ := fun z => ∑ j, (v (P.symm (Pi.single j 1)) ⬝ᵥ z) * z j
  have hq : ∀ a, q (aux_sym_5201 Ω a) = v a ⬝ᵥ aux_sym_5201 Ω a := by
    intro a
    change _ = ∑ j, v a j * aux_sym_5201 Ω a j
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsym, ← hP, P.apply_symm_apply, dotProduct_single, mul_one]
  refine ⟨fun z => ex (q z) * ∏ i, g i (M i *ᵥ z), ?_, fun a => ?_⟩
  · refine Differentiable.mul (complex_deriv_lem_148.comp ?_) ?_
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
    rw [Finset.prod_mul_distrib, ← sum_prod_eq_of_complex_lem, ← mul_assoc, ← eq_of_complex_lem_376, hq, aux_sym_6589]
    simp only [hM]
    congr 2
    ring

theorem aux_sym_4990.aux_sym_5811 (h : aux_sym_4990 Ω) : aux_sym_8435 Ω 1 (aux_sym_4578 Ω) := by
  refine ⟨aux_sym_153 Ω, ?_, fun a => by simp [aux_sym_4578]⟩
  have := complex_of_matrix_deriv_lem_4 (E := n → ℂ) isOpen_univ (Ω := fun _ => Ω) (z := fun z => z)
    (fun _ _ => differentiableOn_const _) differentiableOn_id fun _ _ => h
  exact differentiableOn_univ.1 this.differentiableOn

theorem aux_sym_4990.complex_eq_lem_402 (h : aux_sym_4990 Ω) (l : (n → ℤ) × (n → ℤ)) :
    aux_sym_79 1 (aux_sym_5846 l) (aux_sym_4578 Ω) = (-1 : ℂ) ^ (l.1 ⬝ᵥ l.2) • aux_sym_4578 Ω := by
  funext a
  simp only [aux_sym_79, aux_sym_4578, Pi.smul_apply, smul_eq_mul]
  rw [aux_eq_lem_8190, of_complex_lem_364 h.1, ← complex_eq_lem_177, ← mul_assoc, ← mul_assoc, ← mul_assoc,
    ← eq_of_complex_lem_376, ← eq_of_complex_lem_376, ← eq_of_complex_lem_376]
  congr 2
  have e : aux_sym_822 (aux_sym_5846 l).1 ⬝ᵥ aux_sym_5201 Ω (aux_sym_5846 l) =
      aux_sym_822 (aux_sym_5846 l).1 ⬝ᵥ Ω *ᵥ aux_sym_822 (aux_sym_5846 l).1 + ((l.1 ⬝ᵥ l.2 : ℤ) : ℂ) := by
    rw [aux_sym_5201, dotProduct_add]; simp [aux_sym_822, aux_sym_5846, dotProduct]
  rw [Prod.fst_add, aux_eq_lem_8917, add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_add,
    aux_eq_lem_1677 h.1 a (aux_sym_5846 l), aux_eq_lem_11395 a (aux_sym_5846 l), e, two_smul, dotProduct_add]
  push_cast; ring

theorem aux_eq_lem_15567 (a : V n) : aux_sym_4578 Ω (-a) = aux_sym_4578 Ω a := by
  simp only [aux_sym_4578, aux_eq_lem_3862, eq_of_complex_lem_79, Prod.fst_neg, aux_eq_lem_16229, neg_dotProduct,
    dotProduct_neg, neg_neg]

theorem aux_sym_4990.aux_eq_lem_3278 (h : aux_sym_4990 Ω) (m : ℕ) (a : V n) :
    aux_sym_317 m Ω a = ex (m ^ 2 * (aux_sym_822 a.1 ⬝ᵥ aux_sym_5201 Ω a)) • aux_sym_7047 m Ω (aux_sym_5201 Ω a) := by
  funext b
  simp only [aux_sym_317, aux_sym_7047, aux_sym_79, aux_sym_4578, Pi.smul_apply, smul_eq_mul]
  have e := aux_eq_lem_1677 h.1 ((m : ℝ) • a) (aux_sym_283 b)
  rw [aux_eq_lem_8190, ← mul_assoc, ← mul_assoc, ← eq_of_complex_lem_376, ← eq_of_complex_lem_376, Prod.fst_add,
    aux_eq_lem_8917, add_dotProduct, dotProduct_add, dotProduct_add, e,
    aux_eq_lem_11395 ((m : ℝ) • a) (aux_sym_283 b), complex_eq_lem_304, Prod.smul_fst, complex_eq_lem_32]
  simp only [dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul, ofReal_natCast]
  congr 2
  push_cast; ring

theorem aux_sym_4990.aux_eq_lem_8871 (h : aux_sym_4990 Ω) {m : ℕ} (hm : Even m) (a : V n) (l : (n → ℤ) × (n → ℤ)) :
    aux_sym_317 m Ω (a + aux_sym_5846 l) = ex (m ^ 2 * sym a (aux_sym_5846 l)) • aux_sym_317 m Ω a := by
  funext b
  have e1 : (m : ℝ) • aux_sym_5846 l = aux_sym_5846 ((m : ℤ) • l) := by
    ext i <;> simp [aux_sym_5846]
  have e2 : (-1 : ℂ) ^ (((m : ℤ) • l).1 ⬝ᵥ ((m : ℤ) • l).2) = 1 := by
    apply Even.neg_one_zpow
    rw [Prod.smul_fst, smul_dotProduct, smul_eq_mul]
    exact (Even.natCast hm).mul_right _
  have aux_sym_7858 := congrFun (h.complex_eq_lem_402 ((m : ℤ) • l)) ((m : ℝ) • a + aux_sym_283 b)
  rw [e2, one_smul, ← e1] at aux_sym_7858
  obtain ⟨N, hN⟩ : ∃ N : ℤ, (m : ℝ) * sym (aux_sym_283 b) (aux_sym_5846 l) = N := by
    rcases Nat.eq_zero_or_pos m with rfl | m0
    · exact ⟨0, by simp⟩
    · have : (m : ℝ) • aux_sym_283 b = aux_sym_5846 (fun i => (b.1 i : ℤ), fun i => (b.2 i : ℤ)) := by
        have : (m : ℝ) ≠ 0 := by positivity
        ext i <;> simp [aux_sym_5846, aux_sym_283] <;> field_simp
      exact ⟨_, by rw [← aux_eq_lem_12879, this, aux_eq_lem_11575]⟩
  simp only [aux_sym_317, aux_sym_79, Pi.smul_apply, smul_eq_mul] at aux_sym_7858 ⊢
  rw [← aux_sym_7858, smul_add, add_right_comm ((m : ℝ) • a), ← mul_assoc, ← mul_assoc, ← eq_of_complex_lem_376,
    ← eq_of_complex_lem_376]
  congr 1
  rw [← mul_one (ex (_ + _ + _)), ← aux_eq_lem_6007 N, ← eq_of_complex_lem_376]
  congr 1
  simp only [aux_eq_lem_12309, aux_eq_lem_12879, aux_eq_lem_5470,
    aux_eq_lem_11395 a (aux_sym_5846 l), aux_eq_lem_11395 (aux_sym_283 b) (aux_sym_5846 l)]
  have : (N : ℂ) = (m : ℂ) * (sym (aux_sym_283 b) (aux_sym_5846 l) : ℝ) := by exact_mod_cast hN.symm
  rw [this]
  push_cast; ring

theorem aux_lem_20540 : Dense {a : V n | IsRat a} := by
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
  · ext i <;> simp [aux_sym_5846] <;> field_simp

end AuxNs2092.K
