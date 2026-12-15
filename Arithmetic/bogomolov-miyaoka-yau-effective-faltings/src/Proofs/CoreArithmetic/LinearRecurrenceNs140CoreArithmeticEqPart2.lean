import Proofs.CoreArithmetic.LinearRecurrenceNs140CoreArithmeticEqPart7

noncomputable section

open Set Filter Topology

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs140
open _root_.Arithmetic2.MilnorWood.Order

variable {P B G : Type} [TopologicalSpace P] [Group G] {K : B → B → G}

private lemma CoreArithmeticNs72.core_arithmetic_eq_lem_302 {x : P → B} {f : P → G} (hf : CoreArithmeticNs72 K x f) (c : G) :
    CoreArithmeticNs72 K x (fun p => f p * c) := fun p =>
  (hf p).mono fun p' hp' => by simp only [hp', mul_assoc]

private lemma CoreArithmeticNs72.comp {Q : Type} [TopologicalSpace Q] {x : P → B} {f : P → G}
    (hf : CoreArithmeticNs72 K x f) {φ : Q → P} (hφ : Continuous φ) : CoreArithmeticNs72 K (x ∘ φ) (f ∘ φ) :=
  fun q => hφ.continuousAt.eventually (hf (φ q))

private lemma CoreArithmeticNs72.core_arithmetic_eq_lem_102 [PreconnectedSpace P] {x : P → B} {f f' : P → G}
    (hf : CoreArithmeticNs72 K x f) (hf' : CoreArithmeticNs72 K x f') {p₀ : P} (h₀ : f p₀ = f' p₀) : f = f' := by
  have hopen : IsOpen {p | f p = f' p} := isOpen_iff_mem_nhds.2 fun p hp =>
    ((hf p).and (hf' p)).mono fun p' h => by
      simp only [mem_ofPred_eq] at hp ⊢
      rw [h.1, h.2, hp]
  have hclosed : IsOpen {p | f p = f' p}ᶜ := isOpen_iff_mem_nhds.2 fun p hp =>
    ((hf p).and (hf' p)).mono fun p' h => by
      simp only [mem_compl_iff, mem_ofPred_eq] at hp ⊢
      rw [h.1, h.2]
      exact fun h' => hp (mul_left_cancel h')
  have huniv := IsClopen.eq_univ ⟨isOpen_compl_iff.1 hclosed, hopen⟩ ⟨p₀, h₀⟩
  funext p
  have hp : p ∈ {p | f p = f' p} := huniv ▸ mem_univ p
  exact hp

private lemma CoreArithmeticNs72.core_arithmetic_eq_of_cont_lem [TopologicalSpace B] [SimplyConnectedSpace P] [LocallyPathConnectedSpace P]
    (hcov : CoreArithmeticStruct136) (hK : IsCoreArithmeticNeZeroPred26 K) {x : P → B} (hx : Continuous x) (p₀ : P) :
    ∃ f : P → G, CoreArithmeticNs72 K x f ∧ f p₀ = 1 := by
  obtain ⟨t, polynomial_rings_iff_lem_290, hnhds⟩ := hcov B G G K hK
  let := t
  obtain ⟨F, ⟨hF₀, h_ne_zero_hyp_1302⟩, -⟩ := polynomial_rings_iff_lem_290.existsUnique_continuousMap_lifts ⟨x, hx⟩ p₀ (x p₀, 1) rfl
  have hfst : ∀ p, (F p).1 = x p := fun p => congrFun h_ne_zero_hyp_1302 p
  refine ⟨fun p => (F p).2, fun p => ?_, by simp [hF₀]⟩
  have h : Tendsto F (𝓝 p) (map (fun x' => (x', K (F p).1 x' • (F p).2)) (𝓝 (F p).1)) := by
    rw [← hnhds]
    exact F.continuous.continuousAt
  filter_upwards [h range_mem_map] with p' hp'
  obtain ⟨x', hx'⟩ := hp'
  have h1 : x' = x p' := by rw [← hfst p', ← hx']
  have h2 : (F p').2 = K (F p).1 x' • (F p).2 := by rw [← hx']
  rw [h2, h1, hfst p, smul_eq_mul]

private lemma ComplexAnalyticNs154.convex_measure_mem_lem_14 {x : ℝ → B} {g g' : G} (h : ComplexAnalyticNs154 K x g) (h' : ComplexAnalyticNs154 K x g') : g = g' := by
  obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46, rfl⟩ := h
  obtain ⟨f', hf', h_ne_zero_hyp_494, rfl⟩ := h'
  rw [hf.core_arithmetic_eq_lem_102 hf' (p₀ := 0) (core_arithmetic_eq_zero_lem_46.trans h_ne_zero_hyp_494.symm)]

private lemma CoreArithmeticNs72.core_arithmetic_eq_lem_20246 {x : ℝ → B} (hx : Function.Periodic x (2 * Real.pi)) {f : ℝ → G}
    (hf : CoreArithmeticNs72 K x f) (core_arithmetic_eq_zero_lem_46 : f 0 = 1) (θ : ℝ) :
    f (θ + 2 * Real.pi) = f θ * f (2 * Real.pi) := by
  have h := hf.comp (continuous_add_const (2 * Real.pi))
  rw [show (x ∘ fun θ => θ + 2 * Real.pi) = x from funext hx] at h
  have := h.core_arithmetic_eq_lem_102 (hf.core_arithmetic_eq_lem_302 (f (2 * Real.pi))) (p₀ := 0) (by simp [core_arithmetic_eq_zero_lem_46])
  exact congrFun this θ

private lemma CoreArithmeticNs72.core_arithmetic_eq_lem_11872 {x : ℝ → B} (hx : Function.Periodic x (2 * Real.pi))
    {f : ℝ → G} (hf : CoreArithmeticNs72 K x f) (core_arithmetic_eq_zero_lem_46 : f 0 = 1) (n : ℤ) :
    f (n * (2 * Real.pi)) = f (2 * Real.pi) ^ n := by
  refine Int.induction_on n (by simp [core_arithmetic_eq_zero_lem_46]) (fun i ih => ?_) (fun i ih => ?_)
  · rw [Int.cast_add, Int.cast_one, add_mul, one_mul, hf.core_arithmetic_eq_lem_20246 hx core_arithmetic_eq_zero_lem_46, ih, zpow_add_one]
  · have h := hf.core_arithmetic_eq_lem_20246 hx core_arithmetic_eq_zero_lem_46 (((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi))
    have e : ((-(i : ℤ) - 1 : ℤ) : ℝ) * (2 * Real.pi) + 2 * Real.pi =
        ((-(i : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
    rw [e, ih] at h
    rw [zpow_sub_one, h, mul_inv_cancel_right]

theorem core_arithmetic_eq_lem_9564 : IsCoreArithmeticEqPred1316 := by
  intro hcov B G _ _ K hK
  refine ⟨fun x hx => ⟨?_, ?_⟩, ?_⟩
  · obtain ⟨f, hf, core_arithmetic_eq_zero_lem_46⟩ := CoreArithmeticNs72.core_arithmetic_eq_of_cont_lem hcov hK hx (0 : ℝ)
    exact ⟨f (2 * Real.pi), ⟨f, hf, core_arithmetic_eq_zero_lem_46, rfl⟩, fun g' h' => h'.convex_measure_mem_lem_14 ⟨f, hf, core_arithmetic_eq_zero_lem_46, rfl⟩⟩
  · rintro g hper ⟨f, hf, core_arithmetic_eq_zero_lem_46, rfl⟩ n
    exact ⟨fun θ => f (n * θ), hf.comp (continuous_const_mul _), by simp [core_arithmetic_eq_zero_lem_46],
      hf.core_arithmetic_eq_lem_11872 hper core_arithmetic_eq_zero_lem_46 n⟩
  · rintro x g g' hx hp1 hp2 ⟨f1, hf1, h_le_hyp_7420, rfl⟩ ⟨f2, hf2, h_step_hyp_49850, rfl⟩
    obtain ⟨φ, hφ, h_ne_zero_hyp_34⟩ := CoreArithmeticNs72.core_arithmetic_eq_of_cont_lem hcov hK hx ((0, 0) : ℝ × ℝ)
    have r1 : φ (2 * Real.pi, 0) = f1 (2 * Real.pi) := congrFun
      ((hφ.comp (continuous_id.prodMk continuous_const : Continuous fun θ : ℝ => (θ, (0 : ℝ)))).core_arithmetic_eq_lem_102
        hf1 (p₀ := 0) (by simp [h_ne_zero_hyp_34, h_le_hyp_7420])) _
    have r2 : φ (0, 2 * Real.pi) = f2 (2 * Real.pi) := congrFun
      ((hφ.comp (continuous_const.prodMk continuous_id : Continuous fun θ : ℝ => ((0 : ℝ), θ))).core_arithmetic_eq_lem_102
        hf2 (p₀ := 0) (by simp [h_ne_zero_hyp_34, h_step_hyp_49850])) _
    have shift : ∀ c : ℝ × ℝ, Function.Periodic x c → ∀ q, φ (q + c) = φ q * φ c := by
      intro c hc q
      have h := hφ.comp (continuous_add_const c)
      rw [show (x ∘ fun q => q + c) = x from funext hc] at h
      exact congrFun (h.core_arithmetic_eq_lem_102 (hφ.core_arithmetic_eq_lem_302 (φ c)) (p₀ := 0) (by simp; exact h_ne_zero_hyp_34)) q
    have d1 : φ (2 * Real.pi, 2 * Real.pi) = f2 (2 * Real.pi) * f1 (2 * Real.pi) := by
      have := shift _ hp1 (0, 2 * Real.pi)
      rw [Prod.mk_add_mk, zero_add, add_zero] at this
      rw [this, r1, r2]
    have d2 : φ (2 * Real.pi, 2 * Real.pi) = f1 (2 * Real.pi) * f2 (2 * Real.pi) := by
      have := shift _ hp2 (2 * Real.pi, 0)
      rw [Prod.mk_add_mk, zero_add, add_zero] at this
      rw [this, r1, r2]
    refine ⟨d2.symm.trans d1, fun θ => φ (θ, θ),
      hφ.comp (continuous_id.prodMk continuous_id : Continuous fun θ : ℝ => (θ, θ)), ?_, d1⟩
    exact h_ne_zero_hyp_34

end Arithmetic2.MilnorWood.LinearRecurrenceNs140
