import Proofs.PolynomialRings.MatrixLinearNs116SchemesCurvesNs708

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace Arithmetic2.MilnorWood.MatrixLinearNs116

namespace ConvexMeasureNs2116
open Complex
open scoped Real

theorem convex_measure_eq_lem_652 (Λ : Type) [Finite Λ] [AddAction ℤ Λ] : ∃ (k : ℕ) (y : Fin k → Λ) (e : Fin k → ℕ),
    (∀ i, 0 < e i ∧ ∀ m : ℤ, m +ᵥ y i = y i ↔ (e i : ℤ) ∣ m) ∧ ∀ x, ∃! i, ∃ m : ℤ, m +ᵥ y i = x := by
  obtain ⟨k, ⟨ε⟩⟩ := Finite.exists_equiv_fin (AddAction.orbitRel.Quotient ℤ Λ)
  have hp : ∀ (y : Λ) (m : ℤ), m +ᵥ y = y ↔ (AddAction.period (1 : ℤ) y : ℤ) ∣ m := fun y m => by
    rw [← AddAction.zsmul_vadd_eq_iff_period_dvd, zsmul_eq_mul, mul_one, Int.cast_id]
  refine ⟨k, fun i => (ε.symm i).out, fun i => AddAction.period (1 : ℤ) (ε.symm i).out, fun i => ⟨?_, hp _⟩,
    fun x => ⟨ε (Quotient.mk _ x), ?_, ?_⟩⟩
  · obtain ⟨a, b, hab, h⟩ := Finite.exists_ne_map_eq_of_infinite fun m : ℤ => m +ᵥ (ε.symm i).out
    have h' : (-b + a) +ᵥ (ε.symm i).out = (ε.symm i).out := by rw [add_vadd, h, neg_vadd_vadd]
    refine Nat.pos_of_ne_zero fun h0 => hab ?_
    dsimp only at h0
    rw [hp, h0, Nat.cast_zero, zero_dvd_iff] at h'
    omega
  · simp only [Equiv.symm_apply_apply]
    exact AddAction.orbitRel_apply.1 (Quotient.exact (Quotient.out_eq (Quotient.mk _ x)).symm)
  · rintro i ⟨m, hm⟩
    rw [← ε.symm_apply_eq, ← Quotient.out_eq (ε.symm i)]
    exact (Quotient.sound (AddAction.orbitRel_apply.2 ⟨m, hm⟩)).symm

variable {Y : Type} [TopologicalSpace Y] {q : Y → ℂ} {r : ℝ} {y₀ : Y} {G : ℂ → Y}

def convex_measure_prop_of_has_deriv_lem (r : ℝ) : Set ℂ := {w | w.re < Real.log r}

theorem convex_measure_iff_lem_236 (hr : 0 < r) {w : ℂ} : exp w ∈ ball (0 : ℂ) r \ {0} ↔ w ∈ convex_measure_prop_of_has_deriv_lem r := by
  simp [convex_measure_prop_of_has_deriv_lem, norm_exp, Real.lt_log_iff_exp_lt hr, exp_ne_zero]

theorem convex_measure_iff_lem_24 (w : ℂ) (m : ℤ) : w + m * (2 * π * I) ∈ convex_measure_prop_of_has_deriv_lem r ↔ w ∈ convex_measure_prop_of_has_deriv_lem r := by
  simp [convex_measure_prop_of_has_deriv_lem]

def ConvexMeasureNs256 (q : Y → ℂ) (r : ℝ) (y₀ : Y) (G : ℂ → Y) : Prop :=
  ContinuousOn G (convex_measure_prop_of_has_deriv_lem r) ∧ (∀ w ∈ convex_measure_prop_of_has_deriv_lem r, q (G w) = exp w) ∧ ∀ w ∉ convex_measure_prop_of_has_deriv_lem r, G w = y₀

theorem convex_measure_exists_lem_316 (hr : 0 < r) (hq : IsCoveringMapOn q (ball 0 r \ {0})) (y₀ : Y) {w : ℂ}
    (hw : w ∈ convex_measure_prop_of_has_deriv_lem r) {x : Y} (hx : q x = exp w) : ∃! G, ConvexMeasureNs256 q r y₀ G ∧ G w = x := by
  classical
  have hc : Convex ℝ (convex_measure_prop_of_has_deriv_lem r) := convex_halfSpace_re_lt _
  have := hc.contractibleSpace ⟨w, hw⟩
  have := hc.locallyPathConnectedSpace
  obtain ⟨F, ⟨h0, hF⟩, hu⟩ := hq.existsUnique_continuousMap_lifts (A := convex_measure_prop_of_has_deriv_lem r)
    ⟨fun a => exp a, by fun_prop⟩ (a₀ := ⟨w, hw⟩) hx fun a => (convex_measure_iff_lem_236 hr).2 a.2
  refine ⟨fun v => if h : v ∈ convex_measure_prop_of_has_deriv_lem r then F ⟨v, h⟩ else y₀, ⟨⟨?_, fun v core_arithmetic_eq_lem_15176 => ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩, ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun a => by simp [a.2]
  · simpa [core_arithmetic_eq_lem_15176] using congrFun hF ⟨v, core_arithmetic_eq_lem_15176⟩
  · simp [core_arithmetic_eq_lem_15176]
  · simp [hw, h0]
  · rintro G ⟨⟨h1, h2, h3⟩, h4⟩
    have hG := hu ⟨(convex_measure_prop_of_has_deriv_lem r).domRestrict G, h1.domRestrict⟩ ⟨h4, funext fun a => h2 a a.2⟩
    funext v
    by_cases core_arithmetic_eq_lem_15176 : v ∈ convex_measure_prop_of_has_deriv_lem r
    · simp [core_arithmetic_eq_lem_15176, ← hG]
    · simp [core_arithmetic_eq_lem_15176, h3 v core_arithmetic_eq_lem_15176]

theorem ConvexMeasureNs256.shift (hG : ConvexMeasureNs256 q r y₀ G) (m : ℤ) : ConvexMeasureNs256 q r y₀ fun w => G (w + m * (2 * π * I)) :=
  ⟨hG.1.comp (by fun_prop) fun w hw => (convex_measure_iff_lem_24 w m).2 hw,
    fun w hw => by rw [hG.2.1 _ ((convex_measure_iff_lem_24 w m).2 hw), exp_add, exp_int_mul_two_pi_mul_I, mul_one],
    fun w hw => hG.2.2 _ fun h => hw ((convex_measure_iff_lem_24 w m).1 h)⟩

instance h_step_hyp_16936 : AddAction ℤ {G // ConvexMeasureNs256 q r y₀ G} where
  vadd m G := ⟨fun w => G.1 (w + m * (2 * π * I)), G.2.shift m⟩
  zero_vadd G := Subtype.ext (funext fun w => congrArg G.1 (by simp))
  add_vadd m n G := Subtype.ext (funext fun w => congrArg G.1 (by push_cast; ring))

theorem convex_measure_lt_lem (m : ℤ) (G : {G // ConvexMeasureNs256 q r y₀ G}) (w : ℂ) : (m +ᵥ G).1 w = G.1 (w + m * (2 * π * I)) := rfl

theorem convex_measure_finite_lem_8 (hr : 0 < r) (hq : IsCoveringMapOn q (ball 0 r \ {0}))
    (hf : ∀ z ∈ ball (0 : ℂ) r \ {0}, (q ⁻¹' {z}).Finite) (y₀ : Y) : Finite {G // ConvexMeasureNs256 q r y₀ G} := by
  have hw : ((Real.log r - 1 : ℝ) : ℂ) ∈ convex_measure_prop_of_has_deriv_lem r := by
    rw [convex_measure_prop_of_has_deriv_lem, mem_ofPred_eq, ofReal_re]
    exact sub_one_lt _
  have := (hf _ ((convex_measure_iff_lem_236 hr).2 hw)).to_subtype
  refine Finite.of_injective (fun G => (⟨G.1 _, G.2.2.1 _ hw⟩ : q ⁻¹' {exp ((Real.log r - 1 : ℝ) : ℂ)}))
    fun G G' h => Subtype.ext ?_
  exact (convex_measure_exists_lem_316 hr hq y₀ hw (G.2.2.1 _ hw)).unique ⟨G.2, rfl⟩ ⟨G'.2, (congrArg Subtype.val h).symm⟩

theorem convex_measure_lt_lem_134 (e : ℕ) {s : ℂ} (hs : s ≠ 0) : exp (e * log s) = s ^ e := by rw [exp_nat_mul, exp_log hs]

theorem convex_measure_mem_lem_192 (hr : 0 < r) {e : ℕ} {s : ℂ} (hs : s ∈ IsNormAbsNeZeroPred2 e r) : e * log s ∈ convex_measure_prop_of_has_deriv_lem r := by
  rw [← convex_measure_iff_lem_236 hr, convex_measure_lt_lem_134 e hs.1]
  exact ⟨by simpa using hs.2, pow_ne_zero _ hs.1⟩

omit [TopologicalSpace Y] in
theorem convex_measure_eq_lem_3090 {e : ℕ} (hp : ∀ (n : ℤ) (w : ℂ), G (w + (e * n : ℤ) * (2 * π * I)) = G w) (w : ℂ) :
    G (e * log (exp w)) = G (e * w) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero w))
  rw [hn, ← hp n (e * w)]
  congr 1
  push_cast
  ring

theorem cont_eq_lem_232 (hr : 0 < r) (hG : ContinuousOn G (convex_measure_prop_of_has_deriv_lem r)) {e : ℕ}
    (hp : ∀ (n : ℤ) (w : ℂ), G (w + (e * n : ℤ) * (2 * π * I)) = G w) :
    ContinuousOn (fun s => G (e * log s)) (IsNormAbsNeZeroPred2 e r) := by
  intro s hs
  have ho : IsOpen (convex_measure_prop_of_has_deriv_lem r) := isOpen_lt continuous_re continuous_const
  have h1 : ContinuousAt (fun w => G (e * w)) (log s) :=
    ContinuousAt.comp (g := G) (hG.continuousAt (ho.mem_nhds (convex_measure_mem_lem_192 hr hs))) (by fun_prop)
  refine ContinuousAt.continuousWithinAt ?_
  have h2 : map exp (𝓝 (log s)) = 𝓝 s := by
    rw [isOpenMap_exp.map_nhds_eq continuous_exp.continuousAt, exp_log hs.1]
  rw [ContinuousAt, ← h2, tendsto_map'_iff]
  exact Tendsto.congr (fun w => (convex_measure_eq_lem_3090 hp w).symm) h1

end ConvexMeasureNs2116

open ConvexMeasureNs2116 Complex in
theorem abs_eq_lem_652 : ComplexAnalyticNs68 := by
  intro Y _ q r hr hq hf
  cases isEmpty_or_nonempty Y with
  | inl h => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun x => h.elim x⟩
  | inr h =>
  obtain ⟨y₀⟩ := h
  have := convex_measure_finite_lem_8 hr hq hf y₀
  obtain ⟨k, y, e, he, hy⟩ := convex_measure_eq_lem_652 {G // ConvexMeasureNs256 q r y₀ G}
  have hp : ∀ i (n : ℤ) (w : ℂ), (y i).1 (w + (e i * n : ℤ) * (2 * Real.pi * I)) = (y i).1 w := fun i n w => by
    rw [← convex_measure_lt_lem, ((he i).2 _).2 (dvd_mul_right _ _)]
  have hq' : ∀ i, ∀ s ∈ IsNormAbsNeZeroPred2 (e i) r, q ((y i).1 (e i * log s)) = s ^ e i := fun i s hs => by
    rw [(y i).2.2.1 _ (convex_measure_mem_lem_192 hr hs), convex_measure_lt_lem_134 _ hs.1]
  refine ⟨k, e, fun i s => (y i).1 (e i * log s), fun i => ⟨(he i).1, cont_eq_lem_232 hr (y i).2.1 (hp i),
    hq' i⟩, fun x hx => existsUnique_of_exists_of_unique ?_ ?_⟩
  · have hx0 : exp (log (q x)) = q x := exp_log hx.2
    obtain ⟨G, ⟨hG, h_ne_zero_hyp_1812⟩, -⟩ := convex_measure_exists_lem_316 hr hq y₀ ((convex_measure_iff_lem_236 hr).1 (hx0.symm ▸ hx)) hx0.symm
    obtain ⟨i, ⟨m, hm⟩, -⟩ := hy ⟨G, hG⟩
    have he0 : (e i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (he i).1.ne'
    refine ⟨(i, exp ((log (q x) + m * (2 * Real.pi * I)) / e i)), ⟨exp_ne_zero _, ?_⟩, ?_⟩
    · rw [← norm_pow, ← exp_nat_mul, mul_div_cancel₀ _ he0, exp_add, exp_int_mul_two_pi_mul_I, mul_one, hx0]
      simpa using hx.1
    · dsimp only
      rw [convex_measure_eq_lem_3090 (hp i), mul_div_cancel₀ _ he0, ← convex_measure_lt_lem, hm]
      exact h_ne_zero_hyp_1812
  · rintro ⟨i, s⟩ ⟨j, t⟩ ⟨hs, hsx⟩ ⟨ht, htx⟩
    dsimp only at hs hsx ht htx
    have hst : exp (e j * log t) = exp (e i * log s) := by
      rw [convex_measure_lt_lem_134 _ hs.1, convex_measure_lt_lem_134 _ ht.1, ← hq' i s hs, ← hq' j t ht, hsx, htx]
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 hst
    have hw := convex_measure_mem_lem_192 hr hs
    have hij : m +ᵥ y j = y i := Subtype.ext <|
      (convex_measure_exists_lem_316 hr hq y₀ hw ((y i).2.2.1 _ hw)).unique
        ⟨(m +ᵥ y j).2, by rw [convex_measure_lt_lem, ← hm, htx, hsx]⟩ ⟨(y i).2, rfl⟩
    obtain rfl : j = i := (hy (y i)).unique ⟨m, hij⟩ ⟨0, zero_vadd _ _⟩
    obtain ⟨n, rfl⟩ := ((he j).2 m).1 hij
    have he0 : (e j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (he j).1.ne'
    have hl : log t = log s + n * (2 * Real.pi * I) := mul_left_cancel₀ he0 (by rw [hm]; push_cast; ring)
    rw [← exp_log hs.1, ← exp_log ht.1, hl, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

end Arithmetic2.MilnorWood.MatrixLinearNs116
