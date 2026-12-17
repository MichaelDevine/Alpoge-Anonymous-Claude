import Proofs.Measure.MeasureIntegralMvpoly13

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.AuxNs362

namespace ConvexMeasureNs2
open Complex
open scoped Real

theorem aux_iff_lem_192 (Λ : Type) [Finite Λ] [AddAction ℤ Λ] : ∃ (k : ℕ) (y : Fin k → Λ) (e : Fin k → ℕ),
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

def aux_decl_892 (r : ℝ) : Set ℂ := {w | w.re < Real.log r}

theorem complex_dist_iff_lem_2 (hr : 0 < r) {w : ℂ} : exp w ∈ ball (0 : ℂ) r \ {0} ↔ w ∈ aux_decl_892 r := by
  simp [aux_decl_892, norm_exp, Real.lt_log_iff_exp_lt hr, exp_ne_zero]

theorem iff_of_complex_lem_3 (w : ℂ) (m : ℤ) : w + m * (2 * π * I) ∈ aux_decl_892 r ↔ w ∈ aux_decl_892 r := by
  simp [aux_decl_892]

def AuxNs1031 (q : Y → ℂ) (r : ℝ) (y₀ : Y) (G : ℂ → Y) : Prop :=
  ContinuousOn G (aux_decl_892 r) ∧ (∀ w ∈ aux_decl_892 r, q (G w) = exp w) ∧ ∀ w ∉ aux_decl_892 r, G w = y₀

theorem eq_of_complex_dist_lem_6 (hr : 0 < r) (hq : IsCoveringMapOn q (ball 0 r \ {0})) (y₀ : Y) {w : ℂ}
    (hw : w ∈ aux_decl_892 r) {x : Y} (hx : q x = exp w) : ∃! G, AuxNs1031 q r y₀ G ∧ G w = x := by
  classical
  have hc : Convex ℝ (aux_decl_892 r) := convex_halfSpace_re_lt _
  have := hc.contractibleSpace ⟨w, hw⟩
  have := hc.locallyPathConnectedSpace
  obtain ⟨F, ⟨h0, hF⟩, hu⟩ := hq.existsUnique_continuousMap_lifts (A := aux_decl_892 r)
    ⟨fun a => exp a, by fun_prop⟩ (a₀ := ⟨w, hw⟩) hx fun a => (complex_dist_iff_lem_2 hr).2 a.2
  refine ⟨fun v => if h : v ∈ aux_decl_892 r then F ⟨v, h⟩ else y₀, ⟨⟨?_, fun v aux_sym_6589 => ?_, fun v aux_sym_6589 => ?_⟩, ?_⟩, ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact F.continuous.congr fun a => by simp [a.2]
  · simpa [aux_sym_6589] using congrFun hF ⟨v, aux_sym_6589⟩
  · simp [aux_sym_6589]
  · simp [hw, h0]
  · rintro G ⟨⟨h1, h2, h3⟩, h4⟩
    have hG := hu ⟨(aux_decl_892 r).domRestrict G, h1.domRestrict⟩ ⟨h4, funext fun a => h2 a a.2⟩
    funext v
    by_cases aux_sym_6589 : v ∈ aux_decl_892 r
    · simp [aux_sym_6589, ← hG]
    · simp [aux_sym_6589, h3 v aux_sym_6589]

theorem AuxNs1031.shift (hG : AuxNs1031 q r y₀ G) (m : ℤ) : AuxNs1031 q r y₀ fun w => G (w + m * (2 * π * I)) :=
  ⟨hG.1.comp (by fun_prop) fun w hw => (iff_of_complex_lem_3 w m).2 hw,
    fun w hw => by rw [hG.2.1 _ ((iff_of_complex_lem_3 w m).2 hw), exp_add, exp_int_mul_two_pi_mul_I, mul_one],
    fun w hw => hG.2.2 _ fun h => hw ((iff_of_complex_lem_3 w m).1 h)⟩

instance h_step_14930 : AddAction ℤ {G // AuxNs1031 q r y₀ G} where
  vadd m G := ⟨fun w => G.1 (w + m * (2 * π * I)), G.2.shift m⟩
  zero_vadd G := Subtype.ext (funext fun w => congrArg G.1 (by simp))
  add_vadd m n G := Subtype.ext (funext fun w => congrArg G.1 (by push_cast; ring))

theorem eq_of_complex_lem_5 (m : ℤ) (G : {G // AuxNs1031 q r y₀ G}) (w : ℂ) : (m +ᵥ G).1 w = G.1 (w + m * (2 * π * I)) := rfl

theorem of_complex_dist_lem_7 (hr : 0 < r) (hq : IsCoveringMapOn q (ball 0 r \ {0}))
    (hf : ∀ z ∈ ball (0 : ℂ) r \ {0}, (q ⁻¹' {z}).Finite) (y₀ : Y) : Finite {G // AuxNs1031 q r y₀ G} := by
  have hw : ((Real.log r - 1 : ℝ) : ℂ) ∈ aux_decl_892 r := by
    rw [aux_decl_892, mem_ofPred_eq, ofReal_re]
    exact sub_one_lt _
  have := (hf _ ((complex_dist_iff_lem_2 hr).2 hw)).to_subtype
  refine Finite.of_injective (fun G => (⟨G.1 _, G.2.2.1 _ hw⟩ : q ⁻¹' {exp ((Real.log r - 1 : ℝ) : ℂ)}))
    fun G G' h => Subtype.ext ?_
  exact (eq_of_complex_dist_lem_6 hr hq y₀ hw (G.2.2.1 _ hw)).unique ⟨G.2, rfl⟩ ⟨G'.2, (congrArg Subtype.val h).symm⟩

theorem exp_log_eq_of_complex_lem (e : ℕ) {s : ℂ} (hs : s ≠ 0) : exp (e * log s) = s ^ e := by rw [exp_nat_mul, exp_log hs]

theorem log_mem_of_complex_lem (hr : 0 < r) {e : ℕ} {s : ℂ} (hs : s ∈ complexNormDef_42 e r) : e * log s ∈ aux_decl_892 r := by
  rw [← complex_dist_iff_lem_2 hr, exp_log_eq_of_complex_lem e hs.1]
  exact ⟨by simpa using hs.2, pow_ne_zero _ hs.1⟩

omit [TopologicalSpace Y] in
theorem exp_log_eq_of_complex_lem_2 {e : ℕ} (hp : ∀ (n : ℤ) (w : ℂ), G (w + (e * n : ℤ) * (2 * π * I)) = G w) (w : ℂ) :
    G (e * log (exp w)) = G (e * w) := by
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 (exp_log (exp_ne_zero w))
  rw [hn, ← hp n (e * w)]
  congr 1
  push_cast
  ring

theorem continuous_log_of_complex_lem (hr : 0 < r) (hG : ContinuousOn G (aux_decl_892 r)) {e : ℕ}
    (hp : ∀ (n : ℤ) (w : ℂ), G (w + (e * n : ℤ) * (2 * π * I)) = G w) :
    ContinuousOn (fun s => G (e * log s)) (complexNormDef_42 e r) := by
  intro s hs
  have ho : IsOpen (aux_decl_892 r) := isOpen_lt continuous_re continuous_const
  have h1 : ContinuousAt (fun w => G (e * w)) (log s) :=
    ContinuousAt.comp (g := G) (hG.continuousAt (ho.mem_nhds (log_mem_of_complex_lem hr hs))) (by fun_prop)
  refine ContinuousAt.continuousWithinAt ?_
  have h2 : map exp (𝓝 (log s)) = 𝓝 s := by
    rw [isOpenMap_exp.map_nhds_eq continuous_exp.continuousAt, exp_log hs.1]
  rw [ContinuousAt, ← h2, tendsto_map'_iff]
  exact Tendsto.congr (fun w => (exp_log_eq_of_complex_lem_2 hp w).symm) h1

end ConvexMeasureNs2

open ConvexMeasureNs2 Complex in
theorem aux_lem_13743 : AuxNs2580 := by
  intro Y _ q r hr hq hf
  cases isEmpty_or_nonempty Y with
  | inl h => exact ⟨0, Fin.elim0, Fin.elim0, fun i => i.elim0, fun x => h.elim x⟩
  | inr h =>
  obtain ⟨y₀⟩ := h
  have := of_complex_dist_lem_7 hr hq hf y₀
  obtain ⟨k, y, e, he, hy⟩ := aux_iff_lem_192 {G // AuxNs1031 q r y₀ G}
  have hp : ∀ i (n : ℤ) (w : ℂ), (y i).1 (w + (e i * n : ℤ) * (2 * Real.pi * I)) = (y i).1 w := fun i n w => by
    rw [← eq_of_complex_lem_5, ((he i).2 _).2 (dvd_mul_right _ _)]
  have hq' : ∀ i, ∀ s ∈ complexNormDef_42 (e i) r, q ((y i).1 (e i * log s)) = s ^ e i := fun i s hs => by
    rw [(y i).2.2.1 _ (log_mem_of_complex_lem hr hs), exp_log_eq_of_complex_lem _ hs.1]
  refine ⟨k, e, fun i s => (y i).1 (e i * log s), fun i => ⟨(he i).1, continuous_log_of_complex_lem hr (y i).2.1 (hp i),
    hq' i⟩, fun x hx => existsUnique_of_exists_of_unique ?_ ?_⟩
  · have hx0 : exp (log (q x)) = q x := exp_log hx.2
    obtain ⟨G, ⟨hG, h_step_48548⟩, -⟩ := eq_of_complex_dist_lem_6 hr hq y₀ ((complex_dist_iff_lem_2 hr).1 (hx0.symm ▸ hx)) hx0.symm
    obtain ⟨i, ⟨m, hm⟩, -⟩ := hy ⟨G, hG⟩
    have he0 : (e i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (he i).1.ne'
    refine ⟨(i, exp ((log (q x) + m * (2 * Real.pi * I)) / e i)), ⟨exp_ne_zero _, ?_⟩, ?_⟩
    · rw [← norm_pow, ← exp_nat_mul, mul_div_cancel₀ _ he0, exp_add, exp_int_mul_two_pi_mul_I, mul_one, hx0]
      simpa using hx.1
    · dsimp only
      rw [exp_log_eq_of_complex_lem_2 (hp i), mul_div_cancel₀ _ he0, ← eq_of_complex_lem_5, hm]
      exact h_step_48548
  · rintro ⟨i, s⟩ ⟨j, t⟩ ⟨hs, hsx⟩ ⟨ht, htx⟩
    dsimp only at hs hsx ht htx
    have hst : exp (e j * log t) = exp (e i * log s) := by
      rw [exp_log_eq_of_complex_lem _ hs.1, exp_log_eq_of_complex_lem _ ht.1, ← hq' i s hs, ← hq' j t ht, hsx, htx]
    obtain ⟨m, hm⟩ := exp_eq_exp_iff_exists_int.1 hst
    have hw := log_mem_of_complex_lem hr hs
    have hij : m +ᵥ y j = y i := Subtype.ext <|
      (eq_of_complex_dist_lem_6 hr hq y₀ hw ((y i).2.2.1 _ hw)).unique
        ⟨(m +ᵥ y j).2, by rw [eq_of_complex_lem_5, ← hm, htx, hsx]⟩ ⟨(y i).2, rfl⟩
    obtain rfl : j = i := (hy (y i)).unique ⟨m, hij⟩ ⟨0, zero_vadd _ _⟩
    obtain ⟨n, rfl⟩ := ((he j).2 m).1 hij
    have he0 : (e j : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (he j).1.ne'
    have hl : log t = log s + n * (2 * Real.pi * I) := mul_left_cancel₀ he0 (by rw [hm]; push_cast; ring)
    rw [← exp_log hs.1, ← exp_log ht.1, hl, exp_add, exp_int_mul_two_pi_mul_I, mul_one]

end aux_sym_5167.aux_sym_7962.AuxNs362
