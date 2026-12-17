module

public import Proofs.Measure.MeasurableMeasureCoprimeLe

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs1506
open AuxNs6363 AuxNs594

variable {R : AuxNs6363} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]

theorem tendsto_nhds_lem_64 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_filter_lem_9

theorem eventually_filter_le_lem_10 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) :=
  (Real.tendsto_log_atTop.comp tendsto_filter_lem_9).eventually_ge_atTop 1

theorem eventually_filter_le_lem_88 {z : ℕ → ℝ} (hz : R.AuxNs2477 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, eventually_filter_le_lem_10, eventually_filter_lt_lem_3] with i h₁ h₂ aux_sym_5952
  rw [← Real.log_le_iff_le_exp aux_sym_5952]
  rw [logDef_34] at h₁
  nlinarith

theorem aux_lem_10201 {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.AuxNs2477 x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.AuxNs803 fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine AuxNs803.add (AuxNs803.add ?_ (exp_of_eventually_filter_lem (h.mono fun _ h => h.2.1))) (exp_of_eventually_filter_lem ?_)
  · refine of_eventually_filter_lem_45 (aux_lem_21035 4) (fun i => by positivity) ?_
    filter_upwards [h, eventually_filter_le_lem_88 hx, eventually_filter_lt_lem_3] with i h hx aux_sym_5952
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    have h₁ : R.J i * (a i * Real.exp (y i) / c i) ≤ Real.exp (x i) := by
      rw [← mul_div_assoc, div_le_iff₀' hc]
      exact h.2.2
    rw [div_le_div_iff₀ (Real.exp_pos _) aux_sym_5952]
    linarith
  · filter_upwards [h, eventually_filter_le_lem_88 hx] with i h hx
    have hc : (0 : ℝ) < c i := by exact_mod_cast h.1
    rw [Real.exp_add, Real.exp_log hc]
    gcongr

theorem measure_prod_eq_lem_2 (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (aux_sym_8036 : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun aux_sym_8036
  rw [(indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable).1 h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem log_of_coprime_eventually_lem {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ} (h : R.AuxNs212 Z z) {α γ : σ} (aux_sym_8036 : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.AuxNs2477 fun i => z α i + Real.log (c i)) :
    R.AuxNs131 (aux_sym_2745 c • Z α + aux_sym_2745 a • Z γ) fun i => z α i + Real.log (c i) := by
  refine aux_lem_29109 (fun i => ((h.1 α i).aux_sym_352 (h.1 γ i)).comp fun v => c i * v.1 + a i * v.2) hs ?_
  refine ((h.measure_of_measurable_lem_3 fun i v => (c i : ℤ) * v α + a i * v γ).add (aux_lem_10201 (h.2.1 α) hc)).mono'
    (Eventually.of_forall fun _ => le_of_measure_lem_10 _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  refine (aux_le_lem_5041 _ _ _).trans (add_le_add le_rfl ?_)
  have := exp_log_le_of_coprime_lem_2 (z α i) (z γ i) hc.1 hac
  rwa [← measure_prod_eq_lem_2 (fun α => aux_decl_805 (z α i)) aux_sym_8036, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    at this

theorem of_tendsto_nhds_lem_28 {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.AuxNs408 (aux_sym_2745 Q)) (hQ : Q = 1 ∨ R.aux_decl_53 (fun i => Real.log (Q i)) < t) :
    R.AuxNs803 fun i => aux_sym_5955 ((aux_decl_805 (z i)).map fun x => x % (Q i : ℤ)) (measureDef_15 (Q i)) := by
  rcases hQ with hQ | hQ
  · simp only [hQ, Pi.one_apply, Nat.cast_one, eq_of_measure_lem, eq_zero_of_measure_lem_2]
    exact aux_lem_31535
  refine (exp_of_eventually_filter_lem ?_).mono (fun _ => le_of_measure_lem_10 _ _) fun i => exp_le_lem_286 _ (h1 i)
  have h₁ := tendsto_nhds_lem_64.add hE.tendsto_filter_lem_8.1
  rw [zero_add] at h₁
  filter_upwards [h₁.eventually_lt hz hQ, eventually_filter_lt_lem_3] with i hi aux_sym_5952
  have h_step_17208 : (0 : ℝ) < Q i := by exact_mod_cast h1 i
  rw [← add_div, div_lt_div_iff_of_pos_right aux_sym_5952, ← Real.log_mul aux_sym_5952.ne' h_step_17208.ne'] at hi
  exact ((Real.log_lt_iff_lt_exp (mul_pos aux_sym_5952 h_step_17208)).1 hi).le

theorem of_tendsto_eventually_lem_5 {X Y : κ → auxDef_6683} {W : τ → auxDef_6683} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.AuxNs212 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.aux_sym_3254 (Sum.elim (fun k => aux_sym_2745 u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.aux_decl_53 (w β))) := by
  intro Q h1 hE hQ
  have h_step_48525 : ∀ s i, (1 : ℤ) ≤ Q s i := fun s i => by exact_mod_cast h1 s i
  let φ : ℕ → κ → ℤ × ℤ → ℤ × ℤ := fun i k v => ((u i * v.1 + v.2) % Q (.inl k) i, v.1 % Q (.inr (.inl k)) i)
  let ψ : ℕ → τ → ℤ → ℤ := fun i β v => v % Q (.inr (.inr β)) i
  have h_step_16059 : ∀ k, R.AuxNs803 fun i => aux_sym_5955 (((aux_decl_805 (x i)).prod (aux_decl_805 (y i))).map (φ i k))
      ((measureDef_15 (Q (.inl k) i)).prod (measureDef_15 (Q (.inr (.inl k)) i))) := fun k => by
    have hx : R.AuxNs2477 x := h.2.1 (.inl k)
    refine ((aux_lem_10201 (a := fun _ => 1) hx hu).add ((of_tendsto_nhds_lem_28 ht (h1 (.inl k)) (hE _) (hQ _)).add
      (of_tendsto_nhds_lem_28 ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))).mono' (Eventually.of_forall fun _ => le_of_measure_lem_10 _ _) ?_
    filter_upwards [hu] with i hu using exp_log_le_lem_20 _ _ hu.1 (h_step_48525 _ _) (h_step_48525 _ _)
  have hW : ∀ β, R.AuxNs803 fun i => aux_sym_5955 ((aux_decl_805 (w β i)).map (ψ i β)) (measureDef_15 (Q (.inr (.inr β)) i)) := fun β =>
    have hw : R.AuxNs2477 (w β) := h.2.1 (.inr (.inr β))
    of_tendsto_nhds_lem_28 hw.tendsto_nhds_lem_8 (h1 _) (hE _) (hQ (.inr (.inr β)))
  have aux_sym_5060 := h.measure_of_measurable_lem_3 fun i v =>
    aux_sym_229 (fun k => φ i k (v (.inl k), v (.inr (.inl k))), fun β => ψ i β (v (.inr (.inr β))))
  refine (aux_sym_5060.add ((AuxNs803.aux_sym_39 h_step_16059).add (AuxNs803.aux_sym_39 hW))).mono (fun _ => le_of_measure_lem_10 _ _) fun i => ?_
  have := fun s => aux_lem_26072 (h_step_48525 s i)
  have h_step_3722 := measure_sum_le_lem_3 (fun s => aux_decl_805 (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) s i))
    (fun s => measureDef_15 (Q s i)) (φ i) (ψ i)
  simp only [Sum.elim_inl, Sum.elim_inr] at h_step_3722
  refine (aux_le_lem_5041 _ _ _).trans (add_le_add (le_of_eq ?_) h_step_3722)
  refine congrArg (fun F => aux_sym_5955 (aux_sym_7730.map F) _) (funext fun ω => funext fun s => ?_)
  rcases s with k | k | β <;> rfl

end aux_sym_4249.AuxNs1028.AuxNs1506
