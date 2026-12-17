module
public import Proofs.Measure.MeasurableMeasureCoprime3

@[expose] public section

open Filter Topology Asymptotics MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

namespace aux_sym_4249.AuxNs1028.AuxNs1506
open AuxNs6363 AuxNs594

variable {R : AuxNs6363} {σ κ τ : Type} [Fintype σ] [Fintype κ] [Fintype τ]

theorem tendsto_nhds_lem_64 : Tendsto (fun i => Real.log (R.J i) / R.J i) (R.U : Filter ℕ) (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_filter_lem_9

theorem eventually_filter_le_lem_10 : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ Real.log (R.J i) := by
  filter_upwards [tendsto_filter_lem_9.eventually_ge_atTop (Real.exp 1)] with i hi
  exact (Real.le_log_iff_exp_le ((Real.exp_pos 1).trans_le hi)).2 hi

theorem eventually_filter_le_lem_88 {z : ℕ → ℝ} (hz : R.AuxNs2477 z) : ∀ᶠ i in (R.U : Filter ℕ), R.J i ≤ Real.exp (z i) := by
  filter_upwards [hz.1, eventually_filter_le_lem_10, eventually_filter_lt_lem_3] with i hz hl aux_sym_5952
  rw [← Real.log_le_iff_le_exp aux_sym_5952]
  unfold AuxNs6363.logDef_34 at hz
  nlinarith

theorem aux_lem_10201 {x y : ℕ → ℝ} {a c : ℕ → ℕ} (hx : R.AuxNs2477 x) (h : ∀ᶠ i in (R.U : Filter ℕ),
    1 ≤ c i ∧ R.J i * c i ≤ Real.exp (y i) ∧ R.J i * (a i * Real.exp (y i)) ≤ c i * Real.exp (x i)) :
    R.AuxNs803 fun i => 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) + 2 * c i / Real.exp (y i) +
      2 * c i / Real.exp (x i + Real.log (c i)) := by
  refine of_eventually_filter_lem_45 (aux_lem_21035 8) (fun i => by positivity) ?_
  filter_upwards [h, eventually_filter_le_lem_88 hx, eventually_filter_lt_lem_3] with i ⟨hc, h1, h2⟩ hxJ aux_sym_5952
  have hc0 : (0 : ℝ) < c i := Nat.cast_pos.2 (by omega)
  have hA : a i * Real.exp (y i) / c i * R.J i ≤ Real.exp (x i) := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hc0]
    linarith
  have t1 : 2 * (a i * Real.exp (y i) / c i + 1) / Real.exp (x i) ≤ 4 / R.J i := by
    rw [div_le_div_iff₀ (Real.exp_pos _) aux_sym_5952]
    nlinarith
  have t2 : 2 * (c i : ℝ) / Real.exp (y i) ≤ 2 / R.J i := by
    rw [div_le_div_iff₀ (Real.exp_pos _) aux_sym_5952]
    nlinarith
  have aux_sym_9222 : 2 * (c i : ℝ) / Real.exp (x i + Real.log (c i)) ≤ 2 / R.J i := by
    rw [Real.exp_add, Real.exp_log hc0, div_le_div_iff₀ (by positivity) aux_sym_5952]
    nlinarith
  have : (8 : ℝ) / R.J i = 4 / R.J i + 2 / R.J i + 2 / R.J i := by ring
  linarith

theorem measure_prod_eq_lem_2 (μ : σ → Measure ℤ) [∀ α, IsProbabilityMeasure (μ α)] {α γ : σ} (aux_sym_8036 : α ≠ γ) :
    (Measure.pi μ).map (fun v => (v α, v γ)) = (μ α).prod (μ γ) := by
  have h := (iIndepFun_pi (μ := μ) (X := fun _ x => x) fun _ => aemeasurable_id).indepFun aux_sym_8036
  rw [indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply α).aemeasurable
    (measurable_pi_apply γ).aemeasurable] at h
  rw [h, (measurePreserving_eval μ α).map_eq, (measurePreserving_eval μ γ).map_eq]

theorem log_of_coprime_eventually_lem {Z : σ → auxDef_6683} {z : σ → ℕ → ℝ} (h : R.AuxNs212 Z z) {α γ : σ} (aux_sym_8036 : α ≠ γ) {a c : ℕ → ℕ}
    (hac : ∀ᶠ i in (R.U : Filter ℕ), Nat.Coprime (a i) (c i))
    (hc : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ c i ∧ R.J i * c i ≤ Real.exp (z γ i) ∧
      R.J i * (a i * Real.exp (z γ i)) ≤ c i * Real.exp (z α i))
    (hs : R.AuxNs2477 fun i => z α i + Real.log (c i)) :
    R.AuxNs131 (aux_sym_2745 c • Z α + aux_sym_2745 a • Z γ) fun i => z α i + Real.log (c i) := by
  have hm := h.measure_of_measurable_lem_3 fun i v => (c i : ℤ) * v α + a i * v γ
  have hL : ∀ i, (aux_sym_2745 c • Z α + aux_sym_2745 a • Z γ) i = fun ω => (c i : ℤ) * Z α i ω + a i * Z γ i ω := fun i => by
    funext ω
    simp only [Pi.add_apply, aux_eq_lem_15198]
  refine aux_lem_29109 (fun i => ?_) hs ?_
  · rw [hL i]
    exact ((h.1 α i).aux_sym_352 (h.1 γ i)).comp fun p : ℤ × ℤ => (c i : ℤ) * p.1 + a i * p.2
  refine of_eventually_filter_lem_45 (hm.add (aux_lem_10201 (h.2.1 α) hc)) (fun _ => le_of_measure_lem_10 _ _) ?_
  filter_upwards [hac, hc] with i hac hc
  have aux_sym_5060 : (Measure.pi fun β => aux_decl_805 (z β i)).map (fun v => (c i : ℤ) * v α + a i * v γ) =
      ((aux_decl_805 (z α i)).prod (aux_decl_805 (z γ i))).map fun p : ℤ × ℤ => (c i : ℤ) * p.1 + a i * p.2 := by
    rw [← measure_prod_eq_lem_2 (fun β => aux_decl_805 (z β i)) aux_sym_8036, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  refine (aux_le_lem_5041 _ ((Measure.pi fun β => aux_decl_805 (z β i)).map fun v => (c i : ℤ) * v α + a i * v γ) _).trans
    (add_le_add (le_of_eq (by rw [hL i])) ?_)
  rw [aux_sym_5060]
  exact exp_log_le_of_coprime_lem_2 _ _ hc.1 hac

theorem of_tendsto_nhds_lem_28 {z : ℕ → ℝ} {t : ℝ} (hz : Tendsto (fun i => z i / R.J i) (R.U : Filter ℕ) (𝓝 t)) {Q : ℕ → ℕ}
    (h1 : ∀ i, 1 ≤ Q i) (hE : R.AuxNs408 (aux_sym_2745 Q)) (hQ : Q = 1 ∨ R.aux_decl_53 (fun i => Real.log (Q i)) < t) :
    R.AuxNs803 fun i => aux_sym_5955 ((aux_decl_805 (z i)).map fun x => x % (Q i : ℤ)) (measureDef_15 (Q i)) := by
  rcases hQ with rfl | hQ
  · simp only [Pi.one_apply, Nat.cast_one, eq_of_measure_lem, eq_zero_of_measure_lem_2]
    exact aux_lem_31535
  have aux_sym_5417 := (tendsto_nhds_lem_64 (R := R)).add hE.tendsto_filter_lem_8.1
  rw [zero_add] at aux_sym_5417
  refine of_eventually_filter_lem_45 (exp_of_eventually_filter_lem (z := z) (u := Q) ?_) (fun _ => le_of_measure_lem_10 _ _)
    (Eventually.of_forall fun i => exp_le_lem_286 _ (h1 i))
  filter_upwards [aux_sym_5417.eventually_lt hz hQ, eventually_filter_lt_lem_3] with i hi aux_sym_5952
  have h_step_17208 : (0 : ℝ) < Q i := Nat.cast_pos.2 (h1 i)
  rw [← add_div, div_lt_div_iff_of_pos_right aux_sym_5952] at hi
  calc R.J i * Q i = Real.exp (Real.log (R.J i) + Real.log (Q i)) := by
        rw [Real.exp_add, Real.exp_log aux_sym_5952, Real.exp_log h_step_17208]
    _ ≤ Real.exp (z i) := Real.exp_le_exp.2 hi.le

theorem of_tendsto_eventually_lem_5 {X Y : κ → auxDef_6683} {W : τ → auxDef_6683} {x y : ℕ → ℝ} {w : τ → ℕ → ℝ} {u : ℕ → ℕ}
    (h : R.AuxNs212 (Sum.elim X (Sum.elim Y W)) (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w)))
    (hu : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ u i ∧ R.J i * u i ≤ Real.exp (y i) ∧
      R.J i * ((1 : ℕ) * Real.exp (y i)) ≤ u i * Real.exp (x i)) {t t' : ℝ}
    (ht : Tendsto (fun i => (x i + Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t))
    (ht' : Tendsto (fun i => (y i - Real.log (u i)) / R.J i) (R.U : Filter ℕ) (𝓝 t')) :
    R.aux_sym_3254 (Sum.elim (fun k => aux_sym_2745 u • X k + Y k) (Sum.elim X W))
      (Sum.elim (fun _ => t) (Sum.elim (fun _ => t') fun β => R.aux_decl_53 (w β))) := by
  intro Q h1 hE hQ
  have hk := fun k : κ => (aux_lem_10201 (a := fun _ => 1) (h.2.1 (.inl k)) hu).add
    ((of_tendsto_nhds_lem_28 ht (h1 (.inl k)) (hE _) (hQ _)).add (of_tendsto_nhds_lem_28 ht' (h1 (.inr (.inl k))) (hE _) (hQ _)))
  have hw := fun β : τ => of_tendsto_nhds_lem_28 (h.2.1 (.inr (.inr β))).tendsto_nhds_lem_8 (h1 (.inr (.inr β))) (hE _) (hQ _)
  unfold AuxNs6363.measureDef_13
  refine of_eventually_filter_lem_45 (h.2.2.add ((AuxNs803.aux_sym_39 hk).add (AuxNs803.aux_sym_39 hw))) (fun _ => le_of_measure_lem_10 _ _) ?_
  filter_upwards [hu] with i hu
  have := fun s => aux_lem_26072 (u := (Q s i : ℤ)) (by exact_mod_cast h1 s i)
  let φ : κ → ℤ × ℤ → ℤ × ℤ := fun k p =>
    ((u i * p.1 + p.2) % (Q (.inl k) i : ℤ), p.1 % (Q (.inr (.inl k)) i : ℤ))
  let ψ : τ → ℤ → ℤ := fun β v => v % (Q (.inr (.inr β)) i : ℤ)
  let F : (κ ⊕ κ ⊕ τ → ℤ) → κ ⊕ κ ⊕ τ → ℤ := fun v =>
    aux_sym_229 (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))
  have hF : (fun ω α => (Sum.elim (fun k => aux_sym_2745 u • X k + Y k) (Sum.elim X W)) α i ω % (Q α i : ℤ)) =
      fun ω => F fun α => Sum.elim X (Sum.elim Y W) α i ω := by
    funext ω α
    rcases α with k | k | β <;> simp [F, φ, ψ, aux_sym_229]
  rw [hF]
  refine (aux_le_lem_5041 _ ((Measure.pi fun α => aux_decl_805
      (Sum.elim (fun _ => x) (Sum.elim (fun _ => y) w) α i)).map F) _).trans
    (add_le_add (le_of_measurable_measure_lem_6 (aux_sym_1256.Loc.aux_decl_151 fun α => h.1 α i) F _) ?_)
  refine (measure_sum_le_lem_3 _ (fun α => measureDef_15 (Q α i)) φ ψ).trans
    (add_le_add (Finset.sum_le_sum fun k _ => ?_) le_rfl)
  exact exp_log_le_lem_20 (x i) (y i) hu.1 (by exact_mod_cast h1 _ i) (by exact_mod_cast h1 _ i)

end aux_sym_4249.AuxNs1028.AuxNs1506
