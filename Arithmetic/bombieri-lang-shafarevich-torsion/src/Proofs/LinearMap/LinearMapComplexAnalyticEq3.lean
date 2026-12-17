import Proofs.MvPolynomial.MvpolyMatrixLinearMap4

namespace AuxNs4304

open Filter Topology

open private AuxNs1173.eventually_nhds_eq_zero_lem from Proofs.MvPolynomial.MvpolyMatrixLinearMap4

variable {g : ℕ} {ι : Type} [Fintype ι] {f Φ : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}

private theorem eventually_nhds_eq_of_complex_lem_19 {P : (Fin g → ℂ) → Fin g → ℂ} {T : (Fin g → ℂ) →L[ℂ] Fin g → ℂ}
    (d : HasFDerivAt P T 0) (P₀ : P 0 = 0) (k : ∀ᶠ z in 𝓝 0, P (2 • z) = 2 • P z) : ∀ᶠ z in 𝓝 0, P z = T z := by
  obtain ⟨r, r₀, hr⟩ := Metric.eventually_nhds_iff_ball.1 k
  filter_upwards [Metric.ball_mem_nhds 0 r₀] with z hz
  have e (n : ℕ) : (2 : ℂ) ^ n • (P (0 + ((2 : ℂ) ^ n)⁻¹ • z) - P 0) = P z := by
    rw [P₀, sub_zero, zero_add]
    induction n with
    | zero => simp
    | succ n ih =>
      have m : ((2 : ℂ) ^ (n + 1))⁻¹ • z ∈ Metric.ball (0 : Fin g → ℂ) r := by
        rw [mem_ball_zero_iff] at hz ⊢
        rw [norm_smul]
        refine (mul_le_of_le_one_left (norm_nonneg _) ?_).trans_lt hz
        rw [norm_inv, norm_pow, Complex.norm_two]
        exact inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)
      have s : 2 • ((2 : ℂ) ^ (n + 1))⁻¹ • z = ((2 : ℂ) ^ n)⁻¹ • z := by
        rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
        congr 1
        push_cast
        field_simp
        ring
      rw [← ih, ← s, hr _ m, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, pow_succ, Nat.cast_ofNat]
  have t := d.lim z (c := fun n : ℕ => (2 : ℂ) ^ n) (l := atTop) (by
    simpa using tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ)))
  simp only [e] at t
  exact tendsto_nhds_unique tendsto_const_nhds t

theorem AuxNs1173.linear_map_complex_eq_of_deriv_lem (h : AuxNs1173 f Λ) (hΦ : Differentiable ℂ Φ)
    (cone : ∀ z, ∃ w, ∃ c : ℂ, Φ z = c • f w) (ne : Φ 0 ≠ 0) (zero : ∃ c : ℂ, Φ 0 = c • f 0)
    (double : ∀ z w (c : ℂ), c ≠ 0 → Φ z = c • f w → ∃ c' : ℂ, Φ (2 • z) = c' • f (2 • w)) :
    ∃ T : (Fin g → ℂ) →ₗ[ℂ] Fin g → ℂ, ∀ z, ∃ c : ℂ, Φ z = c • f (T z) := by
  obtain ⟨c, e⟩ := zero
  obtain ⟨p, q, ap, -, p₀, hx⟩ := h.aux_lem_7012 0 (c := c) fun o => ne (by rw [e, o, zero_smul])
  rw [← e] at ap p₀ hx
  have aux_sym_1240 : AnalyticOnNhd ℂ Φ Set.univ := AuxNs2092.K.complex_of_deriv_lem_4 isOpen_univ hΦ.differentiableOn
  have aux_sym_10778 : AnalyticOnNhd ℂ f Set.univ :=
    AuxNs2092.K.complex_of_deriv_lem_4 isOpen_univ h.differentiable.differentiableOn
  have aux_sym_7430 : AnalyticAt ℂ (fun z => p (Φ z)) 0 := ap.comp (aux_sym_1240 0 trivial)
  have aux_sym_3679 : ∀ᶠ z in 𝓝 0, Φ z ≠ 0 ∧ Φ z = q (Φ z) • f (p (Φ z)) :=
    (hΦ.continuous.continuousAt.eventually_ne ne).and
      ((hΦ.continuous.continuousAt.eventually hx).mono fun z hz => hz (cone z))
  have two : Tendsto (fun z : Fin g → ℂ => 2 • z) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (smul_zero _)
  have aux_sym_8983 : Tendsto (fun z => p (Φ z)) (𝓝 0) (𝓝 0) := by simpa only [ContinuousAt, p₀] using aux_sym_7430.continuousAt
  have small : Tendsto (fun z => p (Φ (2 • z)) - 2 • p (Φ z)) (𝓝 0) (𝓝 0) := by
    simpa using (aux_sym_8983.comp two).sub (two.comp aux_sym_8983)
  have lin := eventually_nhds_eq_of_complex_lem_19 aux_sym_7430.differentiableAt.hasFDerivAt p₀ (by
    filter_upwards [aux_sym_3679, two.eventually aux_sym_3679, small.eventually (AuxNs1173.eventually_nhds_eq_zero_lem h)] with z z₁ z₂ z₃
    obtain ⟨c', e'⟩ := double z _ _ (fun o => z₁.1 (by rw [z₁.2, o, zero_smul])) z₁.2
    have q₀ : q (Φ (2 • z)) ≠ 0 := fun o => z₂.1 (by rw [z₂.2, o, zero_smul])
    exact sub_eq_zero.1 (z₃ ((h.fibre _ _).1 ⟨(q (Φ (2 • z)))⁻¹ * c', by
      rw [mul_smul, ← e', eq_inv_smul_iff₀ q₀, ← z₂.2]⟩)))
  generalize fderiv ℂ (fun z => p (Φ z)) 0 = T at lin
  refine ⟨T.toLinearMap, fun z => ?_⟩
  obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne_zero (T z))
  have aux_sym_6784 : AnalyticOnNhd ℂ (fun z => f (T z)) Set.univ := fun z _ => (aux_sym_10778 _ trivial).comp (T.analyticAt z)
  have minor := AnalyticOnNhd.eq_of_eventuallyEq (𝕜 := ℂ) (f := fun z => f (T z) j • Φ z)
    (g := fun z => Φ z j • f (T z)) (z₀ := 0)
    (fun z _ => (analyticAt_pi_iff.1 (aux_sym_6784 z trivial) j).smul (aux_sym_1240 z trivial))
    (fun z _ => (analyticAt_pi_iff.1 (aux_sym_1240 z trivial) j).smul (aux_sym_6784 z trivial)) (by
      filter_upwards [aux_sym_3679, lin] with z z₁ z₂
      have := z₁.2
      rw [z₂] at this
      generalize q (Φ z) = a at this
      rw [this, smul_smul, Pi.smul_apply, smul_eq_mul, mul_comm])
  exact ⟨(f (T z) j)⁻¹ * Φ z j, by
    rw [mul_smul, eq_inv_smul_iff₀ hj]
    exact congrFun minor z⟩

theorem eq_of_eventually_nhds_lem_7 {E C : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup C]
    {u v : E →+ C} (k : ∀ᶠ a in 𝓝 0, u a = v a) : u = v := by
  ext a
  have t : Tendsto (fun n : ℕ => (n : ℝ)⁻¹ • a) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const a
  obtain ⟨n, e, n₀⟩ := ((t.eventually k).and (eventually_ne_atTop 0)).exists
  have : a = n • (n : ℝ)⁻¹ • a := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ (Nat.cast_ne_zero.2 n₀)]
  rw [this, map_nsmul, map_nsmul, e]

theorem AuxNs1173.eq_zero_of_linear_map_complex_lem (h : AuxNs1173 f Λ) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {T : E →ₗ[ℝ] Fin g → ℂ} (k : ∀ᶠ a in 𝓝 0, T a ∈ Λ) : T = 0 := by
  have t : Tendsto T (𝓝 0) (𝓝 0) := T.continuous_of_finiteDimensional.tendsto' _ _ (map_zero T)
  refine LinearMap.toAddMonoidHom_injective (eq_of_eventually_nhds_lem_7 ?_)
  filter_upwards [k, t.eventually (AuxNs1173.eventually_nhds_eq_zero_lem h)] with a a₁ a₂
  exact a₂ a₁

end AuxNs4304
