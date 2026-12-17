import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Metric Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

private theorem eq_zero_of_mvpoly_complex_lem_13 {n : ℕ} (Q : MvPolynomial (Fin n) ℂ) (h_step_30717 : AuxStruct22 n) {ε : ℝ}
    (hε : 0 < ε) (h : ∀ ζ ∈ ball h_step_30717 ε, MvPolynomial.eval ζ Q = 0) : Q = 0 := by
  set N := Q.totalDegree + 1 with h_step_50861
  have hN : (0 : ℝ) < N := by positivity
  set δ : ℝ := ε / (2 * N) with h_step_52427
  have hδ : 0 < δ := by positivity
  have h_step_9379 : (N : ℝ) * δ = ε / 2 := by rw [h_step_52427]; field_simp
  have aux_sym_5513 : (δ : ℂ) ≠ 0 := by exact_mod_cast hδ.ne'
  refine MvPolynomial.eq_zero_of_eval_zero_at_prod_finset Q
    (fun i => (Finset.range N).image fun k : ℕ => h_step_30717 i + (k : ℂ) * (δ : ℂ)) (fun i => ?_) (fun x hx => h x ?_)
  · rw [Finset.card_image_of_injective, Finset.card_range]
    · exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree Q i)
    · intro k l aux_sym_8910
      have h_step_9585 : (k : ℂ) * δ = l * δ := add_left_cancel aux_sym_8910
      exact_mod_cast mul_right_cancel₀ aux_sym_5513 h_step_9585
  · rw [mem_ball, dist_eq_norm]
    refine (pi_norm_lt_iff hε).2 fun i => ?_
    obtain ⟨k, hk, hxk⟩ := Finset.mem_image.1 (hx i)
    rw [Pi.sub_apply, ← hxk, add_sub_cancel_left, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hδ.le]
    have hk' : (k : ℝ) ≤ N := by exact_mod_cast (Finset.mem_range.1 hk).le
    nlinarith

theorem aux_lem_4126 : auxDef_9261 := by
  intro hl n r X _ U φ W hU hφ hW h_step_30850
  have hS := hU.1
  have h_step_16355 := hl.aux_sym_8886 n X U hS
  have aux_sym_3024 := hl.aux_sym_11016 n X U hS
  have h_step_13028 : ∀ i, U.AuxNs3221 (W i) := fun i => ((hl.fld_1041 n X U hS).2 φ hφ).2.2.1 (W i) (Or.inr (hW i))
  have h_step_36865 : ∀ {m : ℕ} (v : AuxStruct22 m), 0 ≤ aux_sym_1914 v := fun v => Finset.sum_nonneg fun i _ => by positivity
  obtain ⟨i₀, x₀, hx₀⟩ : ∃ i₀ x₀, W i₀ x₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h_step_30850 (funext fun i => funext fun x => hcon i x)
  have h_step_6873 : x₀ ∈ U.Ω := by
    by_contra hx
    exact hx₀ ((hW i₀).2.1 x₀ hx)
  let q : X → Fin (n + 1) → ℂ := fun x => Fin.cons 1 (U.p x)
  let W' : Fin r × Fin (n + 1) → X → ℂ := fun k x => W k.1 x * q x k.2
  have hq : ∀ j, U.AuxNs3221 fun x => q x j := by
    intro j
    refine Fin.cases ?_ (fun j => ?_) j
    · exact aux_sym_3024.2.2.1 _ _ (aux_sym_3024.1 (MvPolynomial.C 1)) (fun x _ => by simp [q])
    · exact aux_sym_3024.2.2.1 _ _ (aux_sym_3024.1 (MvPolynomial.X j)) (fun x _ => by simp [q])
  have h_step_54031 : ∀ k, U.AuxNs3221 (W' k) := fun k => (aux_sym_3024.2.1 _ _ (h_step_13028 k.1) (hq k.2)).2
  have h_step_14350 : ∀ x, aux_sym_273 W' x = aux_sym_273 W x * (1 + aux_sym_1914 (U.p x)) := by
    intro x
    simp only [aux_sym_7962.aux_sym_273, aux_sym_1914, W', q, Fintype.sum_prod_type, norm_mul, mul_pow, ← Finset.mul_sum,
      Finset.sum_mul, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow]
  have hind : U.Indep (W' ∘ fun j : Fin n => (i₀, j.succ)) (W' (i₀, 0)) := by
    intro Q hQ
    by_contra hcon
    push Not at hcon
    obtain ⟨O, σ, hσ, h_step_30374, h_step_28580, hdiff⟩ := (h_step_16355.2.2.2.2.1 (W i₀)).1 (hW i₀).1 x₀ h_step_6873
    have h_step_14987 : O ∈ 𝓝 (U.p x₀) := hσ.1.mem_nhds h_step_30374
    have hcont : ContinuousAt (W i₀ ∘ σ) (U.p x₀) := hdiff.continuousOn.continuousAt h_step_14987
    have h_step_2621 : ∀ᶠ ζ in 𝓝 (U.p x₀), ζ ∈ O := h_step_14987
    have aux_sym_8036 : ∀ᶠ ζ in 𝓝 (U.p x₀), ζ ∈ O ∧ W i₀ (σ ζ) ≠ 0 :=
      h_step_2621.and (hcont.eventually_ne (by simpa [h_step_28580] using hx₀))
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 aux_sym_8036
    apply hQ
    refine eq_zero_of_mvpoly_complex_lem_13 Q (U.p x₀) hε fun ζ hζ => ?_
    obtain ⟨h_step_46549, h_step_7179⟩ := hball ζ hζ
    have aux_sym_1515 := hcon (σ ζ) (hσ.2.2 ζ h_step_46549).1 (by simpa [W', q] using h_step_7179)
    convert aux_sym_1515 using 2
    congr 1
    funext j
    simp [W', q, (hσ.2.2 ζ h_step_46549).2, h_step_7179]
  obtain ⟨V, J, h, C, hV, hh, hbound⟩ :=
    hl.aux_sym_3263 n X U (Fin r × Fin (n + 1)) W' (i₀, 0) (fun j => (i₀, j.succ)) hU h_step_54031 hind
  have hVU : V.Ω ⊆ U.Ω := by
    obtain ⟨g, _, h_step_46993, _⟩ := hV.2.2.1
    intro x hx
    rw [h_step_46993] at hx
    exact hx.1
  choose aux_sym_4159 h_step_29593 using fun i => (hW i).2.2
  have h_step_22832 : ∀ x ∈ U.Ω, aux_sym_273 W x ≤ (∑ i, aux_sym_4159 i) * Real.exp (φ x) := by
    intro x hx
    rw [Finset.sum_mul]
    show ∑ i, ‖W i x‖ ^ 2 ≤ _
    exact Finset.sum_le_sum fun i _ => h_step_29593 i x hx
  refine ⟨V, h, C, ⟨⟨J, hV⟩, V.Ω.indicator h, ⟨fun O σ hσ => ?_, fun x hx => indicator_of_notMem hx h,
    C * ∑ i, aux_sym_4159 i, fun x hx => ?_⟩, ?_⟩, hh, fun x hx => ⟨(hbound x hx).1, h_step_14350 x ▸ (hbound x hx).2.1⟩⟩
  · refine ((hV.2.2.2.1 h hh).1 O σ hσ).congr fun ξ hξ => ?_
    simp [indicator_of_mem (hσ.2.2 ξ hξ).1]
  · rw [indicator_of_mem hx]
    obtain ⟨hhx, -, aux_sym_10764⟩ := hbound x hx
    rw [h_step_14350 x] at aux_sym_10764
    have hu : 0 < 1 + aux_sym_1914 (U.p x) := by linarith [h_step_36865 (U.p x)]
    have ha : 0 < 1 + aux_sym_1914 (V.p x) := by linarith [h_step_36865 (V.p x)]
    have h_step_27875 : 0 ≤ aux_sym_273 W x := h_step_36865 _
    have hlhs : 0 < ‖h x‖ ^ 2 * (1 + aux_sym_1914 (V.p x)) := by positivity
    have hC : 0 ≤ C := by
      by_contra hc
      push Not at hc
      have := mul_nonpos_of_nonpos_of_nonneg hc.le (mul_nonneg h_step_27875 hu.le)
      linarith
    have key : ‖h x‖ ^ 2 * (1 + aux_sym_1914 (V.p x)) ≤ C * (∑ i, aux_sym_4159 i) * (Real.exp (φ x) * (1 + aux_sym_1914 (U.p x))) := by
      calc ‖h x‖ ^ 2 * (1 + aux_sym_1914 (V.p x)) ≤ C * (aux_sym_273 W x * (1 + aux_sym_1914 (U.p x))) := aux_sym_10764
        _ ≤ C * ((∑ i, aux_sym_4159 i) * Real.exp (φ x) * (1 + aux_sym_1914 (U.p x))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h_step_22832 x (hVU hx)) hu.le) hC
        _ = _ := by ring
    have aux_sym_4200 : Real.exp ((φ + U.α - V.α) x) = Real.exp (φ x) * (1 + aux_sym_1914 (U.p x)) / (1 + aux_sym_1914 (V.p x)) := by
      simp only [Pi.add_apply, Pi.sub_apply, aux_sym_2191.α, Real.exp_sub, Real.exp_add, Real.exp_log hu, Real.exp_log ha]
    rw [aux_sym_4200, mul_div_assoc', le_div_iff₀ ha]
    exact key
  · obtain ⟨x, hx⟩ := hV.2.1
    intro heq
    have hx0 := congrFun heq x
    rw [indicator_of_mem hx] at hx0
    exact (hbound x hx).1 hx0

end aux_sym_5167.aux_sym_7962.aux_sym_116
