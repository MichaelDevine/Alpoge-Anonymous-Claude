import Proofs.CombinatoricsGraph.CombinatoricsGraphNs334Pow

namespace CombinatoricsGraphNs334

variable {σ α β S : Type} [Fintype σ] [Fintype α] [Fintype β] [Fintype S] {k : ℕ} (X : AbelianHeightsNs104 σ α β S k)

omit [Fintype S] in
private theorem has_deriv_exists_lem {F : (σ → ℂ) → ℂ} (h : ∃ B, CombinatoricsGraphNs868 X.domain B F) {ξ : σ → ℂ}
    (hξ : ξ ∈ X.domain) (v : σ → ℂ) : ∃ x, HasDerivAt (fun t : ℂ => F (ξ + t • v)) x 0 := by
  obtain ⟨B, a, ha, -⟩ := h
  have h1 : DifferentiableAt ℂ F (ξ + (0 : ℂ) • v) := by
    simpa using (ha.analytic_coeff_sum_eq_lem X.isOpen ξ hξ).differentiableAt
  exact ⟨_, (h1.comp (0 : ℂ) (f := fun t : ℂ => ξ + t • v) (by fun_prop)).hasDerivAt⟩

omit [Fintype S] in
theorem AbelianHeightsNs104.combinatorics_graph_eq_zero_of_has_deriv_lem {m : ℕ} {G : (α → ℂ) → (β → ℂ) → ℂ} (hG : CombinatoricsGraphNs832 k m G) {s : S}
    {ξ : σ → ℂ} (hξ : ξ ∈ X.reduced) (ne : G (X.null s ξ) (X.form s ξ) ≠ 0) {e : ℂ} {v : σ → ℂ}
    (h : ∀ a, HasDerivAt (fun t : ℂ => G (X.null s (ξ + t • v)) (X.form s (ξ + t • v)) * X.null s (ξ + t • v) a)
      (e * (G (X.null s ξ) (X.form s ξ) * X.null s ξ a)) 0) : v = 0 := by
  obtain ⟨g, hg⟩ := has_deriv_exists_lem X (X.combinatorics_graph_exists_lem_66 hG s) (X.val_fld_4358 hξ) v
  refine X.prop_fld_526 s ξ hξ (e - g / G (X.null s ξ) (X.form s ξ)) v fun a => ?_
  obtain ⟨x, hx⟩ := has_deriv_exists_lem X (X.abs_exists_lem_484 s a) (X.val_fld_4358 hξ) v
  have key := (hg.mul hx).unique (h a)
  simp only [zero_smul, add_zero] at key
  convert hx using 1
  field_simp
  linear_combination -key

omit [Fintype S] in
theorem AbelianHeightsNs104.exp_norm_prod_le_lem {γ : Type} [Fintype γ] {χ : γ → α} {t : ℝ} (hχ : X.IsExpNormExistsPred4 χ t) {n : ℕ}
    {H : (α → ℂ) → (β → ℂ) → ℂ} (hH : CombinatoricsGraphNs832 k n H) : ∃ E : ℝ, ∀ s, ∀ ξ ∈ X.reduced,
      ‖(∏ c, X.null s ξ (χ c)) * H (X.null s ξ) (X.form s ξ)‖ ≤ E * Real.exp (-(t * X.size ξ)) := by
  classical
  obtain ⟨A, hA⟩ := hχ
  obtain ⟨R, C, U, sub, -, -, hC⟩ := X.upper
  obtain ⟨D, hD⟩ := hH.norm_le_lem_16 C
  refine ⟨A * max C 1 ^ Fintype.card γ * D, fun s ξ hξ => ?_⟩
  obtain ⟨c, hc⟩ := hA s ξ hξ
  obtain ⟨h1, h2⟩ := hC s ξ (sub hξ)
  have h3 : ‖∏ d ∈ Finset.univ.erase c, X.null s ξ (χ d)‖ ≤ max C 1 ^ Fintype.card γ := by
    rw [norm_prod]
    refine (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun d _ => (h1 (χ d)).trans (le_max_left C 1)).trans ?_
    rw [Finset.prod_const]
    exact pow_le_pow_right₀ (le_max_right _ _) (Finset.card_le_univ _)
  have h4 := hD _ _ h1 h2
  have h5 := (norm_nonneg _).trans hc
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ c), norm_mul, norm_mul]
  calc _ ≤ A * Real.exp (-(t * X.size ξ)) * max C 1 ^ Fintype.card γ * D := by gcongr
    _ = _ := by ring

theorem AbelianHeightsNs104.card_exists_lem_54 {γ κ J : Type} [Fintype γ] [Fintype κ] [Fintype J] {χ : γ → α}
    {G : κ → (α → ℂ) → (β → ℂ) → ℂ} {H : J → (α → ℂ) → (β → ℂ) → ℂ} {m n : ℕ} (hG : ∀ l, CombinatoricsGraphNs832 k m (G l))
    (hH : ∀ j, CombinatoricsGraphNs832 k n (H j)) (hmn : Fintype.card γ + n = m + 1) {r t : ℝ} (hχ : X.IsExpNormExistsPred4 χ t)
    (hl : X.ConvexMeasureConeNs24 G r) (log_height_finrank_eq_zero_of_mvpoly_poly_lem : r < t) :
    ∃ (B : ℕ) (Y : System σ (α ⊕ J ⊕ κ × α) S B), Fintype.card (κ × α) ≤ B ∧ Fintype.card J ≤ B ∧
      Y.IsHasDerivEqZeroPred (.inr ∘ .inr) ∧ (∀ j, Y.Dominates (.inr ∘ .inr) (.inr (.inl j))) ∧
      ∀ s, ∀ ξ ∈ X.domain, ∃ p ∈ Y.cone_2,
        (∀ j, p (.inr (.inl j)) = (∏ c, X.null s ξ (χ c)) * H j (X.null s ξ) (X.form s ξ)) ∧
        ∀ l a, p (.inr (.inr (l, a))) = G l (X.null s ξ) (X.form s ξ) * X.null s ξ a := by
  let F : α ⊕ J ⊕ κ × α → (α → ℂ) → (β → ℂ) → ℂ := Sum.elim (fun a x _ => x a ^ (m + 1))
    (Sum.elim (fun j x z => (∏ c, x (χ c)) * H j x z) fun q x z => G q.1 x z * x q.2)
  have hF : ∀ i, CombinatoricsGraphNs832 k (m + 1) (F i) := by
    rintro (a | j | ⟨l, a⟩)
    · exact CombinatoricsGraphNs832.combinatorics_graph_eq_lem_3800 a _
    · exact hmn ▸ (CombinatoricsGraphNs832.sum_prod_mem_of_mvpoly_poly_lem χ).mul (hH j)
    · exact (hG l).mul (.left a)
  obtain ⟨B, hB, Y, hd, hr, core_arithmetic_eq_lem_15176⟩ := X.combinatorics_graph_eq_lem_1180 hF (fun a => ⟨.inl a, fun _ _ => rfl⟩)
    (Fintype.card (κ × α) + Fintype.card J)
  have hy : ∀ s ξ l a, Y.value s ξ (.inr (.inr (l, a))) = G l (X.null s ξ) (X.form s ξ) * X.null s ξ a :=
    fun s ξ l a => core_arithmetic_eq_lem_15176 s ξ _
  have hf : ∀ s ξ j, Y.value s ξ (.inr (.inl j)) = (∏ c, X.null s ξ (χ c)) * H j (X.null s ξ) (X.form s ξ) :=
    fun s ξ j => core_arithmetic_eq_lem_15176 s ξ _
  obtain ⟨c, hc, abs_le_lem_2164⟩ := hl
  have low : ∀ s, ∀ ξ ∈ X.reduced, c * Real.exp (-(r * X.size ξ)) / 2 ≤ ‖Y.value s ξ ∘ (.inr ∘ .inr)‖ := by
    intro s ξ hξ
    obtain ⟨l, h1⟩ := abs_le_lem_2164 s ξ hξ
    obtain ⟨a, h2⟩ := X.lower s ξ hξ
    refine le_trans ?_ (norm_le_pi_norm _ (l, a))
    simp only [Function.comp_apply]
    rw [hy, norm_mul, div_eq_mul_one_div]
    gcongr
  refine ⟨B, Y, by omega, by omega, fun s ξ hξ e v h => ?_, fun j s δ hδ => ?_, fun s ξ hξ =>
    ⟨Y.value s ξ, ⟨s, ξ, hd ▸ hξ, 1, one_ne_zero, (one_smul _ _).symm⟩, hf s ξ, hy s ξ⟩⟩
  · rw [hr] at hξ
    obtain ⟨l, h1⟩ := abs_le_lem_2164 s ξ hξ
    refine X.combinatorics_graph_eq_zero_of_has_deriv_lem (hG l) hξ (norm_pos_iff.1 (lt_of_lt_of_le (by positivity) h1)) (e := e) fun a => ?_
    simpa only [Function.comp_apply, hy] using h (l, a)
  · obtain ⟨E, up⟩ := X.exp_norm_prod_le_lem hχ (hH j)
    obtain ⟨K, hK, sub, mem⟩ := X.compact (2 * E / (δ * c) / (t - r))
    refine ⟨K, hK, hd ▸ sub, fun ξ hξ h0 => ?_, fun ξ hξ h => ?_⟩
    · obtain ⟨s', val_fld_48, h_step_hyp_30254, e, he, h⟩ := Y.reduce s ξ (hd ▸ sub hξ)
      have h1 := low s' val_fld_48 (hr ▸ h_step_hyp_30254)
      have h2 : Y.value s' val_fld_48 ∘ (Sum.inr ∘ Sum.inr) = 0 := by
        rw [h] at h0
        exact (smul_eq_zero_iff_right he).1 h0
      rw [h2, norm_zero] at h1
      exact absurd h1 (not_le.2 (by positivity))
    · rw [hr] at hξ
      refine mem ξ hξ ?_
      have h1 : δ * (c * Real.exp (-(r * X.size ξ)) / 2) ≤ E * Real.exp (-(t * X.size ξ)) :=
        ((mul_le_mul_of_nonneg_left (low s ξ hξ) hδ.le).trans h).trans (hf s ξ j ▸ up s ξ hξ)
      have h2 : Real.exp (-(r * X.size ξ)) = Real.exp (X.size ξ * (t - r)) * Real.exp (-(t * X.size ξ)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 : δ * c * Real.exp (X.size ξ * (t - r)) ≤ 2 * E := by
        refine le_of_mul_le_mul_right ?_ (Real.exp_pos (-(t * X.size ξ)))
        rw [h2] at h1
        linarith
      have h4 := Real.add_one_le_exp (X.size ξ * (t - r))
      rw [le_div_iff₀ (sub_pos.2 log_height_finrank_eq_zero_of_mvpoly_poly_lem), le_div_iff₀ (mul_pos hδ hc)]
      nlinarith [mul_pos hδ hc]

end CombinatoricsGraphNs334
