import Proofs.Derivation.DerivationSubalgebraComplex
import Proofs.Galois.GaloisMvpolyRingHom2

namespace aux_sym_5167.aux_sym_7962.Cone

open Set

variable {n : ℕ} {X : Type} [TopologicalSpace X]

private lemma aux_ne_zero_lem_272 (hs : mvpolyComplexDerivDef_4) {U : aux_sym_2191 X n} (hU : U.mvpolyEvalDef_9)
    (hc : IsPreconnected U.Ω) {f g : X → ℂ} (hf : U.aux_sym_8435 f) (hg : U.aux_sym_8435 g)
    (aux_sym_706 : ∃ x ∈ U.Ω, f x ≠ 0) (hg0 : ∃ x ∈ U.Ω, g x ≠ 0) :
    ∃ x ∈ U.Ω, f x ≠ 0 ∧ g x ≠ 0 := by
  obtain ⟨-, -, -, -, -, hcont, aux_sym_8526, -⟩ := hs n X U hU
  obtain ⟨x, hx, hgx⟩ := hg0
  obtain ⟨V, hV, h_step_46993⟩ := continuousOn_iff'.1 (hcont g hg) {0}ᶜ isOpen_compl_singleton
  have hxV : x ∈ V := ((h_step_46993 ▸ (⟨hgx, hx⟩ : x ∈ g ⁻¹' {0}ᶜ ∩ U.Ω)) : x ∈ V ∩ U.Ω).1
  obtain ⟨y, hyV, hy⟩ := mem_closure_iff.1 ((aux_sym_8526 hc f hf aux_sym_706).1 hx) V hV hxV
  have hyg : y ∈ g ⁻¹' {0}ᶜ ∩ U.Ω := h_step_46993 ▸ ⟨hyV, hy.1⟩
  exact ⟨y, hy.1, hy.2, hyg.1⟩

private lemma aux_sym_8660 {U : aux_sym_2191 X n} {f g : X → ℂ} (hf : U.aux_sym_8435 f) (hg : U.aux_sym_8435 g) : U.aux_sym_8435 (f * g) :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

private lemma aux_lem_31749 {U : aux_sym_2191 X n} {f : X → ℂ} (hf : U.aux_sym_8435 f) (m : ℕ) : U.aux_sym_8435 (f ^ m) :=
  fun O σ h => (hf O σ h).pow m

theorem aux_lem_30950 : auxDef_12886 := by
  intro G n e a b X _ U φ φ' B hU hφ hφ' hB hE
  obtain ⟨C₀, hC₀⟩ := hB
  set q : ℕ := (a + b + 1) * e + 1 with hq
  have aux_sym_2439 : (0 : ℝ) < q := by positivity
  obtain ⟨k₁, hk₁, h₁, ⟨h_step_52617, h_step_51668, C₁, hC₁⟩, aux_sym_2855⟩ := hφ (1 / q) (by positivity)
  obtain ⟨k₂, hk₂, h₂, ⟨h_step_2741, h_step_16646, C₂, hC₂⟩, aux_sym_690⟩ := hφ' (1 / q) (by positivity)
  obtain ⟨k₃, hk₃, h₃, ⟨h_step_45061, h_step_31122, C₃, h_step_28926⟩, h_step_46477⟩ := hE
  set p₁ := a * k₂ * k₃ * q
  set p₂ := b * k₁ * k₃ * q
  set p₃ := k₁ * k₂ * (a + b + 1)
  have hp₃ : p₃ ≠ 0 := by positivity
  have hnz : ∀ {f : X → ℂ}, U.aux_sym_8435 f → (∀ x ∉ U.Ω, f x = 0) → f ≠ 0 → ∃ x ∈ U.Ω, f x ≠ 0 := by
    intro f _ hoff aux_sym_8036
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    exact aux_sym_8036 (funext fun x => by by_cases hx : x ∈ U.Ω <;> simp [hcon, hoff, hx])
  have h_step_34968 := hnz h_step_52617 h_step_51668 aux_sym_2855
  have h_step_51539 := hnz h_step_2741 h_step_16646 aux_sym_690
  have h_step_7156 := hnz h_step_45061 h_step_31122 h_step_46477
  have hc := hU.2.isPreconnected
  obtain ⟨x₁, hx₁, h₁x, h₂x⟩ := aux_ne_zero_lem_272 G.aux_sym_8186.aux_sym_8886 hU.1 hc h_step_52617 h_step_2741 h_step_34968 h_step_51539
  obtain ⟨x, hx, h_step_25002, h₃x⟩ := aux_ne_zero_lem_272 G.aux_sym_8186.aux_sym_8886 hU.1 hc
    (aux_sym_8660 (aux_lem_31749 h_step_52617 p₁) (aux_lem_31749 h_step_2741 p₂)) h_step_45061
    ⟨x₁, hx₁, by simp [h₁x, h₂x]⟩ h_step_7156
  refine ⟨k₁ * k₂ * k₃ * q, by positivity, h₁ ^ p₁ * h₂ ^ p₂ * h₃ ^ p₃,
    ⟨aux_sym_8660 (aux_sym_8660 (aux_lem_31749 h_step_52617 p₁) (aux_lem_31749 h_step_2741 p₂)) (aux_lem_31749 h_step_45061 p₃), fun y hy => ?_,
      max C₁ 0 ^ p₁ * max C₂ 0 ^ p₂ * max C₃ 0 ^ p₃ * Real.exp (k₁ * k₂ * k₃ * C₀), fun y hy => ?_⟩,
    fun h0 => ?_⟩
  · simp [h_step_31122 y hy, hp₃]
  · have hα : 0 ≤ U.α y := by
      unfold aux_sym_2191.α AuxNs5459.aux_sym_1914
      exact Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))
    have h_step_19676 : 0 ≤ B y + C₀ := by simpa using hC₀ y hy
    have step : ∀ {C t : ℝ} {f : X → ℂ}, ‖f y‖ ^ 2 ≤ C * Real.exp t → ∀ m : ℕ,
        ‖f y ^ m‖ ^ 2 ≤ max C 0 ^ m * Real.exp (m * t) := by
      intro C t f hf m
      rw [norm_pow, ← pow_mul, pow_mul', Real.exp_nat_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity)
        (hf.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le)) m
    have e₁ := step (hC₁ y hy) p₁
    have e₂ := step (hC₂ y hy) p₂
    have e₃ := step (h_step_28926 y hy) p₃
    simp only [Pi.mul_apply, Pi.pow_apply, norm_mul, mul_pow] at e₁ e₂ e₃ ⊢
    have key : (p₁ : ℝ) * ((k₁ : ℝ) • (φ + (1 / (q : ℝ)) • U.α)) y +
        (p₂ : ℝ) * ((k₂ : ℝ) • (φ' + (1 / (q : ℝ)) • U.α)) y + (p₃ : ℝ) * ((k₃ : ℝ) • ((e : ℝ) • B - U.α)) y ≤
          ↑k₁ * ↑k₂ * ↑k₃ * C₀ + (((k₁ * k₂ * k₃ * q : ℕ) : ℝ) • ((a : ℝ) • φ + (b : ℝ) • φ' + B)) y := by
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
      rw [← sub_nonneg]
      have hd : ↑k₁ * ↑k₂ * ↑k₃ * C₀ + ↑(k₁ * k₂ * k₃ * q) * (↑a * φ y + ↑b * φ' y + B y) -
          (↑p₁ * (↑k₁ * (φ y + 1 / ↑q * U.α y)) + ↑p₂ * (↑k₂ * (φ' y + 1 / ↑q * U.α y)) +
            ↑p₃ * (↑k₃ * (↑e * B y - U.α y))) = ↑k₁ * ↑k₂ * ↑k₃ * ((B y + C₀) + U.α y) := by
        simp only [p₁, p₂, p₃, hq]
        push_cast
        field_simp
        ring
      rw [hd]
      positivity
    have aux_sym_4200 := Real.exp_le_exp.2 key
    clear_value p₁ p₂ p₃ q
    rw [Real.exp_add, Real.exp_add, Real.exp_add] at aux_sym_4200
    have hM := mul_le_mul_of_nonneg_left aux_sym_4200
      (by positivity : (0 : ℝ) ≤ max C₁ 0 ^ p₁ * max C₂ 0 ^ p₂ * max C₃ 0 ^ p₃)
    refine (mul_le_mul (mul_le_mul e₁ e₂ (by positivity) (by positivity)) e₃ (by positivity)
      (by positivity)).trans ?_
    linear_combination hM
  · have := congrFun h0 x
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.zero_apply] at this h_step_25002
    exact mul_ne_zero h_step_25002 (pow_ne_zero _ h₃x) this

end aux_sym_5167.aux_sym_7962.Cone
