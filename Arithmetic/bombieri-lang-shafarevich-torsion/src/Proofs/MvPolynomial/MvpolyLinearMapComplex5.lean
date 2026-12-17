import Proofs.LinearMap.LinearMapComplexOption
import Proofs.MvPolynomial.MvpolyPolyAlgHom6

namespace AuxNs2315

open AuxNs4304

private theorem AuxNs4501.aux_lem_21 {n : ℕ} {z : ℂ} (h : AuxNs4501 n z) : IsAlgebraic ℚ z := by
  obtain ⟨l, -, hl, rfl⟩ := h
  refine (IsIntegral.multiset_sum fun ζ hζ => ?_).isAlgebraic
  obtain ⟨k, hk, e⟩ := isOfFinOrder_iff_pow_eq_one.1 (hl ζ hζ)
  exact IsIntegral.of_pow hk (e ▸ isIntegral_one)

theorem System.aux_lem_3652 {σ ι S κ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ}
    (X : System σ ι S B) {y : κ → ι} {f : ι} {l : κ} (hκ : Fintype.card κ ≤ B) (hy : X.auxDef_5007 y)
    (hl : X.AuxNs4911 y (y l)) (aux_sym_8036 : ∃ p ∈ X.aux_decl_194, p (y l) ≠ 0) {C : ℝ}
    (bound : ∀ s, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖) :
    AuxNs1399 X.aux_decl_194 (fun p => p ∘ y) fun p => p f := by
  obtain ⟨p₀, hp₀, h₀⟩ := aux_sym_8036
  obtain ⟨G, h₁, h₂, h₃⟩ := mvpoly_complex_ne_zero_of_finrank_lem_3 (τ := Option σ) (E := ℂ × (σ → ℂ))
    (T := X.aux_decl_843 y f) (by simp [add_comm]) (r := aux_decl_865 B) (C := C) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.complex_analytic_eq_zero_lem_5 X.complex_lem_5 hy hl) (o := some l) ⟨_, ⟨p₀, hp₀, rfl⟩, h₀⟩
    (System.ne_zero_of_complex_option_lem X.complex_lem_5 (some l) hl) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩
      obtain ⟨s', aux_sym_444, h_step_26704, d, -, e⟩ := X.reduce s ξ hξ
      rw [e, smul_smul]
      change ‖(c * d) • X.value s' aux_sym_444 f‖ ≤ C * ‖(c * d) • (X.value s' aux_sym_444 ∘ y)‖
      rw [norm_smul, norm_smul, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (bound s' aux_sym_444 h_step_26704) (norm_nonneg _))
    (System.eventually_nhds_eq_zero_of_mvpoly_lem_2 X.complex_lem_5) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := aux_lem_10745 σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  obtain ⟨Q, k₁, k₂, k₃, k₄⟩ := X.mvpoly_complex_ne_zero_of_card_lem ⟨p₀, hp₀⟩ (fun o : Option κ => o.elim f y)
    (by simpa using hκ) (P := G) h₁ (fun p hp => h₃ _ ⟨p, hp, rfl⟩) (e := Finsupp.single none (aux_decl_865 B)) h₂
  refine AuxNs1399.of_mvpoly_complex_lem_54 k₁ k₂ (fun d => (k₃ d).aux_lem_21) fun p hp => ?_
  refine Eq.trans (congrArg (fun x => MvPolynomial.eval x Q) (funext fun o => ?_)) (k₄ p hp)
  cases o <;> rfl

end AuxNs2315
