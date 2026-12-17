import Proofs.MvPolynomial.MvpolyPolyFinrankNeZero
import Proofs.MvPolynomial.MvpolyComplexAnalytic5
import Proofs.MvPolynomial.MvpolySubmoduleLinearMapNeZero
import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpolyEq3

namespace AuxNs2315

theorem System.complex_lem_5 {σ ι S : Type} [Fintype σ] [Fintype ι] [Fintype S] {B : ℕ} (X : System σ ι S B) (s : S) :
    AnalyticOnNhd ℂ (X.value s) X.domain := fun ξ hξ =>
  analyticAt_pi_iff.2 fun i => (X.aux_sym_1989 s i).choose_spec.1.complex_lem_5 X.isOpen ξ hξ

theorem aux_lem_29037 : mvpolyComplexCoeffDef_16 := by
  intro σ ι S κ _ _ _ _ B X y f hy hf
  obtain ⟨C, hC⟩ := System.aux_sym_385 X.complex_lem_5 hf
  obtain ⟨G, h₁, h₂, h₃⟩ := mvpoly_complex_ne_zero_of_finrank_lem_5 (τ := Option σ) (E := ℂ × (σ → ℂ)) (by simp [add_comm])
    (r := aux_decl_865 B) (by
      rintro _ ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ d hd
      exact ⟨_, ⟨s, ξ, hξ, d * c, mul_ne_zero hd hc, rfl⟩, by funext o; simp [mul_assoc]⟩)
    (System.aux_lem_7012 X.complex_lem_5 hy hf) (System.ne_zero_of_complex_lem_51 X.complex_lem_5 hf) hC
    (System.eventually_nhds_eq_zero_of_mvpoly_lem_2 X.complex_lem_5) fun L => by
      obtain ⟨P, h₁, h₂, h₃⟩ := aux_lem_10745 σ ι S B X (L ∘ₗ LinearMap.funLeft ℂ ℂ fun o : Option κ => o.elim f y)
      exact ⟨P, h₁, h₂, by rintro _ ⟨p, hp, rfl⟩; exact h₃ p hp⟩
  exact ⟨G, h₁, h₂, fun p hp => h₃ _ ⟨p, hp, rfl⟩⟩

theorem aux_lem_2919 : numberFieldFinrankRingHomDef_48 := aux_lem_25372 aux_lem_29037

end AuxNs2315
