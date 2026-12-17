module
public import Proofs.Weierstrass.WeierstrassPrime3

@[expose] public section

namespace AuxNs3019.AuxNs531

open WeierstrassCurve

private lemma iff_of_ideal_lem_34 {R : Type*} [CommRing R] {q d a b : R} (hq : q ∣ d)
    (h : Ideal.Quotient.mk (Ideal.span {d}) a = Ideal.Quotient.mk (Ideal.span {d}) b) :
    q ∣ a ↔ q ∣ b := by
  have hab : q ∣ a - b := hq.trans (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp h))
  exact ⟨fun ha => by simpa using dvd_sub ha hab, fun hb => by simpa using dvd_add hb hab⟩

private lemma iff_of_prime_lem_23 {p : ℕ} [Fact p.Prime] {x y : ℤ_[p]} (hx : x ≠ 0)
    (hy : y ≠ 0) (h : x.valuation = y.valuation) (j : ℕ) :
    (p : ℤ_[p]) ^ j ∣ x ↔ (p : ℤ_[p]) ^ j ∣ y := by
  rw [← Ideal.mem_span_singleton, ← Ideal.mem_span_singleton,
    PadicInt.mem_span_pow_iff_le_valuation x hx, PadicInt.mem_span_pow_iff_le_valuation y hy, h]

theorem aux_lem_27994 : weierstrassPrimeDef_34 := by
  intro p _ W W' κ T hT h_step_14244 h₁ h₂ h₃ h₄ h₆ h_step_49070 aux_sym_6589 hΔ hW
  set f := Ideal.Quotient.mk (Ideal.span {(p : ℤ_[p]) ^ T})
  have h_step_19746 : f W'.a₄ = f W.a₄ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h₄)
  have h_step_40617 : f W'.a₆ = f W.a₆ := Ideal.Quotient.eq.mpr (Ideal.mem_span_singleton.mpr h₆)
  have aux_sym_5060 : W'.map f = W.map f := by
    ext <;> simp [h₁, h₂, h₃, h_step_19746, h_step_40617]
  have hb₂ : W'.b₂ = W.b₂ := by simp [b₂, h₁, h₂]
  have h_step_44475 : f W'.b₆ = f W.b₆ := by simpa using congrArg b₆ aux_sym_5060
  have h_step_54017 : f W'.b₈ = f W.b₈ := by simpa using congrArg b₈ aux_sym_5060
  have hc₄ : f W'.c₄ = f W.c₄ := by simpa using congrArg c₄ aux_sym_5060
  have hdisc : f (aux_sym_4929 W') = f (aux_sym_4929 W) := by
    simp only [aux_sym_4929, map_sub, map_add, map_mul, map_pow, map_ofNat, h₂, h_step_19746, h_step_40617]
  have h_step_30468 : f (W'.a₄ ^ 2 - 4 * W.a₂ * W'.a₆) = f (W.a₄ ^ 2 - 4 * W.a₂ * W.a₆) := by
    simp only [map_sub, map_mul, map_pow, map_ofNat, h_step_19746, h_step_40617]
  have tr := fun {a b : ℤ_[p]} (h : f a = f b) {q : ℤ_[p]} (hq : q ∣ (p : ℤ_[p]) ^ T) =>
    iff_of_ideal_lem_34 hq h
  have h_step_46658 := iff_of_prime_lem_23 h_step_49070 hΔ aux_sym_6589
  cases κ
  case ctor_5 n =>
    have hn := h_step_14244 n rfl
    cases n <;>
      simp (disch := first | exact pow_dvd_pow _ (by omega) | exact dvd_pow_self _ (by omega))
        only [weierstrassDef_58, HasStarOrdersInternal, SatisfiesStarConditionInternal, AuxNs631, h₁, h₂, h₃,
          tr h_step_19746, tr h_step_40617, tr h_step_44475, tr h_step_30468, tr hdisc] at hW ⊢ <;>
      exact hW
  all_goals
    simp (disch := first | exact pow_dvd_pow _ (by omega) | exact dvd_pow_self _ (by omega))
      only [weierstrassDef_58, HasCuspAtOriginInternal, AuxNs631, h₁, h₂, h₃, hb₂, h_step_46658,
        tr h_step_19746, tr h_step_40617, tr h_step_44475, tr h_step_54017, tr hc₄] at hW ⊢
    exact hW

end AuxNs3019.AuxNs531
