import Proofs.IntermediateField.IntermediateFieldNumberFieldMatrix5
import Proofs.NumberField.NumberFieldMvpolyPolyIff2

namespace AuxNs4304

open Module NumberField SchemeGaloisNs

theorem AuxNs295.aux_lem_57 {β : ℕ → ℕ} (h : AuxNs295 β) (r : ℕ) : ∃ H : ℕ → ℕ, Computable H ∧ (∀ n, r ≤ H n) ∧
    ∀ n, numberFieldFinrankRingHomDef_20 (β n) n fun {_ _ _ g} F => ∃ X : aux_sym_280 g (H n).factorial _ _, F.AuxNs151 X := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨fun n => H n + r, AuxNs1944.aux_sym_7783.add hH (.const r), fun _ => le_add_self, fun n K _ A e g F a b c d => ?_⟩
  obtain ⟨X, hX⟩ := h n K A e g F a b c d
  obtain ⟨q, hq⟩ := Nat.factorial_dvd_factorial (Nat.le_add_right (H n) r)
  exact ⟨{ X with
    ne_zero := Nat.factorial_ne_zero _
    exponent := fun l => by rw [hq, mul_nsmul, map_nsmul, X.exponent, nsmul_zero] }, hX⟩

attribute [local irreducible] Computable in
theorem of_computable_lem_19 {β : ℕ → ℕ} (hβ : Computable β) (frames : numberFieldRingHomComplexDef_13) (linear : AuxNs128)
    (covers : AuxNs295 β) (aux_sym_6539 : complexComputableDef_3 β) (aux_sym_1685 : numberFieldRingHomComplexDef_6) (aux_sym_6812 : numberFieldPrimeDef)
    (aux_sym_4036 : submoduleComplexDef_5) : numberFieldFinrankComputableDef β := by
  obtain ⟨k, hk, aux_sym_843, covers⟩ := covers.aux_lem_57 6
  obtain ⟨B, hB, aux_sym_6539⟩ := aux_sym_6539
  have h₁ : Computable fun n => auxDef_9565 (β n) (k n).factorial := by
    unfold auxDef_9565 auxDef_1742
    fun_prop
  have h₂ : Computable fun n => B n (auxDef_9565 (β n) (k n).factorial) := hB.comp .id h₁
  obtain ⟨D, hD, eq⟩ : ∃ D : ℕ → ℕ, Computable D ∧ ∀ n, auxDef_6211 (β n) n (k n).factorial
      (B n (auxDef_9565 (β n) (k n).factorial)) + n * B n (auxDef_9565 (β n) (k n).factorial) *
        (2 * auxDef_9565 (β n) (k n).factorial ^ 2) + B n (auxDef_9565 (β n) (k n).factorial) = D n :=
    ⟨_, AuxNs1944.aux_sym_7783.add (AuxNs1944.aux_sym_7783.add (computable_lem_392 hβ (by fun_prop) h₂) (AuxNs1944.aux_sym_7783.mul (AuxNs1944.aux_sym_7783.mul .id h₂)
      (AuxNs1944.aux_sym_7783.mul (.const 2) (AuxNs1944.aux_sym_7783.pow h₁ (.const 2))))) h₂, fun _ => rfl⟩
  obtain ⟨H, hH, eq'⟩ : ∃ H : ℕ → ℕ, Computable H ∧ ∀ n, 3 ^ (D n * D n) = H n := ⟨_, by fun_prop, fun _ => rfl⟩
  refine ⟨fun n => (H n * H n) ^ H n * 2 ^ H n * H n ^ H n + H n + ((k n).factorial + D n + D n), by fun_prop,
    fun K _ n A hn hd aux_sym_8326 ⟨d₂, good⟩ => ?_⟩
  have d₁ := hd.trans (min_le_left _ _)
  have hK := And.intro (hd.trans (min_le_right _ _)) aux_sym_8326
  have := AlgebraicClosure.isAlgebraic ℚ
  let e : aux_sym_4014 →+* ℂ := (IsAlgClosed.lift : aux_sym_4014 →ₐ[ℚ] ℂ)
  obtain ⟨F⟩ := ((frames K).2 A e).1
  obtain ⟨X, cover⟩ := covers n K A e _ F d₁ d₂ hK good
  have k₀ := X.ne_zero
  obtain ⟨c, ω, c₀, h, low⟩ := aux_sym_6539 n (auxDef_9565 (β n) (k n).factorial) K A e _ F d₁ d₂ hK good _
    (auxDef_9565 (dim A) (k n).factorial) X (by unfold auxDef_9565 auxDef_1742; positivity)
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (aux_le_lem_9293 (by omega) d₂)))
    ((dvd_mul_right _ _).mul_right _) cover
  obtain ⟨m, C, p, q, r, -⟩ := aux_lem_11746 frames linear aux_sym_1685 aux_sym_4036 cover d₂ hn hK.1
    ((aux_sym_6812 K n).2 fun p _ lt q => lt.not_ge
      ((Nat.le_of_dvd (Int.natAbs_pos.2 (discr_ne_zero K)) (Int.natCast_dvd.1 q)).trans aux_sym_8326))
    ⟨le_rfl, good⟩ c₀ h low (eq n) (eq' n)
  exact ⟨_, m, C, .trans (by decide) (Nat.factorial_dvd_factorial (aux_sym_843 n)), p, q, r⟩

end AuxNs4304
