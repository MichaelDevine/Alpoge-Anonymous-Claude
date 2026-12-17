module
public import Proofs.Galois.GaloisIntermediateFieldNumberField24
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly82
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly83

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs3294.AuxNs5236

theorem eq_zero_of_intermediate_field_derivation_lem_13 (S : AuxNs1802) {g₁ g₂ : ℕ} {θ : S.k} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {aux_sym_1448 : S.G.AuxStruct13 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} (Ψ : S.AuxNs1184 g₁ aux_sym_1448 o ξ T) {R : ℕ} (hR : R ≠ 0)
    {o' : Fin (S.r + 1)} {aux_sym_444 : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.AuxNs5504 g₂ θ (R • aux_sym_1448) o' aux_sym_444 C)
    {N : ℕ} (y : Fin N → Fin (S.r + 1) → C)
    (h_step_12634 : ∀ D' : Derivation S.E C C, (∀ j l, D' (y j l) = 0) → D' = 0) (D : Derivation S.E Ω Ω)
    (hD : ∀ j l, D (algebraMap C Ω (y j l)) = 0) (l : Fin (S.r + 1)) : D (Ψ.η l) = 0 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap S.E C).injective
  have hC : ∀ c : C, D (algebraMap C Ω c) = 0 := fun c => by
    have halg := AuxNs185.intermediate_field_of_derivation_lem_2 (E := S.E) (fun aux_sym_6436 : Fin N × Fin (S.r + 1) => y aux_sym_6436.1 aux_sym_6436.2) c
      fun D' hD' => by rw [h_step_12634 D' fun j l => hD' (j, l), Derivation.zero_apply]
    exact IntermediateFieldDerivationNs38.eq_zero_of_intermediate_field_derivation_lem_14
      (((D.compAlgebraMap C) : Derivation S.E C Ω).restrictScalars ℚ) (x := c) (by
        rintro _ ⟨aux_sym_6436, rfl⟩
        exact hD aux_sym_6436.1 aux_sym_6436.2) halg
  have hu : ∀ i, D (algebraMap C Ω (Γ.u i)) = 0 := fun i => hC _
  have hΓ : ∀ i, ∑ b, Γ.lam i b • S.derivationDef_128 D aux_sym_1448 b = 0 := fun i => by
    have h := (Γ.kernel D).1 hu i
    rw [AuxNs4808.eq_of_derivation_lem_233] at h
    simp only [Pi.smul_apply, smul_comm (Γ.lam i _) R, ← Finset.smul_sum] at h
    exact (smul_eq_zero.1 h).resolve_left hR
  have himp : ∀ v : Fin S.ω.g → S.E, (∀ i, ∑ b, Γ.lam i b * v b = 0) → ∀ i, ∑ a, Ψ.lam i a * v a = 0 := by
    intro v aux_sym_6589
    obtain ⟨D', hD'⟩ := (Γ.constant v).1 aux_sym_6589
    have hR' : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 hR
    have hw : ∃ D'', S.derivationDef_128 D'' aux_sym_1448 = fun a => algebraMap S.E Ω ((R : S.E)⁻¹ * v a) := by
      refine ⟨D', funext fun a => ?_⟩
      have h := congrFun hD' a
      rw [AuxNs4808.eq_of_derivation_lem_233, Pi.smul_apply, nsmul_eq_mul] at h
      have h_step_15249 : (R : Ω) ≠ 0 := Nat.cast_ne_zero.2 hR
      rw [map_mul, map_inv₀, map_natCast, ← h]
      field_simp
    intro i
    have h := (Ψ.frame _).2 hw i
    simp only [mul_left_comm (Ψ.lam i _), ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hR')
  exact Ψ.aux_sym_1057 D (AuxNs185.sum_eq_zero_lem_12 Γ.lam Ψ.lam himp _ hΓ) l

end AuxNs3019.AuxNs3294.AuxNs5236
