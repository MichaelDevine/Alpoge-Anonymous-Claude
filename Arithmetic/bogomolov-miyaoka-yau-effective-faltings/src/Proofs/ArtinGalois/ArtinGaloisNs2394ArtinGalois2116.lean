module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot
public import Proofs.PolynomialRings.ArtinGaloisNs2394ArtinGalois1890
public import Proofs.ArtinGalois.ArtinGaloisNs2394ArtinGalois2228

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs2394

theorem artin_galois_prop_lem_2116 (S : MatrixLinearNs708) {g₁ g₂ : ℕ} {θ : S.k} {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω]
    [Algebra S.k Ω] [Algebra S.E Ω] [IsScalarTower S.k S.E Ω] {ArtinGaloisNs444 : S.G.CoreArithmeticNs62 Ω} {o : Fin (S.r + 1)}
    {ξ : Fin (S.r + 1) → Ω} {T : Finset (Fin (S.r + 1))} (Ψ : S.PolynomialRingsNs368 g₁ ArtinGaloisNs444 o ξ T) {R : ℕ} (hR : R ≠ 0)
    {o' : Fin (S.r + 1)} {val_fld_48 : Fin (S.r + 1) → Ω} (C : IntermediateField S.E Ω) (Γ : S.PolynomialRingsNs1844 g₂ θ (R • ArtinGaloisNs444) o' val_fld_48 C)
    {N : ℕ} (y : Fin N → Fin (S.r + 1) → C)
    (h_step_hyp_14332 : ∀ D' : Derivation S.E C C, (∀ j l, D' (y j l) = 0) → D' = 0) (D : Derivation S.E Ω Ω)
    (hD : ∀ j l, D (algebraMap C Ω (y j l)) = 0) (l : Fin (S.r + 1)) : D (Ψ.η l) = 0 := by
  classical
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  have : CharZero C := charZero_of_injective_algebraMap (algebraMap S.E C).injective
  have hC : ∀ c : C, D (algebraMap C Ω c) = 0 := fun c => by
    have halg := ArtinGaloisNs24.artin_galois_prop_lem_2228 (E := S.E) (fun matrix_det_prod_ne_zero_lem : Fin N × Fin (S.r + 1) => y matrix_det_prod_ne_zero_lem.1 matrix_det_prod_ne_zero_lem.2) c
      fun D' hD' => by rw [h_step_hyp_14332 D' fun j l => hD' (j, l), Derivation.zero_apply]
    exact MatrixLinearNs1930.matrix_linear_eq_zero_lem_1238
      (((D.compAlgebraMap C) : Derivation S.E C Ω).restrictScalars ℚ) (x := c) (by
        rintro _ ⟨matrix_det_prod_ne_zero_lem, rfl⟩
        exact hD matrix_det_prod_ne_zero_lem.1 matrix_det_prod_ne_zero_lem.2) halg
  have hu : ∀ i, D (algebraMap C Ω (Γ.u i)) = 0 := fun i => hC _
  have hΓ : ∀ i, ∑ b, Γ.lam i b • S.artinGaloisDef_1510 D ArtinGaloisNs444 b = 0 := fun i => by
    have h := (Γ.kernel D).1 hu i
    rw [WittSubspaceNs842.matrix_linear_eq_lem_4690] at h
    simp only [Pi.smul_apply, smul_comm (Γ.lam i _) R, ← Finset.smul_sum] at h
    exact (smul_eq_zero.1 h).resolve_left hR
  have himp : ∀ v : Fin S.ω.g → S.E, (∀ i, ∑ b, Γ.lam i b * v b = 0) → ∀ i, ∑ a, Ψ.lam i a * v a = 0 := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨D', hD'⟩ := (Γ.constant v).1 core_arithmetic_eq_lem_15176
    have hR' : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 hR
    have hw : ∃ D'', S.artinGaloisDef_1510 D'' ArtinGaloisNs444 = fun a => algebraMap S.E Ω ((R : S.E)⁻¹ * v a) := by
      refine ⟨D', funext fun a => ?_⟩
      have h := congrFun hD' a
      rw [WittSubspaceNs842.matrix_linear_eq_lem_4690, Pi.smul_apply, nsmul_eq_mul] at h
      have h_step_hyp_17280 : (R : Ω) ≠ 0 := Nat.cast_ne_zero.2 hR
      rw [map_mul, map_inv₀, map_natCast, ← h]
      field_simp
    intro i
    have h := (Ψ.frame _).2 hw i
    simp only [mul_left_comm (Ψ.lam i _), ← Finset.mul_sum] at h
    exact (mul_eq_zero.1 h).resolve_left (inv_ne_zero hR')
  exact Ψ.val_fld_412 D (ArtinGaloisNs24.sum_eq_zero_lem_64 Γ.lam Ψ.lam himp _ hΓ) l

end Corollaries.LogCotangent.ArtinGaloisNs2394
