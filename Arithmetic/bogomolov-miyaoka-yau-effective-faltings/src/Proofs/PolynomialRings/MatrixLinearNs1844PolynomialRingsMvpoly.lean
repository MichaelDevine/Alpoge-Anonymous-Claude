module
public import Proofs.PolynomialRings.LogCotangentPolynomialRingsEqPart11
public import Proofs.PolynomialRings.MatrixLinearNs1844Bij

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1844
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_818 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_step_hyp_5954 : MvpolyPolyStruct230 G) {E Ω₁ ι κ : Type} [Field E]
    [Field Ω₁] [CharZero Ω₁] [Algebra E Ω₁] [Fintype κ] (W : ι → Ω₁) (T' : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T' => W t) (m : ℕ) (hsize : ∀ i, AlgOfSize m (fun t : T' => W t) (W i))
    (hcard : Fintype.card T' ≤ m) (hκ : Fintype.card κ ≤ m) (artinGaloisDef_1172 : ι → E) (hspec : PolynomialRingsNs808 E W artinGaloisDef_1172)
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded2 (G^[50] m) h → aeval artinGaloisDef_1172 h = 0 → aeval W h = 0)
    (σ : E →+* E) (a b : κ → ι) (hab : ∀ j, artinGaloisDef_1172 (b j) = σ (artinGaloisDef_1172 (a j))) : Specialises (W ∘ a) (W ∘ b) := by
  let B : ArtinGaloisNs758 := { K := Ω₁, τ := T', y := fun t => W t, indep := hind }
  refine h_step_hyp_5954 B m κ (W ∘ a) ⟨hcard, hκ, fun j => hsize (a j)⟩ Ω₁ (W ∘ b) fun h hb h0 => ?_
  have h1 : aeval (artinGaloisDef_1172 ∘ a) h = 0 := by
    have e1 : aeval W (MvPolynomial.map (algebraMap ℤ E) (rename a h)) = aeval (W ∘ a) h := by
      rw [aeval_map_algebraMap, aeval_rename]
    have e2 : aeval artinGaloisDef_1172 (MvPolynomial.map (algebraMap ℤ E) (rename a h)) = aeval (artinGaloisDef_1172 ∘ a) h := by
      rw [aeval_map_algebraMap, aeval_rename]
    rw [← e2]
    exact hspec _ (by rw [e1, h0])
  have h2 : aeval (artinGaloisDef_1172 ∘ b) h = 0 := by
    have e : (artinGaloisDef_1172 ∘ b) = fun j => σ.toIntAlgHom ((artinGaloisDef_1172 ∘ a) j) := funext fun j => hab j
    rw [e, ← MvPolynomial.comp_aeval_apply]
    simp [h1]
  have h3 := hrel (rename b h) ((hb.mono (hG.core_arithmetic_le_lem_2330 (by norm_num : 1 ≤ 50) le_rfl)).rename b)
    (by rw [aeval_rename]; exact h2)
  rwa [aeval_rename] at h3

theorem log_sum_ne_zero_lem {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (h_step_hyp_5954 : MvpolyPolyStruct230 G) {E Ω₁ ι κ : Type} [Field E]
    [Field Ω₁] [IsAlgClosed Ω₁] [CharZero Ω₁] [Algebra E Ω₁] [Fintype κ] (W : ι → Ω₁) (T' : Finset ι)
    (hind : AlgebraicIndependent ℚ fun t : T' => W t) (m : ℕ) (hsize : ∀ i, AlgOfSize m (fun t : T' => W t) (W i))
    (hcard : Fintype.card T' ≤ m) (hκ : Fintype.card κ ≤ m) (artinGaloisDef_1172 : ι → E) (hspec : PolynomialRingsNs808 E W artinGaloisDef_1172)
    (hrel : ∀ h : MvPolynomial ι ℤ, Bounded2 (G^[50] m) h → aeval artinGaloisDef_1172 h = 0 → aeval W h = 0)
    (σ : E ≃+* E) (a b : κ → ι) (hab : ∀ j, artinGaloisDef_1172 (b j) = σ (artinGaloisDef_1172 (a j))) :
    ∃ s : Ω₁ ≃+* Ω₁, ∀ j, s (W (a j)) = W (b j) :=
  polynomial_rings_eq_lem_152 (W ∘ a) (W ∘ b)
    (polynomial_rings_prop_of_mvpoly_poly_lem_818 hG h_step_hyp_5954 W T' hind m hsize hcard hκ artinGaloisDef_1172 hspec hrel σ a b hab)
    (polynomial_rings_prop_of_mvpoly_poly_lem_818 hG h_step_hyp_5954 W T' hind m hsize hcard hκ artinGaloisDef_1172 hspec hrel σ.symm.toRingHom b a fun j => by
      rw [hab j]; simp)

end Corollaries.LogCotangent.MatrixLinearNs1844
