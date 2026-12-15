import Proofs.WittSubspace.FixedDegreeSystemSubmodulePrime6Part2

noncomputable section
namespace Arithmetic2.FixedDegree
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
  Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs42 WittSubspaceNs70
open Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.WittSubspaceNs612
open Arithmetic2.V.WittSubspaceNs60 (specialize CoreArithmeticNs3336 WittSubspaceNs64 WittSubspaceStruct6)
open Arithmetic2.V.EffectiveForm (Bounded2 IsSumLePred28)
open AbcStatement (ht)
open Fintype (card)

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1348 {γ ι F : Type} [Field F] (c : γ → F) (t : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 c t P = aeval (Sum.elim c t) P := by
  simp [abelianHeightsDef_36, aeval_def, algebraMap_int_eq]

private theorem polynomial_rings_le_of_mvpoly_poly_lem_170 {γ ι : Type} [Fintype γ] [Fintype ι] {G : ℕ → ℕ}
    (quot : IsSumLePred28 G) {g : ℕ}
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F)
    (t : ι → F)
    (matrix_eq_zero_lem_168 : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J) (hct : ∀ l, ht (t l) ≤ g * J)
    {P D : MvPolynomial (γ ⊕ ι) ℤ}
    (hP : Bounded2 g P) (h_step_hyp_52604 : Bounded2 g D) (hD : abelianHeightsDef_36 c t D ≠ 0) :
    ht (abelianHeightsDef_36 c t P / abelianHeightsDef_36 c t D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  have hq : Arithmetic2.V.EffectiveForm.QuotOfSize g (Sum.elim c t) (abelianHeightsDef_36 c t P / abelianHeightsDef_36 c t D) := by
    refine ⟨P, D, hP, h_step_hyp_52604, ?_, ?_⟩
    · rwa [← polynomial_rings_eq_of_mvpoly_poly_lem_1348]
    · rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1348, ← polynomial_rings_eq_of_mvpoly_poly_lem_1348, mul_div_cancel₀ _ hD]
  have h := quot g F (γ ⊕ ι) (Sum.elim c t) _ hq
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := zero_le_one.trans matrix_eq_zero_lem_168
  have hsum : ∑ l, ht (Sum.elim c t l) ≤ (g : ℝ) * J + g * (g * J) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ a, ht (c a) ≤ (g : ℝ) * J := by
      calc ∑ a, ht (c a) ≤ ∑ _a : γ, J := Finset.sum_le_sum fun a _ => hc a
        _ = (card γ : ℝ) * J := by simp
        _ ≤ (g : ℝ) * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) h_lt_hyp_1466
    have h2 : ∑ l, ht (t l) ≤ (g : ℝ) * (g * J) := by
      calc ∑ l, ht (t l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hct l
        _ = (card ι : ℝ) * (g * J) := by simp
        _ ≤ (g : ℝ) * (g * J) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (mul_nonneg (Nat.cast_nonneg _) h_lt_hyp_1466)
    linarith
  have hG : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (abelianHeightsDef_36 c t P / abelianHeightsDef_36 c t D) ≤ G g * (1 + ∑ l, ht (Sum.elim c t l)) := h
    _ ≤ G g * (((g : ℝ) * g + g + 1) * J) := by
      refine mul_le_mul_of_nonneg_left ?_ hG
      nlinarith
    _ = (G g * (g * g + g + 1) : ℕ) * J := by push_cast; ring
theorem polynomial_rings_le_lem_1766 {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] (𝒜 : WittSubspaceSystemNs γ ι ζ φ μ κ)
    {G : ℕ → ℕ}
    (quot : IsSumLePred28 G) {g : ℕ} (hsize : 𝒜.PolynomialRingsNs10 g) (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type)
        [Field F]
    [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (matrix_eq_zero_lem_168 : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J)
    (hct : ∀ l, ht (t l) ≤ g * J) (hD : abelianHeightsDef_36 c t 𝒜.D ≠ 0) :
    (∀ j f i, ht (abelianHeightsDef_36 c t (𝒜.z j f i) / abelianHeightsDef_36 c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J) ∧
      ∀ j f, ht (abelianHeightsDef_36 c t (𝒜.β j f) / abelianHeightsDef_36 c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  obtain ⟨h_step_hyp_52604, hz, hβ, -⟩ := hsize
  exact ⟨fun j f i => polynomial_rings_le_of_mvpoly_poly_lem_170 quot hγ hι F J c t matrix_eq_zero_lem_168 hc hct (hz j f i) h_step_hyp_52604 hD,
    fun j f => polynomial_rings_le_of_mvpoly_poly_lem_170 quot hγ hι F J c t matrix_eq_zero_lem_168 hc hct (hβ j f) h_step_hyp_52604 hD⟩

end Arithmetic2.FixedDegree
