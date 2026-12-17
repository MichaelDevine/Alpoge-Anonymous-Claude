import Proofs.WittVector.WittNumberFieldPlace23

noncomputable section
namespace aux_sym_5167.AuxNs1036
open aux_sym_4249 aux_sym_4249.AuxNs4096.aux_sym_9450 MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391
  aux_sym_5167.aux_sym_10678.AuxNs243 aux_sym_349
open aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.aux_sym_5681
open aux_sym_5167.V.aux_sym_309 (specialize AuxNs5676 aux_sym_311 auxDef_230)
open aux_sym_5167.V.aux_sym_7037 (aux_sym_388 numberFieldSumDef_3)
open aux_sym_4157 (ht)
open Fintype (card)

private theorem aeval_eq_of_mvpoly_lem_241 {γ ι F : Type} [Field F] (c : γ → F) (t : ι → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_636 c t P = aeval (Sum.elim c t) P := by
  simp [aux_sym_636, aeval_def, algebraMap_int_eq]

private theorem le_of_number_field_mvpoly_lem_10 {γ ι : Type} [Fintype γ] [Fintype ι] {G : ℕ → ℕ}
    (quot : numberFieldSumDef_3 G) {g : ℕ}
    (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type) [Field F] [NumberField F] (J : ℝ) (c : γ → F)
    (t : ι → F)
    (aux_sym_5952 : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J) (hct : ∀ l, ht (t l) ≤ g * J)
    {P D : MvPolynomial (γ ⊕ ι) ℤ}
    (hP : aux_sym_388 g P) (h_step_46571 : aux_sym_388 g D) (hD : aux_sym_636 c t D ≠ 0) :
    ht (aux_sym_636 c t P / aux_sym_636 c t D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  have hq : aux_sym_5167.V.aux_sym_7037.AuxNs6360 g (Sum.elim c t) (aux_sym_636 c t P / aux_sym_636 c t D) := by
    refine ⟨P, D, hP, h_step_46571, ?_, ?_⟩
    · rwa [← aeval_eq_of_mvpoly_lem_241]
    · rw [← aeval_eq_of_mvpoly_lem_241, ← aeval_eq_of_mvpoly_lem_241, mul_div_cancel₀ _ hD]
  have h := quot g F (γ ⊕ ι) (Sum.elim c t) _ hq
  have h_step_35628 : (0 : ℝ) ≤ J := zero_le_one.trans aux_sym_5952
  have hsum : ∑ l, ht (Sum.elim c t l) ≤ (g : ℝ) * J + g * (g * J) := by
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ a, ht (c a) ≤ (g : ℝ) * J := by
      calc ∑ a, ht (c a) ≤ ∑ _a : γ, J := Finset.sum_le_sum fun a _ => hc a
        _ = (card γ : ℝ) * J := by simp
        _ ≤ (g : ℝ) * J := mul_le_mul_of_nonneg_right (by exact_mod_cast hγ) h_step_35628
    have h2 : ∑ l, ht (t l) ≤ (g : ℝ) * (g * J) := by
      calc ∑ l, ht (t l) ≤ ∑ _l : ι, (g : ℝ) * J := Finset.sum_le_sum fun l _ => hct l
        _ = (card ι : ℝ) * (g * J) := by simp
        _ ≤ (g : ℝ) * (g * J) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hι) (mul_nonneg (Nat.cast_nonneg _) h_step_35628)
    linarith
  have hG : (0 : ℝ) ≤ G g := Nat.cast_nonneg _
  calc ht (aux_sym_636 c t P / aux_sym_636 c t D) ≤ G g * (1 + ∑ l, ht (Sum.elim c t l)) := h
    _ ≤ G g * (((g : ℝ) * g + g + 1) * J) := by
      refine mul_le_mul_of_nonneg_left ?_ hG
      nlinarith
    _ = (G g * (g * g + g + 1) : ℕ) * J := by push_cast; ring
theorem le_of_number_field_card_lem_4 {γ ι ζ φ μ κ : Type} [Fintype γ] [Fintype ι] (𝒜 : AuxNs5089 γ ι ζ φ μ κ)
    {G : ℕ → ℕ}
    (quot : numberFieldSumDef_3 G) {g : ℕ} (hsize : 𝒜.AuxNs32 g) (hγ : card γ ≤ g) (hι : card ι ≤ g) (F : Type)
        [Field F]
    [NumberField F] (J : ℝ) (c : γ → F) (t : ι → F) (aux_sym_5952 : 1 ≤ J) (hc : ∀ a, ht (c a) ≤ J)
    (hct : ∀ l, ht (t l) ≤ g * J) (hD : aux_sym_636 c t 𝒜.D ≠ 0) :
    (∀ j f i, ht (aux_sym_636 c t (𝒜.z j f i) / aux_sym_636 c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J) ∧
      ∀ j f, ht (aux_sym_636 c t (𝒜.β j f) / aux_sym_636 c t 𝒜.D) ≤ (G g * (g * g + g + 1) : ℕ) * J := by
  obtain ⟨h_step_46571, hz, hβ, -⟩ := hsize
  exact ⟨fun j f i => le_of_number_field_mvpoly_lem_10 quot hγ hι F J c t aux_sym_5952 hc hct (hz j f i) h_step_46571 hD,
    fun j f => le_of_number_field_mvpoly_lem_10 quot hγ hι F J c t aux_sym_5952 hc hct (hβ j f) h_step_46571 hD⟩

end aux_sym_5167.AuxNs1036
