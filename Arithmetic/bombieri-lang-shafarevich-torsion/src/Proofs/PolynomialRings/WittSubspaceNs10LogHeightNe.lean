import Proofs.PolynomialRings.WittSubspaceNs10LogStruct48

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville MvPolynomial NumberField WittSubspaceNs70

namespace ArtinGaloisNs60

variable {F : Type} [Field F] [NumberField F]

theorem log_height_ne_zero_lem_4 (x : 𝓞 F) : 0 ≤ logHeightFinrankDef_2 x :=
  Real.log_nonneg (le_max_left _ _)

theorem log_height_eq_zero_lem_14 : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  simp [logHeightFinrankDef_2, house]

theorem polynomial_rings_eq_zero_lem_246 : logHeightFinrankDef_2 (-1 : 𝓞 F) = 0 := by
  have h : house (-1 : F) = 1 := by
    simpa using house_intCast (K := F) (-1)
  simp [logHeightFinrankDef_2, h]

theorem coeff_exists_of_mvpoly_poly_lem_8 {R σ τ : Type} [CommSemiring R] {f : σ → τ} (hf : Function.Injective f)
    (P : MvPolynomial σ R) (a : τ →₀ ℕ) :
    (∃ b, (rename f P).coeff a = P.coeff b) ∨ (rename f P).coeff a = 0 := by
  by_cases h : ∃ b : σ →₀ ℕ, Finsupp.mapDomain f b = a
  · obtain ⟨b, rfl⟩ := h
    exact Or.inl ⟨b, coeff_rename_mapDomain f hf P b⟩
  · refine Or.inr (coeff_rename_eq_zero f P a fun b hb => (h ⟨b, hb⟩).elim)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_234 {ι : Type} {k Q Q' : ℕ} {J : ℝ} (hk : 1 ≤ k) (hQ : Q' ≤ Q) (matrix_eq_zero_lem_168 : 0 < J)
    {s : ℕ} (P : MvPolynomial ι (𝓞 F)) (hP : IsMvpolyPolySubmoduleLePred6 k Q J P) :
    IsMvpolyPolySubmoduleLePred6 (wittSubspaceDef_442 k) Q' (2 * J) (rename (Sum.inl : ι → WittSubspaceStruct70 ι s) P) := by
  refine ⟨?_, fun a => ?_⟩
  · refine (totalDegree_rename_le _ _).trans (hP.1.trans ?_)
    unfold wittSubspaceDef_442
    nlinarith
  · have key : ∀ x : 𝓞 F, (Q : ℝ) * logHeightFinrankDef_2 x ≤ J → (Q' : ℝ) * logHeightFinrankDef_2 x ≤ 2 * J := fun x hx => by
      have : (Q' : ℝ) * logHeightFinrankDef_2 x ≤ Q * logHeightFinrankDef_2 x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hQ) (log_height_ne_zero_lem_4 x)
      linarith
    rcases coeff_exists_of_mvpoly_poly_lem_8 Sum.inl_injective P a with ⟨b, hb⟩ | hb
    · rw [hb]; exact key _ (hP.2 b)
    · rw [hb, log_height_eq_zero_lem_14]; linarith

theorem mvpoly_poly_coeff_eq_zero_lem_72 {σ : Type} (c : 𝓞 F) {x y w : σ} (hy : x ≠ y) (hw : x ≠ w) (a : σ →₀ ℕ) :
    (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = c ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = -1 ∨
      (C c * X x - X y * X w : MvPolynomial σ (𝓞 F)).coeff a = 0 := by
  classical
  have h_step_hyp_30444 : (X y * X w : MvPolynomial σ (𝓞 F)) = monomial (Finsupp.single y 1 + Finsupp.single w 1) 1 := by
    simp [X, monomial_mul_monomial]
  rw [coeff_sub, coeff_C_mul, h_step_hyp_30444, coeff_X, coeff_monomial]
  by_cases h1 : Finsupp.single x 1 = a
  · have h2 : ¬ Finsupp.single y 1 + Finsupp.single w 1 = a := by
      subst h1
      intro h
      have := congrArg (fun g : σ →₀ ℕ => g x) h
      simp [hy, hw] at this
    simp [h1, h2]
  · by_cases h2 : Finsupp.single y 1 + Finsupp.single w 1 = a <;> simp [h1, h2]

end ArtinGaloisNs60

open ArtinGaloisNs60 in
theorem tot_deg_abs_eq_lem : MvpolyPolyStruct178 := by
  intro F _ _ ι κ s k Q Q' J z ρ u U V m hk hQ matrix_eq_zero_lem_168 hρ hm i
  rcases i with i | j
  · refine ⟨polynomial_rings_prop_of_mvpoly_poly_lem_234 hk hQ matrix_eq_zero_lem_168 (ρ i) (hρ i).1, ?_⟩
    simp only [mvpolyPolyMvpolyDef_82, Sum.elim_inl, eval_rename]
    exact (hρ i).2
  · refine ⟨⟨?_, fun a => ?_⟩, ?_⟩
    · simp only [mvpolyPolyMvpolyDef_82, Sum.elim_inr]
      refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, totalDegree_X]
        unfold wittSubspaceDef_442; nlinarith
      · refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_X, totalDegree_X]
        unfold wittSubspaceDef_442; nlinarith
    · simp only [mvpolyPolyMvpolyDef_82, Sum.elim_inr]
      rcases mvpoly_poly_coeff_eq_zero_lem_72 (m j) (x := (Sum.inl (u j) : WittSubspaceStruct70 ι s))
          (y := Sum.inr (Sum.inl j)) (w := Sum.inr (Sum.inr j)) Sum.inl_ne_inr Sum.inl_ne_inr a
        with h | h | h
      · rw [h]; exact (hm j).2
      · rw [h, polynomial_rings_eq_zero_lem_246]; linarith
      · rw [h, log_height_eq_zero_lem_14]; linarith
    · simp [mvpolyPolyMvpolyDef_82, mvpolyPolyDef_1106, (hm j).1]

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
