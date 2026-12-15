import Proofs.PolynomialRings.FixedDegreePolynomialRingsPred28

noncomputable section
namespace Arithmetic2.FixedDegree
open MvPolynomial Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.V.EffectiveForm PolynomialRingsValuesNs4

private lemma mvpoly_poly_supp_eq_lem_18 {σ : Type} {n : ℕ} (hn : 1 ≤ n) (v : σ) :
    Bounded2 n (X v : MvPolynomial σ ℤ) := by
  refine ⟨by rw [totalDegree_X]; exact hn, ?_⟩
  rw [support_X]
  simpa using Nat.one_le_two_pow

private lemma mvpoly_poly_supp_le_lem_146 {σ : Type} (n : ℕ) : Bounded2 n (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [support_one]
  simpa using Nat.one_le_two_pow

private lemma polynomial_rings_prop_lem_1642 {γ : Type} {s r : ℕ} {φ : Type} {n : ℕ} (hn : 1 ≤ n) (a : Bool) :
    Bounded2 n (size (γ := γ) (s := s) (r := r) (φ := φ) a) := by
  cases a
  · exact mvpoly_poly_supp_le_lem_146 n
  · exact mvpoly_poly_supp_eq_lem_18 hn _

private lemma polynomial_rings_eq_lem_2654 (hF : ProdStruct16) {s r : ℕ} {φ : Type} [Fintype φ]
    (P : WittSubspaceNs422 s r φ) (𝓛 : PolynomialRingsNs116 (Fin s) r) (g : ℕ) {R : Type} [CommRing R] (c : 𝓛.γ → R)
    (x : WittSubspaceNs120 s r φ → R) (E : R) (hE : abelianHeightsDef_36 c x (mvpolyPolyDerivDef_4 P 𝓛 g) * E = 1)
    (a : Poly 𝓛.γ s r φ) : abelianHeightsDef_36 c x a = E * abelianHeightsDef_36 c x (polynomialRingsDef P 𝓛 g 0 a) := by
  have h_exp_le_hyp_114 : E * ∏ i, abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i) ^ combinatoricsGraphDef_18 g = 1 := by
    rw [mul_comm]
    simpa [mvpolyPolyDerivDef_4, map_prod, map_pow] using hE
  have h := hF R (PolynomialRingsStruct460 s r φ) (fun i => abelianHeightsDef_36 c x (IsAbsLtPred12 P 𝓛 i)) (combinatoricsGraphDef_18 g) 0 E
    (abelianHeightsDef_36 c x a) (fun _ => Nat.zero_le _) h_exp_le_hyp_114
  simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, Nat.sub_zero] at h
  simp only [polynomialRingsDef, map_mul, map_prod, map_pow, Pi.zero_apply, Nat.sub_zero]
  exact h.symm

theorem polynomial_rings_le_lem_528 : IsPolynomialRingsEqPred1056 := by
  intro hF s r D W T θ e t g φ _ _ P 𝓛 _ hfr h_step_hyp_1538 R _ c x E hE q
  have hpos : 1 ≤ (g + 2) ^ 4 := Nat.one_le_pow _ _ (by omega)
  have free : ∀ a, Bounded2 ((g + 2) ^ 4) a → q (abelianHeightsDef_36 c x a) := fun a ha =>
    ⟨_, (hfr 0 a ha).1, polynomial_rings_eq_lem_2654 hF P 𝓛 g c x E hE a⟩
  have artinGaloisDef_934 : ∀ j f i, q (E * abelianHeightsDef_36 c x (polynomialRingsDef_1046 P 𝓛 g j f i)) := fun j f i =>
    ⟨_, (h_step_hyp_1538 j f i).1, rfl⟩
  have mvpoly_poly_exists_lem_126 : ∀ j f i a, polynomialRingsDef_1046 P 𝓛 g j f i = polynomialRingsDef P 𝓛 g 0 a → q (abelianHeightsDef_36 c x a) :=
    fun j f i a h => ⟨_, (h_step_hyp_1538 j f i).1, by rw [h]; exact polynomial_rings_eq_lem_2654 hF P 𝓛 g c x E hE a⟩
  refine ⟨fun l => ⟨free _ (mvpoly_poly_supp_eq_lem_18 hpos _), fun k => free _ (mvpoly_poly_supp_eq_lem_18 hpos _)⟩,
    fun a => ⟨free _ (mvpoly_poly_supp_eq_lem_18 hpos _), free _ (polynomial_rings_prop_lem_1642 hpos a)⟩, fun j f i => ?_⟩
  rcases i with (((_ | l) | l) | q') | (_ | q')
  · exact mvpoly_poly_exists_lem_126 0 f (.inl (.inl (.inl none))) _ rfl
  · exact artinGaloisDef_934 0 f _
  · exact artinGaloisDef_934 0 f _
  · exact artinGaloisDef_934 _ f _
  · exact mvpoly_poly_exists_lem_126 0 f (.inr none) _ rfl
  · exact mvpoly_poly_exists_lem_126 (j.getD 0) f (.inr (some q')) _ rfl

end Arithmetic2.FixedDegree
