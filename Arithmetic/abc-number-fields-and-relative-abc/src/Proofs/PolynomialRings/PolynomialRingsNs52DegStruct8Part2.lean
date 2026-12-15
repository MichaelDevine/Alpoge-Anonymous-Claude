import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLePart2
import Proofs.AbelianHeights.PolynomialRingsSubstitutSubstitutionPolynomialRingsE
import Proofs.PolynomialRings.PolynomialRingsNs10PolynomialRingsMvpoly
import Proofs.PolynomialRings.CoreArithmeticNs3310MvpolyPolySupp

section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
open MvPolynomial Arithmetic2.V.WittSubspaceNs60 Arithmetic2.V.WittSubspaceNs60.PolynomialRingsSubstitutionNs
open PolynomialRingsNs10.LinearRecurrenceNs88 (polynomial_rings_prop_of_mvpoly_poly_lem_1126 polynomial_rings_prop_of_mvpoly_poly_lem_300 witt_subspace_prop_of_mvpoly_poly_lem_190)
open CoreArithmeticNs3310.WittSubspaceNs218 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 mvpoly_poly_tot_deg_eq_lem_20)

namespace PolynomialRingsNs1166

abbrev DegStruct8 (σ : Type) (κ : ℕ) : Type := {b : σ →₀ ℕ // b.degree = κ}

instance {σ : Type} [Finite σ] (κ : ℕ) : Finite (DegStruct8 σ κ) :=
    (Finsupp.finite_of_degree_eq κ).to_subtype

noncomputable instance {σ : Type} [Finite σ] (κ : ℕ) : Fintype (DegStruct8 σ κ) :=
    Fintype.ofFinite _

theorem card_le_lem_500 (σ : Type) [Fintype σ] (κ : ℕ) :
    Fintype.card (DegStruct8 σ κ) ≤ (κ + 1) ^ Fintype.card σ := by
  classical
  have h := Fintype.card_le_of_injective
    (fun b : DegStruct8 σ κ => fun s : σ =>
      (⟨b.1 s, Nat.lt_succ_of_le ((Finsupp.le_degree s b.1).trans_eq b.2)⟩ : Fin (κ + 1)))
    (fun b b' h => Subtype.ext (Finsupp.ext fun s => congrArg Fin.val (congrFun h s)))
  simpa [Fintype.card_fun, Fintype.card_fin] using h

theorem polynomial_rings_prop_lem_1102 {τ : Type} (s : τ →₀ ℕ) : Bounded2 s.degree (monomial s (1 : ℤ)) := by
  classical
  refine ⟨(totalDegree_monomial s one_ne_zero).trans_le (le_of_eq rfl), ?_⟩
  simpa [support_monomial] using Nat.one_le_two_pow

theorem mvpoly_poly_inj_le_lem_8 {τ : Type} (i : τ) : Bounded2 1 (X i : MvPolynomial τ ℤ) := by
  have h := polynomial_rings_prop_lem_1102 (Finsupp.single i 1)
  rw [Finsupp.degree_single] at h
  exact h

theorem polynomial_rings_prop_of_mvpoly_poly_lem_916 {τ : Type} {g : ℕ} {P Q : MvPolynomial τ ℤ} (hP : Bounded2 g P)
    (hQ : Bounded2 g Q) :
    Bounded2 (g + 1) (P - Q) := by
  rw [sub_eq_add_neg]
  exact polynomial_rings_prop_of_mvpoly_poly_lem_1126 hP (mvpoly_poly_tot_deg_eq_lem_20 hQ)

theorem polynomial_rings_prop_of_mvpoly_poly_lem_688 {γ α β σ μ : Type} (den : MvPolynomial (γ ⊕ α) ℤ)
    (num : β → MvPolynomial (γ ⊕ α) ℤ)
    (e : σ → α) (u : α) (a E g : ℕ) (mon : μ → σ →₀ ℕ) (hg : 1 ≤ g) (hden : Bounded2 g den)
    (hnum : ∀ l, Bounded2 g (num l)) (ha : a ≤ g) (hE : E ≤ g) (h_step_hyp_18768 : ∀ i, (mon i).degree ≤ g)
    (q : β ⊕ Bool ⊕ μ × μ) : Bounded2 (2 * g + 4) (mvpolyPolyAbsDef_70 den num e u a E mon q) := by
  rcases q with l | b | ⟨b, i⟩
  · simp only [mvpolyPolyAbsDef_70]
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ hden) (mvpoly_poly_inj_le_lem_8 _))
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ (hnum l))))
  · cases b
    · simp only [mvpolyPolyAbsDef_70]
      exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 ≤ 1 + g) (mvpoly_poly_inj_le_lem_8 _))
        (polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 _) (polynomial_rings_prop_of_mvpoly_poly_lem_1020 _ hden)))
    · simp only [mvpolyPolyAbsDef_70]
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]
      have hm := polynomial_rings_prop_lem_1102 ((Finsupp.single
          (Sum.inr (Sum.inl (Sum.inl u)) : γ ⊕ MvpolyPolyAbsStruct α β μ) a) +
        Finsupp.single (Sum.inr (Sum.inr (Sum.inl 1))) E)
      rw [map_add, Finsupp.degree_single, Finsupp.degree_single] at hm
      exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916
          (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 ≤ 2 * g + 3) (mvpoly_poly_inj_le_lem_8 _))
        (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : a + E ≤ 2 * g + 3) hm))
  · simp only [mvpolyPolyAbsDef_70]
    have h1 := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr (Sum.inr (Sum.inl b))) :
        γ ⊕ MvpolyPolyAbsStruct α β μ))
      (polynomial_rings_prop_of_mvpoly_poly_lem_1020 (Sum.inr ∘ Sum.inl ∘ Sum.inl ∘ e) (polynomial_rings_prop_lem_1102 (mon i)))
    have h2 := polynomial_rings_prop_of_mvpoly_poly_lem_300 (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr (Sum.inl 3)) : γ ⊕ MvpolyPolyAbsStruct α β μ))
      (mvpoly_poly_inj_le_lem_8 (Sum.inr (Sum.inr (Sum.inr (Sum.inr (b, i, false)))) : γ ⊕ MvpolyPolyAbsStruct α β μ))
    have h3 := polynomial_rings_prop_of_mvpoly_poly_lem_1126 (witt_subspace_prop_of_mvpoly_poly_lem_190 (by have := h_step_hyp_18768 i; omega : 1 + (mon i).degree ≤ g + 1) h1)
      (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 + 1 ≤ g + 1) h2)
    exact witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_916
        (witt_subspace_prop_of_mvpoly_poly_lem_190 (by omega : 1 ≤ g + 1 + 1) (mvpoly_poly_inj_le_lem_8 _)) h3)

section WittSubspaceNs138
variable {G : ℕ → ℕ} {b i j x y : ℕ}

end WittSubspaceNs138

end PolynomialRingsNs1166

end Arithmetic2.V.EffectiveForm.PolynomialRingsNs52
