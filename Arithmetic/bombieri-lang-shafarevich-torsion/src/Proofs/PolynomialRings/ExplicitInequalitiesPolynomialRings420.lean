module
public import Proofs.LinearRecurrence.ExplicitInequalitiesLinearRecurrenceIff
public import Proofs.WittSubspace.AbelianHeightsWittSubspaceNs132
public import Proofs.LinearRecurrence.AbelianHeightsMvpolyPolyStruct42
public import Proofs.WittSubspace.ExplicitInequalitiesWittSubspaceEq
public import Proofs.CoreArithmetic.MatrixLinearNs24CoreArithmeticEqPart5
public import Proofs.MatrixLinear.MatrixLinearNs24MatrixLinearNe
public import Proofs.WittSubspace.ExplicitInequalitiesReductionMvpolyPolyWeighted
public import Proofs.PolynomialRings.ExplicitInequalitiesSuppIff8
public import Proofs.PolynomialRings.ExplicitInequalitiesPolyEq84
public import Proofs.PolynomialRings.ExplicitInequalitiesPolynomialRingsExists
public import Proofs.PolynomialRings.ExplicitInequalitiesCoeffEqZero
public import Proofs.WittSubspace.ExplicitInequalitiesMvpolyPoly320
public import Proofs.WittSubspace.ExplicitInequalitiesWittWittEqMvpoly

@[expose] public section

namespace Arithmetic2.AbelianHeights.ExplicitInequalities

open MvPolynomial MatrixLinearNs24

def polynomialRingsDef_420 (s p₁ b : ℕ) : ℕ → ℕ := fun _ => wittSubspaceDef_972 p₁ b s

theorem polynomial_rings_eq_lem_1968 :
    Primrec fun x : ℕ × ℕ × ℕ × ℕ => polynomialRingsDef_420 x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  linear_recurrence_eq_lem_180.comp ((Primrec.fst.comp Primrec.snd).pair
    ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair Primrec.fst))

theorem polynomial_rings_eq_of_computable_lem_24 :
    Computable fun x : ℕ × ℕ × ℕ × ℕ => polynomialRingsDef_420 x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  polynomial_rings_eq_lem_1968.to_comp

theorem polynomial_rings_prop_of_mvpoly_poly_lem_288 {𝒞 : Cone} {s : ℕ} (hη : Fintype.card 𝒞.η ≤ s)
    (hq : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ q.natDegree ≤ s ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I) : 𝒞.IsMvpolyPolyNatDegExistsPred12 (s * s) := by
  choose q hq using hq
  refine ⟨q, fun y _ => ⟨(hq y).1, (hq y).2.2⟩, ?_⟩
  refine (Finset.sum_le_card_nsmul _ _ s fun y _ => (hq y).2.1).trans ?_
  exact Nat.mul_le_mul_right s ((Finset.card_le_univ _).trans hη)

theorem polynomial_rings_eq_lem_4372 : IsPrimeTotDegExistsPred :=
  polynomial_rings_lt_lem_148 supp_mem_lem_4 polynomial_rings_eq_lem_3258

theorem polynomial_rings_eq_lem_4776 : IsWeightedHomogPrimeCoeffExistsPred := coeff_eq_zero_lem_188 mvpoly_poly_eq_lem_762

theorem polynomial_rings_eq_lem_6620 : IsPrimeCoeffExistsPred := witt_subspace_eq_lem_1504 matrix_linear_ne_lem_92

theorem polynomial_rings_eq_lem_1934 : IsWittSubspaceLePred108 wittSubspaceDef_546 :=
  linear_recurrence_prop_lem_160 core_arithmetic_eq_lem_3462 witt_subspace_ne_zero_lem_200 polynomial_rings_eq_lem_4372 polynomial_rings_eq_lem_4776
    polynomial_rings_eq_lem_6620

theorem polynomial_rings_eq_lem_2152 : IsWittSubspaceLePred22 wittSubspaceDef_972 :=
  linear_recurrence_prop_lem_146 polynomial_rings_eq_lem_1934

theorem mvpoly_poly_card_exists_lem_14 : IsWittSubspaceLePred196 wittSubspaceDef_546 :=
  linear_recurrence_prop_lem_80 polynomial_rings_eq_lem_4372 polynomial_rings_eq_lem_4776 polynomial_rings_eq_lem_6620

theorem polynomial_rings_prop_of_mvpoly_poly_lem_254 (𝒞 : Cone) (g e b p₁ s : ℕ) (hg : 0 < g)
    (hη : Fintype.card 𝒞.η ≤ s)
    (hq : ∀ y, ∃ q : Polynomial (MvPolynomial 𝒞.θ ℤ), q.Monic ∧ q.natDegree ≤ s ∧
      q.eval₂ (rename Sum.inl).toRingHom (X (.inr y)) ∈ 𝒞.I)
    (hA : 𝒞.IsMvpolyPolyWeightedHomogExistsPred44 g e b p₁) : 𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g e b (polynomialRingsDef_420 s p₁ b) :=
  polynomial_rings_eq_lem_1934 𝒞 g e b b p₁ (s * s) hg hA
    (polynomial_rings_prop_of_mvpoly_poly_lem_288 hη hq) le_rfl (.inl rfl)

theorem polynomial_rings_eq_lem_7162 {𝒞 : Cone} {g b b' p₁ c : ℕ} (hg : 0 < g)
    (hA : 𝒞.IsMvpolyPolyWeightedHomogExistsPred44 g (g * abelianHeightsDef_282 g - 2) b p₁) (hc : 𝒞.IsMvpolyPolyNatDegExistsPred12 c)
    (hb : b ≤ b') : 𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g (g * abelianHeightsDef_282 g - 2) b' fun _ => wittSubspaceDef_546 p₁ b' c :=
  polynomial_rings_eq_lem_1934 𝒞 g _ b b' p₁ c hg hA hc hb
    (.inr (.inr (linear_recurrence_le_lem_106 hg)))

theorem polynomial_rings_eq_of_mvpoly_poly_lem_742 {𝒞 : Cone} (E : 𝒞.WittSubspaceNs132)
    {g b b' p₁ s N : ℕ} (hg : 0 < g) (hN : 0 < N)
    (h_exists_hyp_278 : ∀ G ∈ E.I, ∃ n : ℕ, (N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) ^ n * G ∈ 𝒞.I)
    (hΔ : ∀ α, ∃ n : ℕ, E.Δ α ∣ ((N : MvPolynomial (𝒞.θ ⊕ 𝒞.η) ℤ) * 𝒞.Δ α) ^ n)
    (hA : E.cone_2.IsMvpolyPolyWeightedHomogExistsPred44 g (g * abelianHeightsDef_282 g - 2) b p₁) (hs : 𝒞.AbelianHeightsNs38 s)
    (hb : b ≤ b') :
    𝒞.IsWeightedHomogPrimeTotDegExistsPred2 g (g * abelianHeightsDef_282 g - 2) b' fun _ => wittSubspaceDef_972 (max p₁ N) b' s := by
  refine linear_recurrence_prop_lem_182 (fun _ => ?_) (witt_subspace_eq_of_mvpoly_poly_lem_440 E hN h_exists_hyp_278 hΔ
    (polynomial_rings_eq_lem_7162 hg hA
      (witt_subspace_prop_lem_472 E (linear_recurrence_prop_lem_52 hs)) hb))
  unfold wittSubspaceDef_972 wittSubspaceDef_546
  omega

end Arithmetic2.AbelianHeights.ExplicitInequalities
