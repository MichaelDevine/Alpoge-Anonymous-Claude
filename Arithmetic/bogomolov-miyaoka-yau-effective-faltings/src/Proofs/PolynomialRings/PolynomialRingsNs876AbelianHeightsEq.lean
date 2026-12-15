module
public import Proofs.PolynomialRings.LogCotangentMvpolyPolyTot
public import Proofs.ArtinGalois.LogCotangentArtinGaloisEqPart8

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.PolynomialRingsNs876
open Arithmetic2.V.EffectiveForm MvPolynomial PolynomialRingsNs1216

theorem abelian_heights_eq_lem_310 {E n : Type} [CommRing E] (τ : E →+* E) {V : Finset E} (hτ : ∀ t ∈ V, τ t = t)
    {q : MvPolynomial n E} (hq : ∀ α, q.coeff α ∈ V) : map τ q = q := by
  ext α
  rw [coeff_map, hτ _ (hq α)]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_204 {E L n : Type} [Field E] [Field L] [Algebra E L] {s : Finset (MvPolynomial n E)}
    {V : Finset E} (hV : ∀ q ∈ s, ∀ α, q.coeff α ∈ V) {b : n → L}
    (hs : ∀ (L' : Type) [Field L'] [Algebra E L'] (x : n → L'), (∀ q ∈ s, aeval x q = 0) ↔ PolynomialRingsNs808 E b x)
    (τ : E →+* E) (hτ : ∀ t ∈ V, τ t = t) (q : MvPolynomial n E) (hq : aeval b q = 0) :
    aeval b (map τ q) = 0 := by
  have e : ∀ p : MvPolynomial n E,
      @aeval E L n _ _ ((algebraMap E L).comp τ).toAlgebra b p = aeval b (map τ p) := fun p => by
    show eval₂ ((algebraMap E L).comp τ) b p = _
    rw [aeval_def, eval₂_map]
  have hb : ∀ p ∈ s, aeval b p = 0 := (hs L b).2 fun p hp => hp
  have h := (@hs L _ ((algebraMap E L).comp τ).toAlgebra b).1 fun p hp => by
    rw [e, abelian_heights_eq_lem_310 τ hτ (hV p hp)]
    exact hb p hp
  rw [← e]
  exact h q hq

theorem tensor_liouville_iff_of_mvpoly_poly_lem_6 {S : MatrixLinearNs708} {L : Type} [Field L] [Algebra S.k L] [Algebra S.E L]
    {P : S.G.CoreArithmeticNs62 L} {x : Fin (S.r + 1) → L} (h : P.ConvexMeasureNs74 x) {q : MvPolynomial (Fin (S.r + 1)) S.E} {e : ℕ}
    (hq : q.IsHomogeneous e) : aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  have := CoreArithmeticNs62.ConvexMeasureNs74.ideal_iff_lem_104 (σ := fun _ : Unit => q) (fun _ => ⟨e, hq⟩) h
  exact ⟨fun h0 => this.1 (fun _ => h0) (), fun h0 => this.2 (fun _ => h0) ()⟩

theorem polynomial_rings_iff_lem_414 {G : ℕ → ℕ} (val_fld_5022 : IsMvpolyPolyCardExistsPred28 G) {S : MatrixLinearNs708} {m : ℕ} {L : Type} [Field L] [Algebra S.k L]
    [Algebra S.E L] [IsScalarTower S.k S.E L] {δ : S.G.CoreArithmeticNs62 L} {o : Fin (S.r + 1)} {b : Fin (S.r + 1) → L}
    {T : Finset (Fin (S.r + 1))} (hδ : S.PolynomialRingsNs1212 m δ o b T) (hm : 2 * (S.r + 1) ≤ m) :
    ∃ V : Finset S.E, PolynomialRingsNs2214 (G m) V ∧ ∀ τ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, τ t = t) →
      ∀ x, x ∈ S.abelianHeightsDef_224 δ ↔ S.arithmeticAction τ x ∈ S.abelianHeightsDef_224 δ := by
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  have : Algebra.IsAlgebraic ℚ S.E := Algebra.IsAlgebraic.trans ℚ S.k S.E
  obtain ⟨-, hb, hind, hsize⟩ := hδ
  have hcard : Fintype.card (Fin (S.r + 1)) + Fintype.card T ≤ m := by
    have hT := T.card_le_univ
    simp only [Fintype.card_fin, Fintype.card_coe] at hT ⊢
    omega
  obtain ⟨V, s, hV, -, hs, h_eq_hyp_4572⟩ := val_fld_5022 m (Fin (S.r + 1)) T S.E L (fun t : T => b t) b hcard hind hsize
  have hK : ∀ σ : S.E ≃ₐ[S.k] S.E, (∀ t ∈ V, σ t = t) → ∀ q, aeval b q = 0 →
      aeval b (map (σ : S.E →+* S.E) q) = 0 := fun σ hσ q hq =>
    polynomial_rings_eq_zero_of_mvpoly_poly_lem_204 (fun q hq => (hs q hq).2) h_eq_hyp_4572 (σ : S.E →+* S.E) (fun t ht => hσ t ht) q hq
  refine ⟨V, hV, fun τ hτ x => ?_⟩
  have hτ' : ∀ t ∈ V, τ.symm t = t := fun t ht => by
    rw [AlgEquiv.symm_apply_eq, hτ t ht]
  have hx := ArtinGaloisNs1248.artin_galois_eq_lem_6828 S τ x
  constructor
  · intro hl q e hq h0
    have h1 := hK τ.symm hτ' q ((tensor_liouville_iff_of_mvpoly_poly_lem_6 hb hq).1 h0)
    have h2 := hl _ e (hq.map _) ((tensor_liouville_iff_of_mvpoly_poly_lem_6 hb (hq.map _)).2 h1)
    refine (tensor_liouville_iff_of_mvpoly_poly_lem_6 hx hq).2 ?_
    rw [← ArtinGaloisNs1248.matrix_linear_eq_of_mvpoly_poly_lem_572 S τ q, ArtinGaloisNs1248.artin_galois_eq_of_mvpoly_poly_lem_364, h2, map_zero]
  · intro hl q e hq h0
    have h1 := hK τ hτ q ((tensor_liouville_iff_of_mvpoly_poly_lem_6 hb hq).1 h0)
    have h2 := hl _ e (hq.map _) ((tensor_liouville_iff_of_mvpoly_poly_lem_6 hb (hq.map _)).2 h1)
    rw [tensor_liouville_iff_of_mvpoly_poly_lem_6 hx (hq.map _), ArtinGaloisNs1248.artin_galois_eq_of_mvpoly_poly_lem_364] at h2
    simpa using h2

end Corollaries.LogCotangent.PolynomialRingsNs876
