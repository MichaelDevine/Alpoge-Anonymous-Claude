module
public import Proofs.MatrixLinear.MatrixLinearNs1930MvpolyPolyEq
public import Proofs.ArtinGalois.EffectiveFormArtinGaloisNs758

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs1502
open MvPolynomial Arithmetic2.V.EffectiveForm

theorem witt_subspace_mem_of_mvpoly_poly_lem_80 {K : Type} [Field K] [CharZero K] (L : IntermediateField ℚ K) {σ : Type} (w : σ → K)
    (hw : ∀ i, w i ∈ L) (P : MvPolynomial σ ℤ) : aeval w P ∈ L := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using intCast_mem L a
  | add p q hp hq => simpa using add_mem hp hq
  | mul_X p i hp => simpa using mul_mem hp (hw i)

theorem artin_galois_mem_of_card_lem_6 {G : ℕ → ℕ} (hG : PolynomialRingsNs10.CoreArithmeticNs134 G) {K : Type} [Field K] [CharZero K] {τ : Type}
    [Fintype τ] {y : τ → K} (hy : AlgebraicIndependent ℚ y) {g : ℕ} (hτ : Fintype.card τ ≤ g)
    (L : IntermediateField ℚ K) (hyL : ∀ i, y i ∈ L) (D : Derivation ℚ K K)
    (hD : ∀ i, D (y i) ∈ L ∧ AlgOfSize g y (D (y i))) {x : K} (hx : x ∈ L) (hs : AlgOfSize g y x) :
    D x ∈ L ∧ AlgOfSize (G g) y (D x) := by
  let B : ArtinGaloisNs758 := { K := K, τ := τ, y := y, indep := hy }
  refine ⟨?_, (hG.2.2.2.2.2.2.2.1 : PolynomialRingsNs10.IsArtinGaloisEqPred4 G) B g D x ⟨hτ, hτ, fun i => (hD i).2⟩ hs⟩
  obtain ⟨P, -, hP0, hP1⟩ := (hG.2.2.2.2.2.2.1 : PolynomialRingsNs10.ConvexMeasureNs18 G) B g x hs
  have h_finrank_le_hyp_36 : ∀ o : Option τ, o.elim x y ∈ L := by
    rintro (_ | i)
    · exact hx
    · exact hyL i
  have hchain := MatrixLinearNs1930.mvpoly_poly_eq_lem_6 (D.restrictScalars ℤ) (fun o : Option τ => o.elim x y) P
  rw [show aeval (fun o : Option τ => o.elim x y) P = 0 from hP0, map_zero, Fintype.sum_option] at hchain
  simp only [Derivation.coe_restrictScalars, smul_eq_mul, Option.elim_none, Option.elim_some] at hchain
  have coeff_ne_zero_of_val_lem : aeval (fun o : Option τ => o.elim x y) (pderiv none P) ≠ 0 := hP1
  have h_coeff_ne_zero_hyp_14 : D x = -(∑ i, aeval (fun o : Option τ => o.elim x y) (pderiv (some i) P) * D (y i)) /
      aeval (fun o : Option τ => o.elim x y) (pderiv none P) := by
    rw [eq_div_iff coeff_ne_zero_of_val_lem]
    linear_combination -hchain
  rw [h_coeff_ne_zero_hyp_14]
  exact div_mem (neg_mem (sum_mem fun i _ => mul_mem (witt_subspace_mem_of_mvpoly_poly_lem_80 L _ h_finrank_le_hyp_36 _) (hD i).1))
    (witt_subspace_mem_of_mvpoly_poly_lem_80 L _ h_finrank_le_hyp_36 _)

end Corollaries.LogCotangent.ArtinGaloisNs1502
