module
public import Proofs.ArtinGalois.ArtinGaloisNs1502WittSubspaceMem
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.ArtinGaloisNs1502
open MvPolynomial Arithmetic2.V.EffectiveForm

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_1264 (S : MatrixLinearNs708) {K : Type} [Field K] [Algebra S.k K] (θ : S.k)
    (ξ : Fin (S.r + 1) → K) (q : MvPolynomial (Option (Fin (S.r + 1))) ℤ) :
    aeval ξ (GeneratedCotangent.specialise θ q) =
      aeval (fun j : Option (Fin (S.r + 1)) => j.elim (algebraMap S.k K θ) ξ) q := by
  induction q using MvPolynomial.induction_on with
  | C a => simp [GeneratedCotangent.specialise]
  | add p q hp hq => simp only [GeneratedCotangent.specialise, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p i hp =>
    simp only [GeneratedCotangent.specialise, map_mul] at hp ⊢
    rw [hp]
    cases i <;> simp

theorem artin_galois_prop_lem_1474 {G : ℕ → ℕ} (hG : PolynomialRingsNs10.CoreArithmeticNs134 G) (h_le_hyp_724 : CoreArithmeticNs3170 G) (S : MatrixLinearNs708) {g : ℕ} {θ : S.k}
    (hS : S.PolynomialRingsNs1340 g θ) {K : Type} [Field K] [CharZero K] [Algebra S.k K] {τ : Type} [Fintype τ] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {m : ℕ} (hgm : g ≤ m) (L : IntermediateField ℚ K)
    (hθ : algebraMap S.k K θ ∈ L) (o : Fin (S.r + 1)) (ξ : Fin (S.r + 1) → K)
    (hξ : ∀ l, ξ l ∈ L ∧ AlgOfSize m y (ξ l)) (D : K → K) (hD : ∀ l, D (ξ l) ∈ L ∧ AlgOfSize m y (D (ξ l)))
    (a : Fin S.ω.g) : S.ω.value_2 a o ξ D ∈ L ∧ AlgOfSize (G^[2] m) y (S.ω.value_2 a o ξ D) := by
  obtain ⟨_, h_step_hyp_12456, -⟩ := id hS
  choose q hq h_step_hyp_14030 using fun l => h_step_hyp_12456.2.2.2.2.2.2.2 a o l
  let w : Option (Fin (S.r + 1)) ⊕ Fin (S.r + 1) → K :=
    Sum.elim (fun j => j.elim (algebraMap S.k K θ) ξ) fun l => D (ξ l)
  let Q : MvPolynomial (Option (Fin (S.r + 1)) ⊕ Fin (S.r + 1)) ℤ :=
    ∑ l, rename Sum.inl (q l) * X (Sum.inr l)
  have hQ : aeval w Q = S.ω.value_2 a o ξ D := by
    simp only [Q, map_sum, map_mul, aeval_rename, aeval_X, PolynomialRingsNs1216.value_2]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← h_step_hyp_14030 l, polynomial_rings_eq_of_mvpoly_poly_lem_1264]
    rfl
  have h_finrank_le_hyp_36 : ∀ j, w j ∈ L := by
    rintro ((_ | l) | l)
    · exact hθ
    · exact (hξ l).1
    · exact (hD l).1
  have hr : S.r + 1 ≤ g := h_step_hyp_12456.2.2.2.1
  have h2 : (m + 2) ^ 2 ≤ G m := (Nat.pow_le_pow_right (by omega) (by omega)).trans (h_le_hyp_724.2 m)
  have hQb : Bounded2 (G m) Q := by
    have h := Bounded2.core_arithmetic_prop_lem_8 Finset.univ (fun l => rename Sum.inl (q l) * X (Sum.inr l)) (g := g + 1)
      (fun l _ => ((hq l).rename _).mul (mvpoly_poly_inj_le_lem_8 _))
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.mono (by nlinarith)
  have hm : m ≤ G m := (h_le_hyp_724.core_arithmetic_le_lem_36 m).le
  refine ⟨hQ ▸ witt_subspace_mem_of_mvpoly_poly_lem_80 L w h_finrank_le_hyp_36 Q, ?_⟩
  refine ((hG.2.1 : PolynomialRingsNs10.WittSubspaceNs60 G) { K := K, τ := τ, y := y, indep := hy } (G m) _).1 w _ (fun j => ?_)
    ⟨Q, 1, hQb, mvpoly_poly_eq_lem_34 _, by simp, by rw [map_one, one_mul, hQ]⟩
  rcases j with (_ | l) | l
  · exact (MatrixLinearNs708.polynomial_rings_prop_lem_1626 S hS y).mono (hgm.trans hm)
  · exact (hξ l).2.mono hm
  · exact (hD l).2.mono hm

end Corollaries.LogCotangent.ArtinGaloisNs1502
