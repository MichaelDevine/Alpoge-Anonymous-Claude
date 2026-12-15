module
public import Proofs.PolynomialRings.PolynomialRingsNs52PolynomialRingsNs906

@[expose] public section

noncomputable section
namespace Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
open MvPolynomial Arithmetic2.V.EffectiveForm Matrix
open Fintype (card)

namespace MatrixLinearNs724

variable {ι τ K : Type} [Fintype ι] [DecidableEq ι] [Field K]

theorem matrix_det_eq_of_mvpoly_poly_lem_32 (w : τ → K) (M : Matrix ι ι (MvPolynomial τ ℤ)) :
    aeval w M.det = (M.map (aeval w)).det := by
  rw [AlgHom.map_det]
  rfl

omit [Fintype ι] in
theorem polynomial_rings_prop_of_mvpoly_poly_lem_512 {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ)) (b : ι → MvPolynomial τ ℤ) (j : ι)
    (hM : ∀ i k, Bounded2 g (M i k)) (hb : ∀ i, Bounded2 g (b i)) (i k : ι) :
    Bounded2 g (M.updateCol j b i k) := by
  rw [updateCol_apply]
  split_ifs
  · exact hb i
  · exact hM i k

theorem det_card_prop_of_mvpoly_poly_lem_8 (hL : CombinatoricsGraphNs518) {g : ℕ} (M : Matrix ι ι (MvPolynomial τ ℤ)) (hM : ∀ i k, Bounded2 g (M i k)) :
    Bounded2 ((card ι + 1) * (g + card ι + 1)) M.det := by
  have h := (hL τ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M hM
  refine (hL τ ι _ _ M.det 0).1 ?_ h
  nlinarith

theorem det_ne_zero_of_fin_place_matrix_lem (A : Matrix ι ι K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) : A.det ≠ 0 := by
  intro h
  obtain ⟨v, core_arithmetic_eq_lem_15176, hAv⟩ := exists_mulVec_eq_zero_iff.2 h
  exact core_arithmetic_eq_lem_15176 (hA v hAv)

theorem det_eq_of_matrix_lem_254 (A : Matrix ι ι K) (c y : ι → K) (hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0) (hy : A *ᵥ y = c)
    (j : ι) : A.det * y j = (A.updateCol j c).det := by
  have h : A.det • y = A.cramer c := by
    have := hA (A.det • y - A.cramer c)
    rw [mulVec_sub, mulVec_smul, mulVec_cramer, hy, sub_self] at this
    exact sub_eq_zero.1 (this rfl)
  rw [← cramer_apply, ← h]
  rfl

end MatrixLinearNs724

open MatrixLinearNs724 in
theorem MatrixLinearNs66 : MatrixLinearNs724 := by
  intro hL g ι τ K _ _ _ w M b y hM hb hinj hy j
  set A := M.map (aeval w)
  have hmul : ∀ u : ι → K, A *ᵥ u = fun i => ∑ k, aeval w (M i k) * u k := fun u => by
    ext i
    simp [A, mulVec, dotProduct]
  have hA : ∀ u : ι → K, A *ᵥ u = 0 → u = 0 := fun u hu =>
    hinj u fun i => by rw [← congrFun (hmul u) i, hu]; rfl
  refine ⟨(M.updateCol j b).det, M.det, det_card_prop_of_mvpoly_poly_lem_8 hL _ (polynomial_rings_prop_of_mvpoly_poly_lem_512 M b j hM hb), det_card_prop_of_mvpoly_poly_lem_8 hL M hM, ?_, ?_⟩
  · rw [matrix_det_eq_of_mvpoly_poly_lem_32]
    exact det_ne_zero_of_fin_place_matrix_lem A hA
  · rw [matrix_det_eq_of_mvpoly_poly_lem_32, matrix_det_eq_of_mvpoly_poly_lem_32, Matrix.map_updateCol]
    exact det_eq_of_matrix_lem_254 A _ y hA (by rw [hmul]; ext i; exact hy i) j

end Arithmetic2.Variants.PolynomialRingsNs2322.PolynomialRingsNs52
