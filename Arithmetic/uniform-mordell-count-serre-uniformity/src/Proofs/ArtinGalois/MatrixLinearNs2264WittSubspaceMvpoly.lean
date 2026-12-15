module
public import Proofs.MatrixLinear.MatrixLinearNs2264SubmoduleExistsPred32
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.V.EffectiveForm.Field Arithmetic2.V.MatrixLinearNs768
open Arithmetic2.V.MatrixLinearNs1664.MatrixLinearNs2264 (abs_sum_exists_of_deg_lem)
open Fintype (card)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g h : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P)
    (hgh : g ≤ h) : Bounded2 h P :=
  ⟨hP.1.trans hgh, hP.2.trans (Nat.pow_le_pow_right (by norm_num) hgh)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g h : ℕ}
    (hx : AlgOfSize g y x) (hgh : g ≤ h) : AlgOfSize h y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hgh, he⟩

private theorem matrix_linear_le_lem_1434 {τ K : Type} [CommRing K] (y : τ → K) {h : ℕ} (hh : 1 ≤ h) :
    AlgOfSize h y 0 := by
  refine ⟨X none, X_ne_zero _, witt_subspace_prop_of_mvpoly_poly_lem_190 ⟨?_, ?_⟩ hh, by simp⟩
  · simp [totalDegree_X]
  · rw [support_X]
    simp

private abbrev artinGaloisDef_576 (X : ComplexAnalyticNs64) (hX : AlgebraicIndependent ℚ X.y) : ArtinGaloisNs758 where
  K := X.K
  τ := Fin X.m ⊕ Fin X.s
  y := X.y
  indep := hX

private theorem artin_galois_prop_lem_292 {G : ℕ → ℕ} (hD : PolynomialRingsNs10.IsArtinGaloisEqPred4 G) (X : ComplexAnalyticNs64) {g h : ℕ}
    (hX : X.PolynomialRingsNs10 g) (hgh : g ≤ h) (D : Derivation ℚ X.K X.K) (hκ : ∀ y ∈ X.κ, D y = 0)
    (hT : ∀ i, AlgOfSize g X.y (D (X.T i))) {x : X.K} (hx : AlgOfSize h X.y x) :
    AlgOfSize (G h) X.y (D x) := by
  have hS : Sized2 g X.toPolynomialRingsNs44 X.y X.c X.w := hX
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g := by
    have := hS.card_le
    omega
  refine hD (artinGaloisDef_576 X hS.indep) h D x ⟨hcard.trans hgh, hcard.trans hgh, fun i => ?_⟩ hx
  cases i with
  | inl k =>
    have hmem : X.c (X.j k) ∈ X.κ := by
      rw [hS.base]
      exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
    have hpos : 1 ≤ card (Fin X.m ⊕ Fin X.s) := Fintype.card_pos_iff.2 ⟨.inl k⟩
    show AlgOfSize h X.y (D (X.y (.inl k)))
    simp only [ComplexAnalyticNs64.y, Sum.elim_inl, Function.comp_apply, hκ _ hmem]
    exact matrix_linear_le_lem_1434 _ (hpos.trans (hcard.trans hgh))
  | inr i => exact artin_galois_prop_lem_3028 (hT i) hgh

private theorem artin_galois_eq_lem_10496 {K : Type} [Field K] [CharZero K] {m : ℕ}
    (u : Fin (m + 1) → Derivation ℚ K K) (x : K) :
    abs_sum_exists_of_deg_lem u x = u 0 (abs_sum_exists_of_deg_lem (fun j => u j.succ) x) := by
  simp only [abs_sum_exists_of_deg_lem, List.ofFn_succ, List.prod_cons]
  rfl

private theorem artin_galois_eq_lem_10386 {K : Type} [Field K] [CharZero K] (u : Fin 0 → Derivation ℚ K K)
    (x : K) : abs_sum_exists_of_deg_lem u x = x := by
  simp [abs_sum_exists_of_deg_lem]

private theorem core_arithmetic_le_lem_2830 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hD : PolynomialRingsNs10.IsArtinGaloisEqPred4 G) (X : ComplexAnalyticNs64) {g : ℕ}
    (hX : X.PolynomialRingsNs10 g) : ∀ (n : ℕ) (u : Fin n → Derivation ℚ X.K X.K) (x : X.K),
      (∀ a, (∀ y ∈ X.κ, u a y = 0) ∧ ∀ i, AlgOfSize g X.y (u a (X.T i))) →
        AlgOfSize g X.y x → AlgOfSize (G^[n] g) X.y (abs_sum_exists_of_deg_lem u x)
  | 0, u, x, _, hx => by
    rw [artin_galois_eq_lem_10386]
    exact hx
  | n + 1, u, x, hu, hx => by
    rw [artin_galois_eq_lem_10496, Function.iterate_succ_apply']
    exact artin_galois_prop_lem_292 hD X hX (hG.core_arithmetic_le_lem_262 n g) (u 0) (hu 0).1 (hu 0).2
      (core_arithmetic_le_lem_2830 hG hD X hX n (fun j => u j.succ) x (fun a => hu a.succ) hx)

theorem artin_galois_eq_lem_7066 : IsMatrixLinearEqPred1122 := by
  intro G G' matrix_eq_zero_lem_168 hL X g m u x hX hm hu hx
  have hD : PolynomialRingsNs10.IsArtinGaloisEqPred4 G := hL.2.2.2.2.2.2.2.1
  refine artin_galois_prop_lem_3028 (core_arithmetic_le_lem_2830 matrix_eq_zero_lem_168.1 hD X hX m u x hu hx) ?_
  calc G^[m] g ≤ jump G g := matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_3712 (hm.trans (matrix_eq_zero_lem_168.1.core_arithmetic_le_lem_262 99 g))
    _ ≤ G' g := matrix_eq_zero_lem_168.2 g

end Arithmetic2.V.MatrixLinearNs768.MatrixLinearNs2264
