module
public import Proofs.WittSubspace.EffectiveFormMvpolyPolyMvpoly

@[expose] public section

namespace Arithmetic2.CurveReduction.EffectiveForm
open MvPolynomial Arithmetic2.V.EffectiveForm
open Fintype (card)

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P)
    (hg : g ≤ g') : Bounded2 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

private theorem witt_subspace_prop_of_mvpoly_poly_lem_18 {σ : Type} {g g' : ℕ} {q : Polynomial (MvPolynomial σ ℤ)}
    (h : PolynomialRingsNs1488 g q) (hg : g ≤ g') : PolynomialRingsNs1488 g' q :=
  ⟨h.1.trans hg, fun k => witt_subspace_prop_of_mvpoly_poly_lem_190 (h.2 k) hg⟩

private theorem polynomial_rings_prop_lem_250 {τ R : Type} [CommRing R] {g g' : ℕ} {w : τ → R} {x : R}
    (h : PolynomialRingsNs1624 g w x) (hg : g ≤ g') : PolynomialRingsNs1624 g' w x := by
  obtain ⟨ν, hν, coeff_ne_zero_of_val_lem, hx⟩ := h
  exact ⟨ν, witt_subspace_prop_of_mvpoly_poly_lem_18 hν hg, coeff_ne_zero_of_val_lem, hx⟩

private theorem polynomial_rings_prop_lem_1226 {ι : Type} [Fintype ι] [DecidableEq ι] {𝒟 : PlaquetteModels ι} {g g' : ℕ}
    (h : 𝒟.Sized2 g) (hg : g ≤ g') : 𝒟.Sized2 g' :=
  ⟨h.card_le.trans hg, fun l => witt_subspace_prop_of_mvpoly_poly_lem_18 (h.bounded l) hg, h.pos,
    witt_subspace_prop_of_mvpoly_poly_lem_190 h.val_fld_5412 hg, h.val_fld_3670, h.val_fld_4492⟩

private theorem polynomial_rings_le_lem_804 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem combinatorics_graph_le_lem_1586 {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) {k l : ℕ} (artin_galois_exists_lem_838 : k ≤ l) (b : ℕ) :
    G^[k] b ≤ G^[l] b :=
  monotone_nat_of_le_succ (f := fun j => G^[j] b)
    (fun j => by simpa only [Function.iterate_succ_apply'] using polynomial_rings_le_lem_804 hG _) artin_galois_exists_lem_838

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_296 (hE : WittSubspaceStruct2) {G : ℕ → ℕ} (hG : CoreArithmeticNs3170 G) (hT : HeightTransfer G)
    (hC : IsWittMvpolyPolyLePred20 G) {ι F : Type} [Fintype ι] [DecidableEq ι] [Field F] [CharZero F] {g : ℕ}
    {S : Set (MvPolynomial ι ℤ)} {D : MvPolynomial ι ℤ} {t : ι → F} (hι : card ι ≤ g)
    (hS : IsMvpolyPolyMvpolyMemPred g S) (hD : Bounded2 g D) (ht : IsWittMvpolyPolyEqZeroPred2 S t) (h_step_hyp_24056 : aeval t D ≠ 0)
    (n : ℕ) (T : Finset ι) (h : ℕ) (hn : T.card = n) (hgh : g ≤ h)
    (hroots : ∀ l ∉ T, PolynomialRingsNs1624 h (fun i : T => t i) (t l)) :
    ∃ 𝒟 : PlaquetteModels ι, 𝒟.Sized2 (G^[2 * n + 1] h) ∧ 𝒟.ConvexMeasureNs1108 t S D := by
  induction n using Nat.strong_induction_on generalizing T h with
  | _ n ih =>
  rcases hC ι F h S D t T (hι.trans hgh) (fun q hq => witt_subspace_prop_of_mvpoly_poly_lem_190 (hS q hq) hgh)
    (witt_subspace_prop_of_mvpoly_poly_lem_190 hD hgh) ht h_step_hyp_24056 hroots with ⟨𝒟, hs, h_step_hyp_7972⟩ | hex
  · exact ⟨𝒟, polynomial_rings_prop_lem_1226 hs (combinatorics_graph_le_lem_1586 hG (k := 1) (by omega) h), h_step_hyp_7972⟩
  obtain ⟨i, hi, hri⟩ := hE ι F (G h) T t hex
  have core_arithmetic_le_lem_1142 : 0 < n := hn ▸ Finset.card_pos.2 ⟨i, hi⟩
  have h_step_hyp_59874 := polynomial_rings_le_lem_804 hG (G h)
  obtain ⟨𝒟, hs, h_step_hyp_7972⟩ := ih (n - 1) (by omega) (T.erase i) (G (G h))
    (by rw [Finset.card_erase_of_mem hi, hn]) (hgh.trans ((polynomial_rings_le_lem_804 hG h).trans h_step_hyp_59874))
    fun l hl => by
      by_cases hli : l = i
      · subst hli
        exact polynomial_rings_prop_lem_250 hri h_step_hyp_59874
      · exact hT ι F (G h) T i t (t l) hi hri (polynomial_rings_prop_lem_250
          (hroots l fun h_norm_hyp_30 => hl (Finset.mem_erase.2 ⟨hli, h_norm_hyp_30⟩)) (polynomial_rings_le_lem_804 hG h))
  refine ⟨𝒟, ?_, h_step_hyp_7972⟩
  rwa [show G (G h) = G^[2] h from rfl, ← Function.iterate_add_apply,
    show 2 * (n - 1) + 1 + 2 = 2 * n + 1 by omega] at hs

theorem polynomial_rings_eq_lem_5746 : IsCoreArithmeticEqPred2824 := by
  intro hE G G' matrix_eq_zero_lem_168 hT hC ι F _ _ _ _ g S D t hι hS hD ht h_step_hyp_24056
  obtain ⟨𝒟, hs, h_step_hyp_7972⟩ := polynomial_rings_prop_of_mvpoly_poly_lem_296 hE matrix_eq_zero_lem_168.1 hT hC hι hS hD ht h_step_hyp_24056 (card ι) Finset.univ g
    Finset.card_univ le_rfl fun l hl => absurd (Finset.mem_univ l) hl
  refine ⟨𝒟, polynomial_rings_prop_lem_1226 hs ?_, h_step_hyp_7972⟩
  have hsq : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h_eq_hyp_126 : 2 * card ι + 1 ≤ G^[99] g :=
    calc 2 * card ι + 1 ≤ G^[1] g := by
          have := matrix_eq_zero_lem_168.1.2 g
          simp only [Function.iterate_one]
          nlinarith
      _ ≤ G^[99] g := combinatorics_graph_le_lem_1586 matrix_eq_zero_lem_168.1 (by omega) g
  exact (combinatorics_graph_le_lem_1586 matrix_eq_zero_lem_168.1 h_eq_hyp_126 g).trans (matrix_eq_zero_lem_168.2 g)

end Arithmetic2.CurveReduction.EffectiveForm
