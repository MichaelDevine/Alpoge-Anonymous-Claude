module
public import Proofs.LinearRecurrence.ArtinGaloisNs1256LinearRecurrenceEq
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace MatrixLinearNs158

section Bounded
variable {σ : Type}

theorem mvpoly_poly_le_lem_296 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

theorem mvpoly_poly_le_lem_90 (g : ℕ) : Bounded2 g (0 : MvPolynomial σ ℤ) := (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.1

theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 i

theorem mvpoly_poly_tot_deg_le_lem_60 {g : ℕ} (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 m hm

theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded2 g P) (hQ : Bounded2 g' Q) :
    Bounded2 (g + g') (P * Q) := (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem polynomial_rings_prop_of_mvpoly_poly_lem_318 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (k : ℕ) : Bounded2 (k * g) (P ^ k) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem det_card_prop_of_mvpoly_poly_lem_8 {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ} (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded2 g (M i j)) : Bounded2 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (combinatorics_graph_eq_lem_6106 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem combinatorics_graph_prop_of_mvpoly_poly_lem_44 {g : ℕ} (R : MvPolynomial (Option σ) ℤ)
    (h : PolynomialRingsNs1488 g (optionEquivLeft ℤ σ R)) : Bounded2 (2 * g + 1) R :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 R h

theorem polynomial_rings_eq_of_mvpoly_poly_lem_1284 {K : Type} [CommRing K] (y : σ → K) (x : K) (R : MvPolynomial (Option σ) ℤ) :
    aeval (fun o : Option σ => o.elim x y) R = (optionEquivLeft ℤ σ R).eval₂ (aeval (R := ℤ) y).toRingHom x := by
  induction R using MvPolynomial.induction_on with
  | C a => simp only [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_732 {K : Type} [CommRing K] {g : ℕ} (y : σ → K)
    (q : Polynomial (MvPolynomial σ ℤ)) (hq : q.Monic) (hb : PolynomialRingsNs1488 g q) {x : K}
    (hx : q.eval₂ (aeval (R := ℤ) y).toRingHom x = 0) : AlgOfSize (2 * g + 1) y x :=
  ⟨(optionEquivLeft ℤ σ).symm q, by simpa using hq.ne_zero,
    combinatorics_graph_prop_of_mvpoly_poly_lem_44 _ (by simpa using hb), by rw [polynomial_rings_eq_of_mvpoly_poly_lem_1284, AlgEquiv.apply_symm_apply]; exact hx⟩

theorem artin_galois_prop_lem_278 {K : Type} [CommRing K] {y : σ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : AlgOfSize a y x) : AlgOfSize b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, mvpoly_poly_le_lem_296 h hb, he⟩

end Bounded

theorem poly_coeff_exists_lem_12 {R : Type} [Semiring R] (f h : Polynomial R) (m n : ℕ) (i j : Fin (m + n)) :
    Polynomial.sylvester f h m n i j = 0 ∨ (∃ k, Polynomial.sylvester f h m n i j = f.coeff k) ∨
      ∃ k, Polynomial.sylvester f h m n i j = h.coeff k := by
  induction j using Fin.addCases with
  | left j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_left]
    split_ifs
    · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · exact Or.inl rfl
  | right j =>
    simp only [Polynomial.sylvester, Matrix.of_apply, Fin.addCases_right]
    split_ifs
    · exact Or.inr (Or.inl ⟨_, rfl⟩)
    · exact Or.inl rfl

end MatrixLinearNs158

open MatrixLinearNs158

variable {E : ArtinGaloisNs758} {ι : Type} {w : ι → E.K} {g : ℕ}

namespace ArtinGaloisNs80
variable (M : ArtinGaloisNs80 g w)

theorem nat_deg_le_lem_74 : Bounded2 (8 * g ^ 2) M.matrix_linear_eq_lem_10600 := by
  classical
  have hn : M.minimal.natDegree ≤ g := M.size.2.2.2.2.2.1.1
  have hc : ∀ k, Bounded2 g (M.minimal.coeff k) := M.size.2.2.2.2.2.1.2
  have hentry : ∀ i j, Bounded2 (2 * g) (Polynomial.sylvester M.minimal (Polynomial.derivative M.minimal)
      M.minimal.natDegree (M.minimal.natDegree - 1) i j) := by
    intro i j
    rcases poly_coeff_exists_lem_12 M.minimal (Polynomial.derivative M.minimal) _ _ i j with h | ⟨k, h⟩ | ⟨k, h⟩ <;> rw [h]
    · exact mvpoly_poly_le_lem_90 _
    · exact mvpoly_poly_le_lem_296 (by omega) (hc k)
    · rw [Polynomial.coeff_derivative]
      by_cases hk : k + 1 ≤ M.minimal.natDegree
      · have hcast : ((k : MvPolynomial (Fin M.dim) ℤ) + 1) = C ((k + 1 : ℕ) : ℤ) := by
          rw [map_natCast, Nat.cast_succ]
        rw [hcast, two_mul]
        refine polynomial_rings_prop_of_mvpoly_poly_lem_300 (hc _) (mvpoly_poly_tot_deg_le_lem_60 _ ?_)
        rw [Int.natAbs_natCast]
        exact (hk.trans hn).trans Nat.lt_two_pow_self.le
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
        exact mvpoly_poly_le_lem_90 _
  have diff_det_eq_of_matrix_lem_6 := det_card_prop_of_mvpoly_poly_lem_8 _ hentry
  rw [Fintype.card_fin] at diff_det_eq_of_matrix_lem_6
  refine mvpoly_poly_le_lem_296 ?_ diff_det_eq_of_matrix_lem_6
  calc (M.minimal.natDegree + (M.minimal.natDegree - 1)) * (2 * g + (M.minimal.natDegree + (M.minimal.natDegree - 1)))
      ≤ (2 * g) * (2 * g + 2 * g) := Nat.mul_le_mul (by omega) (by omega)
    _ = 8 * g ^ 2 := by ring

theorem polynomial_rings_eq_lem_3942 : AlgOfSize (2 * g + 1) M.artinGaloisDef_538 M.artinGaloisDef_148 :=
  polynomial_rings_prop_of_mvpoly_poly_lem_732 _ M.minimal M.val_fld_4892 M.size.2.2.2.2.2.1
    ((M.artin_galois_prop_of_mvpoly_poly_lem_392 M.minimal M.prim).mp ((M.mvpoly_poly_fld_12 _).mpr dvd_rfl))

theorem polynomial_rings_eq_lem_3994 (l : ι) : AlgOfSize (2 * g + 1) M.artinGaloisDef_538 ((M.lead : E.K) * w l) := by
  refine polynomial_rings_prop_of_mvpoly_poly_lem_732 _ (M.eqn l) (M.prop_fld_388 l) (M.size.2.2.2.2.1 l).1 ?_
  have := (M.artin_galois_prop_of_mvpoly_poly_lem_392 (M.eqn l) _).mp (M.mvpoly_poly_mem_fld l)
  simpa [nsmul_eq_mul] using this

variable (G : ℕ → ℕ)

theorem polynomial_rings_prop_lem_1142 (hR : PolynomialRingsNs10.WittSubspaceNs60 G) {i : ℕ} (hi : i ≤ 2 * g + 1) :
    AlgOfSize (G (2 * g + 1)) M.artinGaloisDef_538 (M.artinGaloisDef_148 ^ i) := by
  have hq : QuotOfSize (2 * g + 1) (fun _ : Unit => M.artinGaloisDef_148) (M.artinGaloisDef_148 ^ i) := by
    refine ⟨X () ^ i, 1, mvpoly_poly_le_lem_296 (by simpa using hi) (polynomial_rings_prop_of_mvpoly_poly_lem_318 (mvpoly_poly_inj_le_lem_8 ()) i), ?_, by simp,
      by simp only [map_one, one_mul, map_pow, aeval_X]⟩
    rw [← C_1]
    exact mvpoly_poly_tot_deg_le_lem_60 1 Nat.one_le_two_pow
  exact (hR M.artinGaloisDef_956 (2 * g + 1) Unit).1 (fun _ => M.artinGaloisDef_148) _ (fun _ => M.polynomial_rings_eq_lem_3942) hq

theorem polynomial_rings_prop_lem_346 (hA : PolynomialRingsNs10.CoreArithmeticNs1630 G) (hG : CoreArithmeticNs3170 G) (l : ι) :
    AlgOfSize (G (G (G (2 * g + 1)))) M.artinGaloisDef_538 (w l) := by
  have h1 := M.polynomial_rings_eq_lem_3994 l
  have hlead : AlgOfSize (G (2 * g + 1)) M.artinGaloisDef_538 ((M.lead : ℤ) : E.K) :=
    (hA M.artinGaloisDef_956 (2 * g + 1) _ _ h1 h1).2.2.2.2.2 M.lead (by
      rw [Int.natAbs_natCast]; exact (M.size.2.1.trans (by omega)).trans Nat.lt_two_pow_self.le)
  have hinv := (hA M.artinGaloisDef_956 (G (2 * g + 1)) _ _ hlead hlead).2.2.2.1
  have h_eq_hyp_8490 := artin_galois_prop_lem_278 ((hG.core_arithmetic_le_lem_36 _).le.trans (hG.core_arithmetic_le_lem_36 _).le) h1
  have mvpoly_poly_tot_deg_le_lem_206 := (hA M.artinGaloisDef_956 (G (G (2 * g + 1))) _ _ hinv h_eq_hyp_8490).2.1
  have coeff_ne_zero_of_val_lem : ((M.lead : ℤ) : E.K) ≠ 0 := by exact_mod_cast M.val_fld_2552.ne'
  have heq : ((M.lead : ℤ) : E.K)⁻¹ * ((M.lead : E.K) * w l) = w l := by
    rw [Int.cast_natCast] at coeff_ne_zero_of_val_lem ⊢; rw [← mul_assoc, inv_mul_cancel₀ coeff_ne_zero_of_val_lem, one_mul]
  have h2 : AlgOfSize (G (G (G (2 * g + 1)))) M.artinGaloisDef_538 (((M.lead : ℤ) : E.K)⁻¹ * ((M.lead : E.K) * w l)) :=
    mvpoly_poly_tot_deg_le_lem_206
  rwa [heq] at h2

end ArtinGaloisNs80
end Arithmetic2.ArtinGaloisNs1256
