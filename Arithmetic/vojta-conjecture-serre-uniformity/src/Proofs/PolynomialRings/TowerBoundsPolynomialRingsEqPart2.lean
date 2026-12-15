import Proofs.PolynomialRings.TowerBoundsPolynomialRingsEq
import Proofs.PolynomialRings.PolynomialRingsNs1842AbelianHeightsLe
import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

noncomputable section
namespace Arithmetic2.TowerBounds
open AbcStatement MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.PolynomialRingsNs1842

namespace PolynomialRingsNs152

theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 {σ K : Type} [CommRing K] (z : σ → K) (v : K) (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval z).toRingHom v = aeval (fun o : Option σ => o.elim v z) H := by
  have h : (Polynomial.eval₂RingHom (aeval z).toRingHom v).comp (optionEquivLeft ℤ σ).toRingEquiv.toRingHom =
      (aeval (fun o : Option σ => o.elim v z)).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro o
      cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]
  exact DFunLike.congr_fun h H

theorem mvpoly_poly_eq_lem_2422 {s n : ℕ} {A : Type} [CommRing A] (T : Fin n → Fin s) (p : MvPolynomial (Fin s) ℤ)
    (Q : Polynomial (MvPolynomial (Fin n) ℤ)) (w : Fin s → A) :
    aeval w (Q.eval₂ (rename T).toRingHom p) = Q.eval₂ (aeval (w ∘ T)).toRingHom (aeval w p) := by
  have h := Polynomial.hom_eval₂ Q (rename T).toRingHom (aeval w).toRingHom p
  rw [show (aeval w).toRingHom.comp (rename T).toRingHom = (aeval (w ∘ T)).toRingHom from
    RingHom.ext fun q => by simp [aeval_rename]] at h
  exact h

theorem polynomial_rings_le_lem_1386 (x : ℕ) : tower 2 x = 2 ^ 2 ^ x := rfl

theorem core_arithmetic_le_lem_3960 (g : ℕ) : abelian_heights_le_lem_190 g g ≤ tower 2 (10 ^ 6 * (g + 1)) := by
  have h0 : g + 1 < 2 ^ (g + 1) := Nat.lt_two_pow_self
  have h2 : g + 1 + 10 ^ 5 * (g + 1) ≤ 10 ^ 6 * (g + 1) := by
    have h3 : g + 1 + 10 ^ 5 * (g + 1) = (10 ^ 5 + 1) * (g + 1) := by ring
    rw [h3]
    exact Nat.mul_le_mul_right _ (by norm_num)
  rw [polynomial_rings_le_lem_1386, abelian_heights_le_lem_190]
  generalize 10 ^ 5 * (g + 1) = N at h2 ⊢
  generalize 10 ^ 6 * (g + 1) = M at h2 ⊢
  have h4 : (g + 1) * 2 ^ N ≤ 2 ^ M :=
    calc (g + 1) * 2 ^ N ≤ 2 ^ (g + 1) * 2 ^ N := Nat.mul_le_mul_right _ h0.le
      _ = 2 ^ (g + 1 + N) := (pow_add _ _ _).symm
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) h2
  calc (g + 2) ^ 2 ^ N ≤ (2 ^ (g + 1)) ^ 2 ^ N := Nat.pow_le_pow_left (by omega) _
    _ = 2 ^ ((g + 1) * 2 ^ N) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ 2 ^ M := Nat.pow_le_pow_right (by norm_num) h4

end PolynomialRingsNs152

open PolynomialRingsNs152 in
theorem inj_eq_lem_118 (hS : Arithmetic2.DivisorialModels.ConvexMeasureNs2232) (hG : PolynomialRingsNs1842.IsPolynomialRingsLePred160) : PolynomialRingsNs152 := by
  intro g K F _ _ _ n s x T p y hs hgen hind hx hp hpx hspec hpy
  classical
  have hT : Function.Injective T := hind.injective.of_comp
  have hn : n ≤ s := by simpa using Fintype.card_le_of_injective T hT
  have hbasis : IsTranscendenceBasis ℚ (x ∘ T) := (hS K n (x ∘ T)).1 g ⟨hind, hn.trans hs, s, hs, x, hx, hgen⟩
  have prop_fld_480 := hG g K n (x ∘ T) hbasis (hn.trans hs)
  obtain ⟨-, -, -, hC, -⟩ := combinatorics_graph_eq_lem_6106 (Fin s) (Fin s) g g p p
  have matrix_linear_le_lem_796 : Bounded2 g (1 : MvPolynomial (Fin s) ℤ) := by
    simpa using hC 1 (by simpa using Nat.one_le_two_pow)
  have hq : QuotOfSize g x (aeval x p) := ⟨p, 1, hp, matrix_linear_le_lem_796, by simp, by simp⟩
  have hcard : Fintype.card (Fin s) ≤ (g + 2) ^ 2 := by
    rw [Fintype.card_fin]
    exact (hs.trans (Nat.le_add_right g 2)).trans (Nat.le_self_pow two_ne_zero _)
  obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_mem_hyp_2294⟩ := prop_fld_480.quot g (Fin s) x (aeval x p) hcard hx hq
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h_step_hyp_51478, -⟩ :=
    combinatorics_graph_eq_lem_6106 (Fin n) (Fin n) (abelian_heights_le_lem_190 g g) (abelian_heights_le_lem_190 g g) 0 0
  have prop_fld_520 : optionEquivLeft ℤ (Fin n) H ≠ 0 := fun h =>
    h_ne_zero_hyp_280 ((optionEquivLeft ℤ (Fin n)).injective (h.trans (map_zero _).symm))
  have polynomial_rings_eq_lem_496 : Bounded2 (abelian_heights_le_lem_190 g g) (optionEquivLeft ℤ (Fin n) H).trailingCoeff := (h_step_hyp_51478 H h_step_hyp_60686).2 _
  have hc0 : (optionEquivLeft ℤ (Fin n) H).trailingCoeff ≠ 0 := mt Polynomial.trailingCoeff_eq_zero.mp prop_fld_520
  obtain ⟨Q, hQ⟩ : Polynomial.X ^ (optionEquivLeft ℤ (Fin n) H).natTrailingDegree ∣ optionEquivLeft ℤ (Fin n) H :=
    Polynomial.X_pow_dvd_iff.2 fun d hd => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hd
  have h_ne_zero_hyp_604 : Q.coeff 0 = (optionEquivLeft ℤ (Fin n) H).trailingCoeff := by
    have h := Polynomial.coeff_X_pow_mul Q (optionEquivLeft ℤ (Fin n) H).natTrailingDegree 0
    rw [zero_add, ← hQ] at h
    exact h.symm
  have hQx : Q.eval₂ (aeval (x ∘ T)).toRingHom (aeval x p) = 0 := by
    have h := (polynomial_rings_eq_of_mvpoly_poly_lem_666 (x ∘ T) (aeval x p) H).trans h_mem_hyp_2294
    rw [hQ, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow] at h
    exact (mul_eq_zero.1 h).resolve_left (pow_ne_zero _ hpx)
  have h_lt_hyp_644 := hspec _ ((mvpoly_poly_eq_lem_2422 T p Q x).trans hQx)
  rw [mvpoly_poly_eq_lem_2422, hpy, Polynomial.eval₂_at_zero] at h_lt_hyp_644
  obtain ⟨hmono, -⟩ := combinatorics_graph_eq_lem_6106 (Fin n) (Fin n) (abelian_heights_le_lem_190 g g) (tower 2 (10 ^ 6 * (g + 1)))
    (optionEquivLeft ℤ (Fin n) H).trailingCoeff 0
  refine ⟨_, hc0, hmono (core_arithmetic_le_lem_3960 g) polynomial_rings_eq_lem_496, ?_⟩
  rw [← h_ne_zero_hyp_604]
  exact h_lt_hyp_644

end Arithmetic2.TowerBounds
