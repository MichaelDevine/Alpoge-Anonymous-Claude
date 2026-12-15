module
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsLe
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsNe
public import Proofs.PolynomialRings.MatrixLinearNs708PolynomialRingsEq
public import Proofs.SchemesCurves.MatrixLinearNs708SchemesCurves710
public import Proofs.CoreArithmetic.PolynomialRingsNs10CoreArithmeticEq

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent
open MvPolynomial Arithmetic2.V.EffectiveForm

namespace PolynomialRingsNs1062

theorem artin_galois_eq_lem_8608 {C Ω α β : Type} [Field C] [Field Ω] [Algebra C Ω] {u : α → C} (w : β → Ω) {m : ℕ} {x : C}
    (h : AlgOfSize m u x) : AlgOfSize m (Sum.elim (fun i => algebraMap C Ω (u i)) w) (algebraMap C Ω x) := by
  obtain ⟨H, hH, hb, hz⟩ := h
  refine ⟨rename (Option.map Sum.inl) H, fun h0 => hH (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h0, map_zero])), hb.rename _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (α ⊕ β) => o.elim (algebraMap C Ω x) (Sum.elim (fun i => algebraMap C Ω (u i)) w)) ∘
      Option.map Sum.inl) = algebraMap C Ω ∘ fun o : Option α => o.elim x u := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, hz, map_zero]

theorem polynomial_rings_le_lem_1500 {G G' : ℕ → ℕ} (h : CoreArithmeticNs78 1 G G') (g : ℕ) : G^[4] (2 * g) ≤ G' g := by
  have hG := h.1
  have h2 : 2 * g ≤ G g := by
    have h1 := hG.2 g
    have h3 : (g + 2) ^ 2 ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  calc G^[4] (2 * g) ≤ G^[4] (G g) := hG.core_arithmetic_le_lem_2330 le_rfl h2
    _ = G^[5] g := (Function.iterate_succ_apply G 4 g).symm
    _ ≤ G^[G^[99] g] g := hG.core_arithmetic_le_lem_2330 (by have := hG.artin_galois_le_lem_3310 99 g; omega) le_rfl
    _ ≤ G' g := by simpa only [Function.iterate_one, jump] using h.2 g

end PolynomialRingsNs1062

open PolynomialRingsNs1062 in
theorem polynomial_rings_eq_lem_4780 : PolynomialRingsNs1062 := by
  intro hsub matrix_linear_ne_zero_lem_686 G G' matrix_eq_zero_lem_168 hT h_step_hyp_31558 S g θ hS Ω C _ _ _ _ _ _ _ _ _ _ _ _ _ P o ξ Γ
  have hG : CoreArithmeticNs3170 G := matrix_eq_zero_lem_168.1
  have hL : PolynomialRingsNs10.CoreArithmeticNs134 G := hT.1
  have hle : G^[4] (2 * g) ≤ G' g := polynomial_rings_le_lem_1500 matrix_eq_zero_lem_168 g
  have hmono : ∀ i j, i ≤ j → G^[i] (2 * g) ≤ G^[j] (2 * g) := fun i j hij => hG.core_arithmetic_le_lem_2330 hij le_rfl
  obtain ⟨Q, η, hη, hQ, h_step_hyp_56530, hspec⟩ := MatrixLinearNs708.PolynomialRingsNs1844.polynomial_rings_exists_lem_82 S hG h_step_hyp_31558 Γ
  obtain ⟨t, ht⟩ := MatrixLinearNs708.PolynomialRingsNs1844.abelian_heights_exists_of_prime_spectrum_lem_2 S Γ
  obtain ⟨H, hH, h_step_hyp_10084⟩ := MatrixLinearNs708.PolynomialRingsNs1844.schemes_curves_prop_of_sum_lem_14 S hsub matrix_linear_ne_zero_lem_686 Γ t ht hη hQ hspec
  have core_arithmetic_eq_lem_15176 : AlgebraicIndependent ℚ (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t) :=
    Γ.basis.1
  have hgm : g ≤ G^[2] (2 * g) := (by omega : g ≤ 2 * g).trans (hG.core_arithmetic_le_lem_262 2 _)
  have h_step_hyp_62314 : ∀ l, AlgOfSize (G^[2] (2 * g)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)
      (ξ l) := fun l => (Γ.size l).mono hgm
  have hQs := S.G.polynomial_rings_eq_lem_3870 S.homogeneous (IsScalarTower.toAlgHom S.k C Ω) hQ
  have h_step_hyp_54306 : ∀ l, AlgOfSize (G^[2] (2 * g)) (Sum.elim (fun i => algebraMap C Ω (Γ.u i)) fun t : Γ.T => ξ t)
      (IsScalarTower.toAlgHom S.k C Ω (η l)) := fun l => artin_galois_eq_lem_8608 _ (h_step_hyp_56530 l)
  obtain ⟨o', z, hz, h_ne_zero_hyp_66, hzs⟩ :=
    S.polynomial_rings_exists_lem_704 hL.nat_deg_ne_zero_of_coeff_lem hgm hS core_arithmetic_eq_lem_15176 Γ.convex_measure_prop_lem_1812 hQs h_step_hyp_62314 h_step_hyp_54306
  have hcard : Fintype.card (Fin Γ.a ⊕ Γ.T) ≤ G (G^[2] (2 * g)) ∧ S.r + 1 ≤ G (G^[2] (2 * g)) := by
    have h0 := Γ.card
    have h1 : Γ.T.card ≤ S.r + 1 := by simpa using Finset.card_le_univ Γ.T
    have h3 : 2 * g ≤ G (G^[2] (2 * g)) := hG.core_arithmetic_le_lem_262 3 (2 * g)
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
    omega
  obtain ⟨T', h_step_hyp_27992, h_step_hyp_31178⟩ := S.polynomial_rings_eq_of_card_lem_10 hL.dependent hG core_arithmetic_eq_lem_15176 hcard.1 z hcard.2 hzs
  refine ⟨Q, η, H, _, o', z, T', hη, hQ, fun l => (h_step_hyp_56530 l).mono ((hmono 2 4 (by norm_num)).trans hle), hspec, rfl,
    hH, h_step_hyp_10084, hz, h_ne_zero_hyp_66, (S.artin_galois_iff_lem_510 _).2 h_step_hyp_27992, fun l => (h_step_hyp_31178 l).mono (le_of_eq_of_le ?_ hle)⟩
  rfl

end Corollaries.LogCotangent
