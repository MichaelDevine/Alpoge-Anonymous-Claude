import Proofs.MvPolynomial.MvpolyPolyAlgHom53
import Proofs.MvPolynomial.MvpolyPolyMatrix149
import Proofs.Derivation.DerivationMvpolyPolyEq38
import Proofs.Derivation.DerivationMvpolyPoly58
import Proofs.MvPolynomial.MvpolyPolyAlgHomEq27
import Proofs.MvPolynomial.MvpolyPolyMatrixEq59
import Proofs.MvPolynomial.MvpolyPolyRingHomEq43
import Proofs.MvPolynomial.MvpolyPolyLocalizationNeZero3
import Proofs.MvPolynomial.MvpolyPolyMatrixEq60

noncomputable section
namespace aux_sym_4781.AuxNs1710.aux_sym_7744
open aux_sym_5167
open D Polynomial

variable {F : Type} [Field F]

theorem mvpoly_le_of_eval_lem [CharZero F] {N : ℕ} (hN : 4 ≤ N) {G : MvPolynomial (Fin 3) F} (hS : auxDef_101 N G)
    {u v : F}
    (hc : MvPolynomial.eval ![u, 1, v] G ≠ 0) :
    ∃ j : ℕ, j ≤ 2 * N ^ 3 ∧ ∀ h : AuxStruct153 F, h ∣ aux_sym_81 (aux_sym_864 G u v) (derivative (aux_sym_864 G u v)) →
      h ∣ aux_sym_81 (aux_sym_864 G u v) (aux_sym_9992 (aux_sym_864 G u v) 1 j (MvPolynomial.C ((j : F) ^ 2))) →
        h.totalDegree + 2 * N < 1 * N * (N - 1) := by
  set G' := aux_sym_864 G u v
  have hF : AuxNs781 1 N G' := of_mvpoly_eval_lem_10 hS.1 hc
  have hΔ : aux_sym_81 G' (derivative G') ≠ 0 := aux_ne_zero_lem_304 hF.monic (of_mvpoly_eval_lem_11 hS hc)
  obtain ⟨j, hj, h_step_14654⟩ := aux_lem_32321 hF hΔ (fun x y z hp => ne_zero_of_mvpoly_eval_lem hS hc hp)
  refine ⟨j, hj, fun h h1 h2 => ?_⟩
  have aux_sym_8921 : (aux_sym_81 G' (derivative G')).IsHomogeneous (N * (1 * (N - 1))) :=
      AuxNs6255.aux_lem_19187 hF
  have h0 : h.totalDegree = 0 := by
    refine mvpoly_eq_zero_of_alg_hom_eval_lem aux_sym_8921 hΔ (fun x z hxz hx => ?_) h1 h2
    intro hΦ
    rw [mvpoly_alg_hom_eq_of_poly_lem _ hF.monic] at hΦ
    obtain ⟨y, hy1, hy2⟩ :=
      (mvpoly_eval_iff_of_poly_lem (hF.monic.map (MvPolynomial.map (algebraMap F (AlgebraicClosure F)))) _
          x z).1 hΦ
    exact h_step_14654 x y z hxz hx hy1 hy2
  rw [h0]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 4 := ⟨N - 4, by omega⟩
  rw [one_mul, show k + 4 - 1 = k + 3 by omega]
  nlinarith

end aux_sym_4781.AuxNs1710.aux_sym_7744
