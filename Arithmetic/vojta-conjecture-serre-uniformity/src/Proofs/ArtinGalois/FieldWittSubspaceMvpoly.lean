module

public import Proofs.PolynomialRings.FieldSized2
public import Proofs.ArtinGalois.ArtinGaloisNs3096DerivSumEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open MvPolynomial
open Fintype (card)

namespace ArtinGaloisNs2290

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) :
    Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, hz⟩

theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (g + 1) ≤ G' g := by
  obtain ⟨⟨hmono, h_eq_hyp_6070⟩, hle⟩ := hG
  have ideal_mem_lem_130 : ∀ b, b + 1 ≤ G b := fun b =>
    ((Nat.le_succ (b + 1)).trans (Nat.le_self_pow (by omega) (b + 2))).trans (h_eq_hyp_6070 b)
  have coreArithmeticDef_2274 : id ≤ G := fun b => (Nat.le_succ b).trans (ideal_mem_lem_130 b)
  calc G (g + 1) ≤ G (G g) := hmono (ideal_mem_lem_130 g)
    _ = G^[2] g := rfl
    _ ≤ G^[97] (G^[2] g) := by exact Function.id_le_iterate_of_id_le coreArithmeticDef_2274 97 (G^[2] g)
    _ = G^[99] g := by rw [← Function.iterate_add_apply]
    _ ≤ G' g := hle g

theorem deriv_eq_of_mvpoly_poly_lem_214 {K σ : Type} [Field K] [CharZero K] [Fintype σ] (D : Derivation ℚ K K) (x : σ → K)
    (P : MvPolynomial σ ℤ) : D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    have : D (a : K) = 0 := by
      rw [show (a : K) = algebraMap ℚ K (a : ℚ) by simp]
      exact D.map_algebraMap _
    simp [this]
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    classical
    have aux : ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) = D (x i) := by
      simp [pderiv_X, Pi.single_apply]
    have hsum : ∑ j, aeval x (pderiv j (p * X i)) * D (x j) = x i * ∑ j, aeval x (pderiv j p) * D (x j) +
        aeval x p * ∑ j, aeval x (pderiv j (X i : MvPolynomial σ ℤ)) * D (x j) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Derivation.leibniz]
      simp only [smul_eq_mul, map_add, map_mul, aeval_X]
      ring
    rw [hsum, aux, ← hp, map_mul, aeval_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    ring

theorem matrix_linear_ne_zero_lem_130 {K : Type} [Field K] [CharZero K] {s : ℕ} (D : Fin s → Derivation ℚ K K)
    {u : Fin s → K} (hu : abelianHeightsDef_608 D u ≠ 0) (i : Fin s) : u i ≠ 0 := fun h0 =>
  hu (Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])

end ArtinGaloisNs2290

open ArtinGaloisNs2290 in
theorem artin_galois_eq_lem_2440 : ArtinGaloisNs2290 := by
  intro G G' hG hL g X τ γ ι _ _ _ y c w hS η η' i₀ log_height_finrank_log_le_lem_8 hη val_fld_128 heq
  let E : ArtinGaloisNs758 := ⟨X.K, τ, y, hS.indep⟩
  set z : Option (Fin X.s) → X.K := fun o => o.elim (η' i₀) η with hz
  have hcard := hS.card_le
  have hc : E.ConvexMeasureNs1988 (g + 1) c :=
    ⟨by change card τ ≤ g + 1; omega, by omega, fun j => artin_galois_prop_lem_3028 (Nat.le_succ g) (hS.size.1 j)⟩
  have h_step_hyp_12176 : E.ConvexMeasureNs1988 (g + 1) z := by
    refine ⟨by change card τ ≤ g + 1; omega, by simp; omega, fun o => ?_⟩
    cases o with
    | none => exact artin_galois_prop_lem_3028 (Nat.le_succ g) (log_height_finrank_log_le_lem_8 i₀).2
    | some i => exact artin_galois_prop_lem_3028 (Nat.le_succ g) (log_height_finrank_log_le_lem_8 i).1
  have h_lin_indep_not_hyp : ¬ AlgebraicIndependent X.κ z := by
    intro hind
    have h1 := hind.lift_cardinalMk_le_trdeg
    have h2 := X.basis.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin] at h1 h2
    rw [← h2] at h1
    norm_cast at h1
    omega
  rw [hS.base] at h_lin_indep_not_hyp
  obtain ⟨P, hPb, hP0, j, hj⟩ := hL.2.2.2.1 E (g + 1) γ (Option (Fin X.s)) c z hc h_step_hyp_12176 h_lin_indep_not_hyp
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ Q, abelianHeightsDef_36 c z Q = aeval (Sum.elim c z) Q := fun Q => by
    simp [abelianHeightsDef_36, aeval_eq_eval₂Hom, algebraMap_int_eq]
  have hc0 : ∀ a k, X.D a (c k) = 0 := fun a k =>
    X.vertical a (c k) (hS.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩)
  have chain : ∀ a, ∑ k, aeval (Sum.elim c z) (pderiv (.inr k) P) * X.D a (z k) = 0 := fun a => by
    have := deriv_eq_of_mvpoly_poly_lem_214 (X.D a) (Sum.elim c z) P
    rw [hP0, map_zero, Fintype.sum_sum_type] at this
    simpa [hc0] using this.symm
  obtain ⟨coreArithmeticDef_2274, witt_subspace_eq_zero_lem_174⟩ := ArtinGaloisNs3096.artin_galois_eq_zero_of_sum_lem_36 X.D η η' i₀ hη val_fld_128 heq _ chain
  have hnone : aeval (Sum.elim c z) (pderiv (.inr none) P) ≠ 0 := fun h0 => hj (witt_subspace_eq_zero_lem_174 h0 j)
  have hsome : aeval (Sum.elim c z) (pderiv (.inr (some i₀)) P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at coreArithmeticDef_2274
    exact hnone ((mul_eq_zero.mp coreArithmeticDef_2274).resolve_left (mul_ne_zero val_fld_128 (matrix_linear_ne_zero_lem_130 X.D val_fld_128 i₀)))
  refine ⟨P, witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_le_lem_1000 hG g) hPb, ?_, ?_, ?_, ?_⟩
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hP0
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hnone
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hsome
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12]; exact coreArithmeticDef_2274


end Arithmetic2.V.EffectiveForm.Field
