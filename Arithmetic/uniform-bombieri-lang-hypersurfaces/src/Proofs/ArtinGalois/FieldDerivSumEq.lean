module
public import Proofs.PolynomialRings.FieldSized2
public import Proofs.ArtinGalois.ArtinGaloisNs3096DerivSumEq

@[expose] public section

noncomputable section
namespace Arithmetic2.V.EffectiveForm.Field
open MvPolynomial

private theorem deriv_sum_eq_of_mvpoly_poly_lem_154 {K σ : Type} [Field K] [CharZero K] [Fintype σ]
    (D : Derivation ℚ K K) (x : σ → K) (P : MvPolynomial σ ℤ) :
    D (aeval x P) = ∑ j, aeval x (pderiv j P) * D (x j) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    classical
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, pderiv_X, Pi.single_apply,
      Finset.mul_sum]
    simp [mul_ite, apply_ite (aeval x), add_mul, Finset.sum_add_distrib, mul_assoc]

private theorem polynomial_rings_le_lem_1000 {G G' : ℕ → ℕ} (hG : Lift G G') (g : ℕ) : G (g + 1) ≤ G' g := by
  have coreArithmeticDef_2274 : id ≤ G := fun b => by
    have := hG.1.2 b
    have : b < (b + 2) ^ (b + 2) := by
      calc b < b + 2 := by omega
        _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
    simp only [id]; omega
  have h1 : g + 1 ≤ G g := by
    have := hG.1.2 g
    have : g + 2 ≤ (g + 2) ^ (g + 2) := Nat.le_self_pow (by omega) _
    omega
  calc G (g + 1) ≤ G^[2] g := by
        rw [Function.iterate_succ_apply', Function.iterate_one]; exact hG.1.1 h1
    _ ≤ G^[99] g := Function.monotone_iterate_of_id_le coreArithmeticDef_2274 (by norm_num) g
    _ ≤ G' g := hG.2 g

private theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : Bounded2 g P) : Bounded2 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem artin_galois_prop_lem_3028 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : AlgOfSize g y x) : AlgOfSize g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, witt_subspace_prop_of_mvpoly_poly_lem_190 h hb, he⟩

private theorem matrix_linear_ne_zero_lem_130 {K : Type} [Field K] [CharZero K] {s : ℕ}
    (D : Fin s → Derivation ℚ K K) {u : Fin s → K} (hu : abelianHeightsDef_608 D u ≠ 0) (i : Fin s) : u i ≠ 0 :=
  fun h0 => hu (Matrix.det_eq_zero_of_column_eq_zero i fun a => by simp [h0])

theorem artin_galois_eq_lem_2440 : ArtinGaloisNs2290 := by
  intro G G' hG witt_subspace_eq_of_mvpoly_poly_lem_350 g X τ γ ι _ _ _ y c w hS η η' i₀ log_height_finrank_log_le_lem_8 hη val_fld_128 heq
  set z : Option (Fin X.s) → X.K := fun o => o.elim (η' i₀) η
  let E : ArtinGaloisNs758 := ⟨X.K, τ, y, hS.indep⟩
  have hcard := hS.card_le
  have hc : E.ConvexMeasureNs1988 (g + 1) c := ⟨by change Fintype.card τ ≤ g + 1; omega, by omega,
    fun j => artin_galois_prop_lem_3028 (by omega) (hS.size.1 j)⟩
  have hzf : E.ConvexMeasureNs1988 (g + 1) z := ⟨by change Fintype.card τ ≤ g + 1; omega,
    by simp only [Fintype.card_option, Fintype.card_fin]; omega, fun o => by
      cases o with
      | none => exact artin_galois_prop_lem_3028 (by omega) (log_height_finrank_log_le_lem_8 i₀).2
      | some i => exact artin_galois_prop_lem_3028 (by omega) (log_height_finrank_log_le_lem_8 i).1⟩
  have h_lin_indep_not_hyp : ¬ AlgebraicIndependent (gen c) z := by
    intro hind
    rw [← hS.base] at hind
    have h1 := hind.lift_cardinalMk_le_trdeg
    have h2 := X.basis.lift_cardinalMk_eq_trdeg
    simp only [Cardinal.lift_id, Cardinal.mk_fintype, Fintype.card_option, Fintype.card_fin]
      at h1 h2
    rw [← h2] at h1
    norm_cast at h1
    omega
  obtain ⟨P, hPb, hP0, j, hj⟩ := witt_subspace_eq_of_mvpoly_poly_lem_350.2.2.2.1 E (g + 1) γ (Option (Fin X.s)) c z hc hzf h_lin_indep_not_hyp
  have matrix_linear_eq_of_mvpoly_poly_lem_12 : ∀ Q : MvPolynomial (γ ⊕ Option (Fin X.s)) ℤ, abelianHeightsDef_36 c z Q = aeval (Sum.elim c z) Q :=
    fun _ => rfl
  have chain : ∀ a, ∑ k, aeval (Sum.elim c z) (pderiv (.inr k) P) * X.D a (z k) = 0 := fun a => by
    have h := deriv_sum_eq_of_mvpoly_poly_lem_154 (X.D a) (Sum.elim c z) P
    rw [hP0, map_zero, Fintype.sum_sum_type] at h
    have hc0 : ∀ k, X.D a (c k) = 0 := fun k =>
      X.vertical a _ (hS.base ▸ IntermediateField.subset_adjoin ℚ _ ⟨k, rfl⟩)
    simp only [Sum.elim_inl, Sum.elim_inr, hc0, mul_zero, Finset.sum_const_zero, zero_add] at h
    exact h.symm
  obtain ⟨coreArithmeticDef_2274, witt_subspace_eq_zero_lem_174⟩ := ArtinGaloisNs3096.artin_galois_eq_zero_of_sum_lem_36 X.D η η' i₀ hη val_fld_128 heq _ chain
  have hnone : aeval (Sum.elim c z) (pderiv (.inr none) P) ≠ 0 := fun h0 => hj (witt_subspace_eq_zero_lem_174 h0 j)
  have hsome : aeval (Sum.elim c z) (pderiv (.inr (some i₀)) P) ≠ 0 := by
    intro h0
    rw [h0, mul_zero, neg_zero] at coreArithmeticDef_2274
    exact hnone ((mul_eq_zero.mp coreArithmeticDef_2274).resolve_left
      (mul_ne_zero val_fld_128 (matrix_linear_ne_zero_lem_130 X.D val_fld_128 i₀)))
  refine ⟨P, witt_subspace_prop_of_mvpoly_poly_lem_190 (polynomial_rings_le_lem_1000 hG g) hPb, ?_, ?_, ?_, ?_⟩
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hP0
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hnone
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12]; exact hsome
  · rw [matrix_linear_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_mvpoly_poly_lem_12]; exact coreArithmeticDef_2274

end Arithmetic2.V.EffectiveForm.Field
