import Proofs.MatrixLinear.PolynomialRingsNs340MatrixLinearLe
import Proofs.CoreArithmetic.MatrixLinearNs1664CoreArithmetic2322

noncomputable section
namespace ExplicitBounds.PolynomialRingsNs340
open PlacedTensorLiouville Arithmetic2 Arithmetic2.E MvPolynomial

private theorem card_le_lem_770 {ι κ φ : Type} [Fintype ι] [Fintype κ] [Fintype φ] {s a k : ℕ}
    (hι : Fintype.card ι ≤ a) (hκ : Fintype.card κ ≤ a) (hφ : Fintype.card φ ≤ a) (ha : 0 < a)
    (hak : a ≤ k) (hs : s ≤ k) :
    Fintype.card (PolynomialRingsStruct210 ι φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card (PolynomialRingsStruct410 κ φ s) ≤ (4 * s + 2) * a ∧
      Fintype.card φ ≤ (4 * s + 2) * a ∧ (4 * s + 2) * a ≤ polynomialRingsDef_1110 k := by
  have hk : 1 ≤ k := ha.trans_le hak
  have h_eq_hyp_7938 : k * k ≤ k ^ 8 := (sq k).symm.trans_le (Nat.pow_le_pow_right hk (by norm_num))
  have h_le_hyp_916 : k ≤ k * k := Nat.le_mul_self k
  have h_card_le_hyp_416 : s * Fintype.card φ ≤ s * a := Nat.mul_le_mul_left s hφ
  have hsa : s * a ≤ k * k := Nat.mul_le_mul hs hak
  have e : (4 * s + 2) * a = 4 * (s * a) + 2 * a := by ring
  simp only [polynomialRingsDef_1110, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit, e]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

theorem polynomial_rings_prop_of_card_lem_2 (ι κ φ : Type) [Fintype ι] [Fintype κ] [Fintype φ] (n s k J₀ Q : ℕ)
    (hι : Fintype.card ι ≤ k) (hκ : Fintype.card κ ≤ k) (hφ : Fintype.card φ ≤ k) (hn : 0 < n)
    (hnk : n ≤ k) (hs : s ≤ k)
    (hF : IsPrimeCoprimeSumExistsPred (PolynomialRingsStruct210 ι φ s) (PolynomialRingsStruct410 κ φ s) φ n s (polynomialRingsDef_1110 k) J₀ Q) :
    PolynomialRingsNs32 ι κ φ n s k (max J₀ ((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2)) (Q + 1) := by
  intro J z ρ u g τ γ M matrix_eq_zero_lem_168 hz hρ hu hM h_matrix_hyp_10
  obtain ⟨-, -, -, -, -, h_le_hyp_916, hk⟩ := card_le_lem_1114 hι hκ hφ hn hnk hs
  have hC : ConstantTuple.IsMvpolyPolyPropPred182 s k (Q + 1) J z ρ u g τ γ := ⟨hz, hρ, hu⟩
  have hJ' : (((10 ^ 4 * k ^ 8 * (Q + 1)) ^ 2 : ℕ) : ℝ) ≤ J :=
    (Nat.cast_le.2 (le_max_right J₀ _)).trans matrix_eq_zero_lem_168
  have h_lt_hyp_600 : 0 < J := (Nat.cast_pos.2 (by positivity)).trans_le hJ'
  have h_lt_hyp_1466 : (J₀ : ℝ) ≤ polynomialRingsDef_464 k * J := by
    have h : (1 : ℝ) ≤ polynomialRingsDef_464 k := by unfold polynomialRingsDef_464; exact_mod_cast (by omega)
    exact ((Nat.cast_le.2 (le_max_left J₀ _)).trans matrix_eq_zero_lem_168).trans (le_mul_of_one_le_left h_lt_hyp_600.le h)
  obtain ⟨hτ', matrix_linear_eq_lem_8968, prop_fld_1538, h_step_hyp_8770⟩ := polynomial_rings_le_of_mvpoly_poly_lem_102 hι hκ hφ hn hnk hs h_lt_hyp_600 hC hM h_matrix_hyp_10
  obtain ⟨q, hq, h_dvd_hyp_212, norm_le_lem_540, core_arithmetic_eq_lem_7230⟩ := hF (polynomialRingsDef_464 k * J) (IsMvpolyPolyLtPred26 s)
    (fun j f => eval z (u j f)) g (mvpolyPolyDef_734 n k τ u) (polynomialRingsDef_254 k γ) (prodMvpolyPolyDef s z u M)
    h_lt_hyp_1466 hτ' matrix_linear_eq_lem_8968 prop_fld_1538 h_step_hyp_8770
  obtain ⟨p, hp, h_step_hyp_3920, hkp, h_step_hyp_14332⟩ := core_arithmetic_eq_lem_7230 (absMvpolyPolyDef_6 n k q J z u)
    (mvpolyPolyDef_1046 n k q J τ z u) (mvpolyPolyAbsDef_20 n k τ ρ u)
    (fun l => polynomial_rings_prop_of_mvpoly_poly_lem_210 hι hκ hφ hn hnk hs hJ' le_rfl hC hq norm_le_lem_540 l)
    (fun i => polynomial_rings_prop_of_mvpoly_poly_lem_236 hι hκ hφ hn hnk hs hJ' le_rfl hC hq norm_le_lem_540 i)
    (fun j hj f => polynomial_rings_eq_of_mvpoly_poly_lem_198 z u hj f)
  refine ⟨p, hp, fun hd => h_step_hyp_3920 (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _),
    h_le_hyp_916.trans hkp, ?_⟩
  exact matrix_linear_prop_of_mvpoly_poly_lem_402 hι hκ hφ hn hnk hs h_lt_hyp_600 hC p (fun h => h_step_hyp_3920 (dvd_mul_of_dvd_left h _))
    h_step_hyp_14332

theorem polynomial_rings_eq_lem_1614 : MatrixLinearNs1664.IsCoreArithmeticEqPred642 := by
  intro B hF ι κ φ _ _ _ n s a k hι hκ hφ ha hak hn hnk hs
  obtain ⟨hι', hκ', hφ', h_le_hyp_10006⟩ := card_le_lem_770 (κ := κ) hι hκ hφ ha hak hs
  obtain ⟨-, -, -, hn', hs', -, hk⟩ :=
    card_le_lem_1114 (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
  have h : B ((4 * s + 2) * a) s n (polynomialRingsDef_1110 k) + 1 ≤
      (10 ^ 4 * k ^ 8 * (B ((4 * s + 2) * a) s n (polynomialRingsDef_1110 k) + 1)) ^ 2 :=
    (Nat.le_mul_of_pos_left _ (by positivity)).trans (Nat.le_self_pow two_ne_zero _)
  exact (polynomial_rings_prop_of_card_lem_2 ι κ φ n s k _ _ (hι.trans hak) (hκ.trans hak) (hφ.trans hak) hn hnk hs
    (hF _ _ φ n s _ _ hι' hκ' hφ' (Nat.mul_pos (by omega) ha) h_le_hyp_10006 hn hn' hs')).mono
    (max_le ((Nat.le_succ _).trans h) le_rfl) h

end ExplicitBounds.PolynomialRingsNs340
