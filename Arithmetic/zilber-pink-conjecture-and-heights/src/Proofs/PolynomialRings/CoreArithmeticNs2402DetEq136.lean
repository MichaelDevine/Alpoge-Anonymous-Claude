import Proofs.PolynomialRings.KArtinGaloisNs2186
import Proofs.PolynomialRings.PolynomialRingsNs274PolynomialRingsLe
import Proofs.MatrixLinear.CoreArithmeticNs2402LtMatrix

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.K.CoreArithmeticNs2402
open Matrix MvPolynomial PolynomialRingsNs274

variable {N : ℕ} {a ι : Type} [Fintype ι] {V : ValuationSubring ℂ}
theorem det_eq_lem_136 [DecidableEq ι] (t : 2 ≤ N) (c : Fintype.card ι ≤ N) {M : Matrix ι ι ℂ} (h : ∀ i j, PolynomialRingsNs410 N (M i j)) : PolynomialRingsNs410 (tensorPower^[12] N) M.det := by
  rw [det_apply', Function.iterate_add_apply tensorPower 4 8]
  refine card_sum_prod_le_lem_10 ?_ fun σ _ => ?_
  · rw [Finset.card_univ, Fintype.card_perm]
    exact (Nat.factorial_le (c.trans (Nat.le_add_right N 2))).trans ((Nat.factorial_le_pow _).trans (polynomial_rings_le_lem_1484 (by norm_num : 1 ≤ 8) N))
  · have := t.trans (polynomial_rings_le_lem_384 4 N)
    rw [Function.iterate_add_apply tensorPower 4 4]
    exact card_sum_le_lem_134 (polynomial_rings_le_of_abs_lem_8 (by rw [Int.abs_eq_natAbs, Int.units_natAbs]; omega) (by omega)) (prod_le_of_card_lem_2 c fun i _ => h _ i) this
theorem small (norm_le_lem_130 : IsNormAbsNeZeroPred) (t : 2 ≤ N) (c : Fintype.card ι ≤ N) {T : Matrix a ι ℂ} (h : ∀ i j, PolynomialRingsNs410 N (T i j))
    (hV : ∀ z, PolynomialRingsNs410 (tensorPower^[20] N) z → z ∈ V) (v : ι → ℂ) (l : ∀ i, V.valuation ((T *ᵥ v) i) < 1) :
    ∃ w, T *ᵥ w = T *ᵥ v ∧ ∀ j, V.valuation (w j) < 1 := by
  obtain ⟨κ, _, _, f, k, e⟩ := matrixMatrixDef_4 T
  have s : ∀ i j, PolynomialRingsNs410 N ((T.submatrix f id)ᴴ i j) := fun i j => (norm_le_lem_130 N _ (h (f j) i)).2.2.2.1 starRingAut
  have g : ∀ i j, PolynomialRingsNs410 (tensorPower^[8] N) ((T.submatrix f id * (T.submatrix f id)ᴴ) i j) := fun i j => by
    rw [Function.iterate_add_apply tensorPower 4 4]
    exact card_sum_prod_le_lem_10 (c.trans (polynomial_rings_le_lem_384 4 N)) fun x _ => card_sum_le_lem_134 (h (f i) x) (s x j) t
  refine ⟨_, (mulVec_mulVec _ _ _).trans (congrArg (· *ᵥ v) e), ?_⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  refine val_lt_of_matrix_lem (fun i j => hV _ (polynomial_rings_le_lem_1476 (s i j) (polynomial_rings_le_lem_384 20 N))) (val_lt_of_matrix_lem (fun i j => ?_) fun i => l (f i))
  generalize T.submatrix f id * (T.submatrix f id)ᴴ = G at g
  have t' := t.trans (polynomial_rings_le_lem_384 8 N)
  have d := fun {M : Matrix κ κ ℂ} => det_eq_lem_136 t' (k.trans (c.trans (polynomial_rings_le_lem_384 8 N))) (M := M)
  rw [Function.iterate_add_apply tensorPower 12 8] at hV
  rw [inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, adjugate_apply]
  refine mul_mem (hV _ (poly_coeff_nat_deg_ne_zero_lem (d g))) (hV _ (d fun x y => ?_))
  rw [updateRow_apply, Pi.single_apply]
  split_ifs
  exacts [by simpa using polynomial_rings_le_of_abs_lem_8 (K := ℂ) (c := 1) (by rw [abs_one]; omega) (one_le_two.trans t'), polynomial_rings_le_lem_102 (one_le_two.trans t'), g x y]
theorem flat (he : IsMvpolyPolySubmoduleExistsPred20) (norm_le_lem_130 : IsNormAbsNeZeroPred) : MvpolyPolyMatrixStruct24 := fun σ μ ν _ _ R M g c c' h p pp l V core_arithmetic_eq_lem_15176 => by
  have g' : 65536 ≤ R := g
  have d1 : R + 1 < A 1 (R + 1) := lt_ack_right 6 _
  have d2 : tensorPower^[20] (tensorPower (A 1 (R + 1))) ≤ A 3 R := (mvpoly_poly_le_lem_174 (k := 21) (R := A 1 (R + 1)) (le_trans (by omega) d1.le)).trans
    (ack_mono_right 6 (ack_mono_right 6 (lt_ack_right 6 R)))
  have hV : ∀ z, PolynomialRingsNs410 (tensorPower^[20] (tensorPower (A 1 (R + 1)))) z → z ∈ V := fun z a => (norm_le_lem_130 _ z a).2.2.2.2.2.1 p pp (d2.trans_lt l) V core_arithmetic_eq_lem_15176
  replace he := fun N d => (he (IsLocalRing.ResidueField V) (Option σ) μ ν (R + 1) N (g'.trans R.le_succ)
    (by rw [Fintype.card_option]; omega) (by omega) d).1
  generalize A 1 (R + 1) = D at d1 hV he
  have r : R ≤ tensorPower D := le_trans (by omega) (polynomial_rings_le_lem_384 1 D)
  refine core_arithmetic_eq_zero_lem_1012 (P := PolynomialRingsNs410 R) (polynomial_rings_le_lem_102 (by omega)) h fun N hN => lift (fun i j => ⟨(hN i j).1, fun m =>
    hV _ (polynomial_rings_le_lem_1476 ((hN i j).2 m) (r.trans (polynomial_rings_le_lem_384 20 _)))⟩) (fun N d => he N fun i j => (d i j).trans R.le_succ) fun v v1 v2 => ?_
  obtain ⟨s, s1, s2⟩ := box (K := ℂ) (Option σ) D
  obtain ⟨v, rfl⟩ := mvpoly_poly_card_exists_lem_12 fun j => s2 _ (v1 j)
  obtain ⟨w, abelianHeightsDef_260, complexAnalyticDef_38⟩ := small norm_le_lem_130 (T := polynomial_rings_eq_lem_48 N s) (by omega) (by
    rw [Fintype.card_prod, Fintype.card_coe, tensorPower, pow_succ' _ (D + 1)]
    rw [Fintype.card_option] at s1
    exact Nat.mul_le_mul (by omega) (s1.trans ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega)))))
    (fun i j => polynomial_rings_le_lem_1476 (by
      classical
      rw [polynomial_rings_eq_lem_48, of_apply, coeff_mul_monomial', mul_one]
      split_ifs
      exacts [(hN _ _).2 _, polynomial_rings_le_lem_102 (by omega)]) r) hV v fun i => coeff_iff_lem_34 v i ▸ v2 _ _
  exact ⟨_, mvpoly_poly_coeff_iff_lem_2.1 abelianHeightsDef_260, (mvpoly_poly_coeff_iff_lem_20 (P := (V.valuation · < 1)) (by simp)).2 complexAnalyticDef_38⟩

end PureShimuraBounds.K.CoreArithmeticNs2402
