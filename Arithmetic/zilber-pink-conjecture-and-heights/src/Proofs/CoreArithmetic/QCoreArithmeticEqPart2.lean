import Proofs.CoreArithmetic.CCoreArithmetic2816
import Proofs.CoreArithmetic.QMeasurable6

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.MatrixLinearNs1772.Q
open Matrix Complex Filter Topology PureShimura.CoreArithmeticNs3740
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 tensorKronecker matrixMatrixDef_4 IsDiffAbsExistsPred)
open PureShimura.CombinatoricsGraphNs1064.P (core_arithmetic_eq_lem_24950 polynomial_rings_mem_lem_578 schemesCurvesDef_654 matrix_eq_lem_372 det_norm_ne_zero_lem mvpoly_poly_coeff_le_lem_62 matrix_linear_le_lem_14)
open Z.CoreArithmeticNs3500 (polynomial_rings_eq_lem_90)
theorem core_arithmetic_eq_lem_23496 {n c : ℕ} (a : PureShimuraBounds.PolynomialRingsNs78.C.coreArithmeticDef_1286 n c) : PureShimuraBounds.ArtinGaloisNs2270.IsMvpolyPolyCardExistsPred10 (fun h : IsMatrixLinearPropPred94 CoreArithmeticNs1994 => h n) c := ⟨a.1, fun D l ι q δ R k s x hx d0 d1 abelianHeightsDef_526 IsNormNormLePred sep log_eventually_lem_8 => by
  classical
  rw [← Finset.sum_image (f := fun y => √(rho D x y ^ k)) fun i _ j _ e => by_contra fun n =>
    d0.not_ge (((sep i).2 j n).trans_eq (by rw [e, matrix_linear_eq_zero_lem_1612]))]
  refine a.2 D l δ R k _ x hx d0 d1 abelianHeightsDef_526 IsNormNormLePred fun y m => ?_
  obtain ⟨i, polynomial_rings_eq_lem, rfl⟩ := Finset.mem_image.1 m
  exact ⟨(sep i).1, log_eventually_lem_8 i polynomial_rings_eq_lem, fun y' m' n => let ⟨j, _, e⟩ := Finset.mem_image.1 m'
    e ▸ (sep i).2 j fun z => n (z ▸ e)⟩⟩
end PureShimura.MatrixLinearNs1772.Q
namespace PureShimura.MatrixLinearNs1772.Q
open Matrix Complex Filter Topology Asymptotics Metric PureShimura.CoreArithmeticNs3740
open PolynomialRingsNs1684 (CoreArithmeticNs28)
open W (deriv_eq_zero_lem)
open PureShimura.CombinatoricsGraphNs1064 (IsAbsPropPred2 tensorKronecker matrixMatrixDef_4 IsDiffAbsExistsPred)
open PureShimura.CombinatoricsGraphNs1064.P (CoreArithmeticNs3660 core_arithmetic_eq_lem_24950 core_arithmetic_eq_lem_248 polynomial_rings_mem_lem_578 det_norm_ne_zero_lem mvpoly_poly_coeff_le_lem_62 cont_deriv_eq_lem_2)
open Z.CoreArithmeticNs3500 (polynomial_rings_eq_lem_90)
attribute [local irreducible] rho derivDef_10 CombinatoricsGraphNs1064.matrixMatrixDef_4 PolynomialRingsNs280.detDef_26
theorem core_arithmetic_exists_lem_1050 {submoduleAbsDef_18 : ℕ} (abs_lt_lem_418 : PureShimuraBounds.ContainsSpecialLinear submoduleAbsDef_18) (cn : IsDiffAbsExistsPred) (norm_le_lem_256 : ArtinGaloisStruct496) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) {n c₀ c₁ c₂ : ℕ} (_ : c₀ ≤ submoduleAbsDef_18) (_ : c₁ ≤ submoduleAbsDef_18) (_ : c₂ ≤ submoduleAbsDef_18)
    (nu : PureShimuraBounds.PolynomialRingsNs78.C.coreArithmeticDef_2652 n c₀) (artin_galois_eq_lem_5994 : PureShimuraBounds.PolynomialRingsNs78.C.coreArithmeticDef_1670 n c₁) (ta : PureShimuraBounds.PolynomialRingsNs78.C.coreArithmeticDef_1286 n c₂) : ∃ c ≤ PureShimuraBounds.A 12 submoduleAbsDef_18, PureShimuraBounds.PolynomialRingsNs78.C.coreArithmeticDef_1756 n c := by
  classical
  obtain ⟨p0, nu⟩ := nu
  obtain ⟨p1, artin_galois_eq_lem_5994⟩ := artin_galois_eq_lem_5994
  obtain ⟨p2, ta⟩ := core_arithmetic_eq_lem_23496 ta
  obtain ⟨H, hH⟩ : ∃ H : ℕ, H = 2 ^ c₀ * (c₂ * 2 ^ c₂) := ⟨_, rfl⟩
  refine ⟨4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2 + 2, by subst hH; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun D Γ M Z Ξ l lv log_eventually_lem_8 j k hk => ?_⟩
  have N : MatrixLinearNs1586 c₀ D := fun x a y b => let ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, u4, _⟩ := nu D l x a y b
    ⟨u1, core_arithmetic_eq_lem_20322, wittMvpolyPolyDef_84, ((norm_le_lem_256 D y b).2.2.1 x a).2.2.1, u4⟩
  have mvpolyPolyProdDef_8 := fun y : Ξ => (log_eventually_lem_8 y y.2).1
  have : ∀ y : Ξ, ∃ β χ, CoreArithmeticNs3740.CoreArithmeticNs812 c₁ D 1 y.1 (d := deriv_eq_zero_lem D) β χ := fun y => by
    obtain ⟨d, -, e, h⟩ := artin_galois_eq_lem_5994 D l 1 y ⟨⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩, mul_one _, one_mulVec _, mvpolyPolyProdDef_8 y⟩
    obtain rfl := e rfl
    exact h
  choose β χ ch using this
  obtain ⟨m, g, m0, m1, hg⟩ := measurableDef_6 j
  have linear_recurrence_eq_lem_476 : (4 * (256 * H ^ 3 * c₂ * c₁) + c₀ * c₂ * 2) * ((Z + 2) ^ 2 * (j + 1)) ≤ k := by
    rw [pow_add, mul_assoc] at hk
    exact (Nat.mul_le_mul_right _ (Nat.lt_pow_self (by omega)).le).trans hk
  have linear_recurrence_eq_lem_486 : c₀ * c₂ * 2 ≤ k := (le_add_self.trans (Nat.le_mul_of_pos_right _ (by positivity))).trans linear_recurrence_eq_lem_476
  have linear_recurrence_eq_lem_500 : 256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) ≤ k / 4 := (Nat.le_div_iff_mul_le four_pos).2
    (le_trans (le_of_eq_of_le (by ring) (Nat.mul_le_mul_right _ le_self_add)) linear_recurrence_eq_lem_476)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.2 (lt_of_lt_of_le (by positivity) linear_recurrence_eq_lem_486)
  have c1 : (1 : ℝ) ≤ c₁ := Nat.one_le_cast.2 p1
  have log_sum_prod_exists_lem : (1 : ℝ) ≤ m := Nat.one_le_cast.2 m0
  have A1 := one_le_pow₀ (n := c₀) (one_le_two (α := ℝ))
  have WittSubspaceNs1172 := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.2 p2) (one_le_pow₀ (n := c₂) (one_le_two (α := ℝ)))
  replace hH : (H : ℝ) = 2 ^ c₀ * (c₂ * 2 ^ c₂) := by exact_mod_cast hH
  have CoreArithmeticNs3124 : (0 : ℝ) ≤ Z := Z.cast_nonneg
  obtain ⟨ε, ε0, h_eq_hyp_9224⟩ : ∃ ε : ℝ, 0 < ε ∧ 4 * H * (Z + 2) * ε = 1 := ⟨_, by rw [hH]; positivity, mul_inv_cancel₀ (by rw [hH]; positivity)⟩
  have h1 : H * ε * (Z + 2) = 1 / 4 := by linarith
  have h2 : 2 ^ c₀ * ε ≤ H * ε := mul_le_mul_of_nonneg_right (hH ▸ le_mul_of_one_le_right (by positivity) WittSubspaceNs1172) ε0.le
  have h3 := le_mul_of_one_le_left ε0.le A1
  have h4 : H * ε ≤ 1 / 8 := by nlinarith
  let a : (Fin (deriv_eq_zero_lem D) → Fin j) → Fin (deriv_eq_zero_lem D) → ℂ := fun I l => (ε / (2 * m) : ℝ) • g (I l)
  have a1 : ∀ I, ‖a I‖ ≤ ε := fun I => (pi_norm_le_iff_of_nonneg ε0.le).2 fun l => (norm_smul _ _).trans_le (by
    rw [Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (hg _).1 ε0.le)
  have a2 := fun I => mem_ball_zero_iff.2 ((a1 I).trans_lt (show ε < 1 by linarith))
  have mvpolyPolyIdealDef_20 := fun y I => ((ch y).pt _ (a2 I)).1.1
  have dl : ∀ y I, derivDef_10 D y.1 (χ y (a I)) ≤ ε ^ 2 := fun y I => le_trans (by simpa only [(ch y).combinatorics_graph_eq_lem_462.1, zero_sub, norm_neg] using
        (((ch y).pt 0 (mem_ball_self one_pos)).2.2 _ (a2 I)).2) (pow_le_pow_left₀ (norm_nonneg _) (a1 I) 2)
  have d1 : (ε / (2 * m)) ^ 2 / c₁ ≤ ε ^ 2 := (div_le_self (by positivity) c1).trans
    (pow_le_pow_left₀ (by positivity) (div_le_self ε0.le (by linarith)) 2)
  have e1 : ε ^ 2 ≤ 1 := pow_le_one₀ ε0.le (by linarith)
  let e := (Fintype.equivFinOfCardEq (α := Ξ × (Fin (deriv_eq_zero_lem D) → Fin j)) (n := Ξ.card * j ^ matrixLinearDef_510 D.L D.y₀) (by simp)).symm
  obtain ⟨f, polynomial_rings_iff_lem_218, hf⟩ := prod_eq_lem_8 cn norm_le_lem_256 matrix_linear_le_lem_368 N p0 (ta D l) p2 lv.2.2.2 (P := fun i => χ (e i).1 (a (e i).2)) (fun _ => mvpolyPolyIdealDef_20 _ _)
    (by positivity) (d1.trans e1) (fun i i' γ q l => by
      rw [← e.injective.eq_iff]
      generalize e i = u at l ⊢
      generalize e i' = u' at l ⊢
      obtain ⟨⟨y, I⟩, y', I'⟩ := u, u'
      have artinGaloisDef_260 := polynomial_rings_eq_lem_90 (lv.2.2.2 q)
      have t1 := N.artin_galois_mem_lem_968 (z := arithmeticAction γ y') (mvpolyPolyProdDef_8 y) (mvpolyPolyIdealDef_20 y I) ((dl y I).trans e1)
      have t2 := N.artin_galois_mem_lem_968 (z := arithmeticAction γ y') (mvpolyPolyIdealDef_20 y I) (polynomial_rings_mem_lem_578 artinGaloisDef_260 (mvpolyPolyIdealDef_20 y' I')) (l.le.trans (d1.trans e1))
      rw [core_arithmetic_mem_lem_396 cn artinGaloisDef_260, (N _ (mvpolyPolyProdDef_8 y') _ (mvpolyPolyIdealDef_20 y' I')).2.2.2.1] at t2
      obtain ⟨rfl, z⟩ := (log_eventually_lem_8 y y.2).2 y' y'.2 γ q (lt_of_le_of_lt (mul_le_mul_of_nonneg_left (matrix_linear_le_lem_2372.symm.trans_le <| show _ ≤ 10 * (H * ε) ^ 2 from
        calc _ ≤ 2 * (1 * 1 * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (1 * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := t1.trans (by
              simp only [one_mul]
              gcongr
              exacts [dl y I, t2.trans (by gcongr; exacts [l.le.trans d1, dl y' I'])])
          _ ≤ 2 * (2 ^ c₀ * 2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * (2 * (2 ^ c₀ * ε ^ 2) + 2 * (2 ^ c₀ * ε ^ 2))) := by gcongr
          _ = 10 * (2 ^ c₀ * ε) ^ 2 := by ring
          _ ≤ _ := by gcongr) CoreArithmeticNs3124) (by nlinarith [mul_le_mul h4 (show H * ε * Z ≤ 1 / 4 by linarith) (by positivity) (by norm_num)]))
      obtain rfl := Subtype.ext z
      refine ⟨Prod.ext rfl (funext fun r => by_contra fun n => l.not_ge ?_), rfl⟩
      rw [core_arithmetic_eq_lem_248, div_le_iff₀' (by positivity)]
      refine le_trans (pow_le_pow_left₀ (by positivity) (le_trans ?_ (norm_le_pi_norm _ r)) 2) (((ch y').pt _ (a2 I)).2.2 _ (a2 I')).1
      rw [Pi.sub_apply, ← smul_sub, norm_smul, Real.norm_of_nonneg (by positivity)]
      exact le_mul_of_one_le_right (by positivity) ((hg _).2 _ n)) linear_recurrence_eq_lem_486 (by
      have u1 : (m : ℝ) ^ 2 ≤ 2 * (j + 1) := by exact_mod_cast m1
      have core_arithmetic_eq_lem_20322 : c₂ * 2 ^ c₂ ≤ (H : ℝ) := hH ▸ le_mul_of_one_le_left (by positivity) A1
      rw [div_pow, div_div, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      calc _ = 8 * (c₂ * 2 ^ c₂) * c₂ * c₁ * m ^ 2 * (1 : ℝ) ^ 2 := by ring
        _ ≤ 8 * H * c₂ * c₁ * (2 * (j + 1)) * (4 * H * (Z + 2) * ε) ^ 2 := by rw [h_eq_hyp_9224]; gcongr
        _ = (256 * H ^ 3 * c₂ * c₁ * ((Z + 2) ^ 2 * (j + 1)) : ℕ) * ε ^ 2 := by push_cast; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.2 linear_recurrence_eq_lem_500) (by positivity))
  refine ⟨f, polynomial_rings_iff_lem_218, fun b o => norm_le_zero_iff.1 ?_⟩
  have := (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ ‖b‖ * (1 / 8) + ‖b‖ / 2)).2 fun i => ((hf b).2 i).trans (add_le_add
    ((derivDef_12 cn norm_le_lem_256 matrix_linear_le_lem_368 N (mvpolyPolyProdDef_8 _) (ch _) (CombinatoricsGraphNs1064.P.artin_galois_lt_of_sum_lem _ fun i => (CoreArithmeticNs3660 D).smul_mem (polynomial_rings_iff_lem_218 i).1 (b i)) (hf b).1 (o _ (e i).1.2)
      (mem_ball_zero_iff.1 (a2 _))).trans ((mul_assoc _ _ _).trans_le (mul_le_mul_of_nonneg_left (le_trans ?_ h4)
        (norm_nonneg _)))) le_rfl)
  · linarith [norm_nonneg b]
  have u := mul_le_mul_of_nonneg_left (a1 (e i).2) (zero_le_one.trans A1)
  exact (mul_le_mul_of_nonneg_left ((pow_le_of_le_one (by positivity) (by linarith) k.succ_ne_zero).trans u)
    (by positivity)).trans_eq (by rw [hH]; ring)
end PureShimura.MatrixLinearNs1772.Q
