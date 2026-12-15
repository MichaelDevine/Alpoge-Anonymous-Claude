import Proofs.CoreArithmetic.PolynomialRingsNs78CoreArithmeticExistsPart2
import Proofs.ArtinGalois.RPolynomialRingsEq

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PureShimura.PolynomialRingsNs606.R
open Matrix Module NumberField PureShimura.L PureShimura.MatrixLinearNs806 PureShimura.E MatrixLinearNs2372.CurveReduction
open PolynomialRingsNs1684 (ArtinGaloisNs2550 ConvexMeasureSitesNs CoreArithmeticNs24)
open scoped IntermediateField
theorem _root_.PureShimuraBounds.PolynomialRingsNs78.core_arithmetic_eq_lem_60 (f1 : MatrixLinearNs790.PolynomialRingsNs1186) (lv : F.CanonicalHeights) (val_fld_3436 : F.MatrixLinearNs2856) (val_fld_3346 : F.PolynomialRingsNs1912) (c2 : F.ArtinGaloisNs674) (m0 : MatrixLinearNs14) (matrix_linear_lt_lem_352 : PolynomialRingsNs736) (t1 : IsMatrixLinearEqPred1402) (core_arithmetic_eq_lem_19620 : IsMatrixLinearEqPred1416)
    (MatrixLinearSizeNs : IsMatrixLinearLtPred) (S : WittSubspaceNs1120) : PureShimuraBounds.PolynomialRingsNs78.MatrixLinearNs922 S := by
  rintro D U₀ D' h_step_hyp_51246 submoduleAbsDef_18 n IsSumEqPred54 artinGaloisDef_324 abs_lt_lem_418 matrix_linear_eq_zero_lem_392 iso ⟨c, _, core⟩ ⟨mvpoly_poly_eq_lem_1628, _, core_arithmetic_prop_lem_2490⟩
  haveI : NumberField (⊥ : AlgClosureLoc10) := ⟨⟩
  have : (NumberField.discr (⊥ : AlgClosureLoc10)).natAbs ≤ submoduleAbsDef_18 := by
    rw [discr_eq_discr_of_algEquiv _ (IntermediateField.botEquiv ℚ ℂ), discr_rat]; exact le_trans (by decide) abs_lt_lem_418
  obtain ⟨c₁, _, mvpoly_poly_eq_lem_1986⟩ := PureShimuraBounds.PolynomialRingsNs78.core_arithmetic_exists_lem_1274 (f := fun W => (3 * (W + (NumberField.discr (⊥ : AlgClosureLoc10)).natAbs)) ^ mvpoly_poly_eq_lem_1628) (b := PureShimuraBounds.A 5 submoduleAbsDef_18)
    (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply MatrixLinearNs1606.ArtinGaloisNs42.add | apply MatrixLinearNs1606.ArtinGaloisNs42.mul | apply MatrixLinearNs1606.ArtinGaloisNs42.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  obtain ⟨c₂, _, polynomial_rings_eq_lem_4406⟩ := PureShimuraBounds.PolynomialRingsNs78.core_arithmetic_exists_lem_1274 (f := fun W => (3 * ((W + W ^ c₁ + 2) ^ c + W * W ^ c₁ + W)) ^ mvpoly_poly_eq_lem_1628) (b := PureShimuraBounds.A 20 submoduleAbsDef_18)
    (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply MatrixLinearNs1606.ArtinGaloisNs42.add | apply MatrixLinearNs1606.ArtinGaloisNs42.mul | apply MatrixLinearNs1606.ArtinGaloisNs42.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  obtain ⟨c₃, _, polynomial_rings_eq_lem_3516⟩ := PureShimuraBounds.PolynomialRingsNs78.core_arithmetic_exists_lem_1274 (f := fun W => (W + W ^ c₁ + W ^ c₂ + 2) ^ c + W ^ c₁ * W ^ c₂) (b := PureShimuraBounds.A 30 submoduleAbsDef_18)
    (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply MatrixLinearNs1606.ArtinGaloisNs42.add | apply MatrixLinearNs1606.ArtinGaloisNs42.mul | apply MatrixLinearNs1606.ArtinGaloisNs42.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  obtain ⟨c₄, _, polynomial_rings_exists_lem_690⟩ := PureShimuraBounds.PolynomialRingsNs78.core_arithmetic_exists_lem_1274 (f := fun W => W ^ c₃ * (3 * W ^ c₃ + W) ^ c₃) (b := PureShimuraBounds.A 40 submoduleAbsDef_18)
    (by repeat' first | exact .polynomial_rings_eq_lem_6 | exact .IsAbelianHeightsLePred24 _ | apply MatrixLinearNs1606.ArtinGaloisNs42.add | apply MatrixLinearNs1606.ArtinGaloisNs42.mul | apply MatrixLinearNs1606.ArtinGaloisNs42.pow) (by beta_reduce; exact by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418)
  refine ⟨2 * c₄, by repeat' first | exact PureShimuraBounds.ArtinGaloisNs2270.IsIdealAbsExistsPred ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.up ‹_› | exact PureShimuraBounds.ArtinGaloisNs2270.IsAbelianHeightsLePred24 abs_lt_lem_418 (by decide) | with_reducible first | apply PureShimuraBounds.ArtinGaloisNs2270.ad abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.core_arithmetic_le_lem_90 abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.tensorPower abs_lt_lem_418 | apply PureShimuraBounds.ArtinGaloisNs2270.linear_recurrence_eq_zero_of_submodule_matrix_lem_4 abs_lt_lem_418, fun y hy y' hy' k η U U' t B β e e' ψ core_arithmetic_le_lem_4728 h1 core_arithmetic_le_lem_2850 h2 gp ex deriv_norm_integral_le_lem_2 absDef_436 abs_exists_lem_148 => ?_⟩
  specialize core_arithmetic_prop_lem_2490 y hy y' hy' k η U U' t B β e e' ψ core_arithmetic_le_lem_4728 h1 core_arithmetic_le_lem_2850 h2 gp ex deriv_norm_integral_le_lem_2 absDef_436 abs_exists_lem_148
  have x0 : ∀ W : ℕ, finrank ℚ k + η + B + 2 ≤ W → finrank ℚ k ≤ W ∧ B ≤ W ∧ 2 ≤ W ∧ η ≤ W := fun W w => by
    have := h1.1
    have : (0 : ℝ) ≤ B := B.cast_nonneg
    have : (0 : ℝ) ≤ finrank ℚ k := Nat.cast_nonneg _
    exact ⟨Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith), Nat.cast_le.1 (show (_ : ℝ) ≤ _ by linarith),
      Nat.cast_le.1 (show ((2 : ℕ) : ℝ) ≤ _ by push_cast; linarith), by linarith⟩
  have core_arithmetic_le_lem_5742 : (2 : ℝ) ≤ finrank ℚ k + η + B + 2 := le_add_of_nonneg_left (by have := h1.1; positivity)
  beta_reduce at core_arithmetic_prop_lem_2490 ⊢
  generalize (finrank ℚ k + η + B + 2 : ℝ) = X at core_arithmetic_prop_lem_2490 x0 core_arithmetic_le_lem_5742
  have IsMvpolyPolyCardExistsPred10 : ∀ (d : ℤ) (r W W' a : ℕ), X ≤ W → W ≤ W' → d.natAbs ≤ W' → r ≤ W' →
      (a : ℝ) ≤ (X + Real.log |(d : ℝ)| + Real.log r) ^ mvpoly_poly_eq_lem_1628 → a ≤ (3 * W') ^ mvpoly_poly_eq_lem_1628 := fun d r W W' a abelianHeightsDef_260 complexAnalyticDef_38 complexAnalyticDef_128 complexAnalyticDef_66 h => by
    rw [← Int.cast_abs, ← Nat.cast_natAbs] at h
    rw [← Nat.cast_le (α := ℝ)] at complexAnalyticDef_38 complexAnalyticDef_128 complexAnalyticDef_66 ⊢
    have := Real.log_le_self (Nat.cast_nonneg d.natAbs)
    have := Real.log_le_self (Nat.cast_nonneg r)
    exact h.trans ((pow_le_pow_left₀ (by positivity) (by push_cast; linarith) mvpoly_poly_eq_lem_1628).trans_eq (Nat.cast_pow _ _).symm)
  have fx : ∀ {z} {V : MatrixLinearNs1520 D.n} {σ u}, (∀ a ∈ V, CoreArithmeticNs3214 D z a) → (S.C D).SchemesCurvesNs244 σ z z u → IsMatrixLtPred28 V u := fun h m N p a v i =>
    t1 D _ _ _ _ m a (h _ v) N i p
  have pair : ∀ W r : ℕ, X ≤ W → r ≤ W → 0 < r → 3 ∣ r → ∃ q N, q.Coprime r ∧ N + q ≤ W ^ c₃ ∧ IsMatrixExistsPred156 ψ q N := fun W r abelianHeightsDef_260 complexAnalyticDef_38 abelianHeightsDef_526 matrix_linear_le_lem_238 => by
    obtain ⟨complexAnalyticDef_128, complexAnalyticDef_66, h_le_hyp_11112, mvpolyPolyDef_388⟩ := x0 W abelianHeightsDef_260
    obtain ⟨p, v, E₁, P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := core_arithmetic_prop_lem_2490 ⊥ r (by simp) abelianHeightsDef_526
    replace p2 := (IsMvpolyPolyCardExistsPred10 _ r W _ (p + E₁) abelianHeightsDef_260 le_self_add le_add_self (complexAnalyticDef_38.trans le_self_add) (by exact_mod_cast p2)).trans (mvpoly_poly_eq_lem_1986 W h_le_hyp_11112)
    obtain ⟨K, _, linear_recurrence_eq_lem_486, linear_recurrence_eq_lem_500⟩ := core y y' U U' t W β e e' ψ P ⟨⟨gp.IsSumPrimeExistsPred2.1, gp.IsSumPrimeExistsPred2.2.imp fun _ u => ⟨u.1.trans complexAnalyticDef_66, u.2⟩⟩, gp.core_arithmetic_eq_lem_13896.1,
      fun i => (gp.core_arithmetic_eq_lem_13896.2.1 i).trans (Int.ofNat_le.2 complexAnalyticDef_66), gp.core_arithmetic_eq_lem_13896.2.2⟩ ex (deriv_norm_integral_le_lem_2.imp fun _ u => ⟨u.1.trans complexAnalyticDef_66, u.2⟩) absDef_436
    have c1 := v.hp.1.coprime_iff_not_dvd.2 p1
    obtain ⟨x, 𝔱, δ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -⟩ := core_arithmetic_ne_zero_lem_70 3 ⟨three_pos, dvd_rfl, (c1.coprime_dvd_right matrix_linear_le_lem_238).symm⟩
    have linear_recurrence_eq_lem_320 := (linear_recurrence_eq_lem_500 p E₁ x 𝔱 δ v.hp.1 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 matrix_linear_ne_zero_lem_334).1.trans (Nat.pow_le_pow_left (show _ ≤ W + W ^ c₁ + 2 by omega) c)
    obtain ⟨p', v', E₂, P', matrix_linear_le_lem_512, core_arithmetic_iff_lem_736, matrix_linear_eq_lem_10522⟩ := core_arithmetic_prop_lem_2490 K (r * p) (linear_recurrence_eq_lem_486.trans n.le_succ) (Nat.mul_pos abelianHeightsDef_526 v.hp.1.pos)
    replace core_arithmetic_iff_lem_736 := (IsMvpolyPolyCardExistsPred10 _ _ W _ (p' + E₂) abelianHeightsDef_260 le_add_self (linear_recurrence_eq_lem_320.trans (le_self_add.trans le_self_add)) ((Nat.mul_le_mul complexAnalyticDef_38
      (le_self_add.trans p2)).trans (le_add_self.trans le_self_add)) (by exact_mod_cast core_arithmetic_iff_lem_736)).trans (polynomial_rings_eq_lem_4406 W h_le_hyp_11112)
    have matrix_linear_eq_lem_12938 := c1.mul_left (v'.hp.1.coprime_iff_not_dvd.2 matrix_linear_le_lem_512).coprime_mul_right_right
    have ne : p ≠ p' := fun e => matrix_linear_le_lem_512 (e ▸ dvd_mul_left p r)
    have matrixLinearDef_216 := isLeast_csInf (s := {N | IsMatrixExistsPred156 ψ (p * p') N}) (matrix_linear_exists_of_matrix_lem_32 val_fld_3346 gp.IsSumPrimeExistsPred2.1.1 ex.1 absDef_436 _)
    generalize sInf {N | IsMatrixExistsPred156 ψ (p * p') N} = N at matrixLinearDef_216
    obtain ⟨M₀, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812⟩ := coprime_prod_exists_lem (matrix_linear_eq_lem_12938.coprime_dvd_right matrix_linear_le_lem_238) (N ^ c)
    obtain ⟨x, 𝔱, δ, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, -, core_arithmetic_exists_lem_1208, -⟩ := core_arithmetic_ne_zero_lem_70 M₀ ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914.coprime_mul_right_right⟩
    obtain ⟨x', val_fld_846, δ', -, polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902, h_le_hyp_9824, -, core_arithmetic_exists_lem_160⟩ := matrix_linear_eq_lem_10522 M₀ ⟨m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914.coprime_mul_left_right⟩
    replace core_arithmetic_exists_lem_182 := core_arithmetic_exists_lem_182.le (E' := E₁ + E₂) le_self_add
    replace polynomial_rings_eq_lem_2634 := polynomial_rings_eq_lem_2634.le (E' := E₁ + E₂) le_add_self
    refine ⟨p * p', N, matrix_linear_eq_lem_12938, le_trans (Nat.add_le_add ?_ (Nat.mul_le_mul (le_self_add.trans p2) (le_self_add.trans core_arithmetic_iff_lem_736))) (polynomial_rings_eq_lem_3516 W h_le_hyp_11112), matrixLinearDef_216.1⟩
    obtain h | ⟨D₁, Γ, M, A, 𝒢, Y, d, R, g1, g2, coreArithmeticDef_2204, artin_galois_eq_lem_10278, artin_galois_eq_lem_1364, artin_galois_eq_lem_4184, matrix_linear_eq_lem_266, matrix_linear_eq_lem_11610, finrank_eq_lem_10⟩ := (linear_recurrence_eq_lem_500 p _ x 𝔱 δ v.hp.1 witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182
      (matrix_linear_ne_zero_lem_334.imp fun _ u => ⟨u.1.trans le_self_add, u.2⟩)).2 p' x' val_fld_846 δ' N v'.hp.1 ne (matrix_linear_eq_lem_12938.coprime_dvd_right matrix_linear_le_lem_238) polynomial_rings_eq_lem_2634
        (core_arithmetic_eq_lem_8902.imp fun _ u => ⟨u.1.trans le_add_self, u.2⟩) h_le_hyp_9824 matrixLinearDef_216
    · exact h.trans (Nat.pow_le_pow_left (by omega) c)
    have core_arithmetic_le_lem_1694 : ∀ a i, a ≤ Y ^ i → i ≤ 2 * artinGaloisDef_324 + 4 → (a : ℝ) ≤ Y ^ (2 * artinGaloisDef_324 + 4) := fun a i u w => by
      exact_mod_cast u.trans (Nat.pow_le_pow_right (by omega) w)
    have sp : ∀ {x h_step_hyp_8978 δ}, WittSubspaceNs24 D y U t (E₁ + E₂) x h_step_hyp_8978 δ → h_step_hyp_8978 = 𝔱 ∨ h_step_hyp_8978 = val_fld_846 → ∃ k' : AlgClosureLoc10, FiniteDimensional ℚ k' ∧
        finrank ℚ k' ≤ Y ^ (artinGaloisDef_324 + 1) ∧ ∀ k'' : AlgClosureLoc10, FiniteDimensional ℚ k'' → k' ≤ k'' → (finrank ℚ k'' : ℝ) ≤ Y ^ (2 * artinGaloisDef_324 + 4) →
          MatrixLinearNs2362 S M 𝒢 k'' (Y ^ (2 * artinGaloisDef_324 + 4)) x := fun T o => by
      obtain ⟨N', n1, polynomial_rings_not_lem_24⟩ := T.reg.2.1
      obtain ⟨k₁, a1, a2, a3⟩ := iso _ _ N' T.reg.1 polynomial_rings_not_lem_24 T.tor.1.1 (T.prime_spectrum_ideal_norm_ideal_le_lem_2 val_fld_3436)
      have polynomial_rings_le_lem_1128 := Nat.pow_le_pow_left (show N' + 2 ≤ Y by omega) artinGaloisDef_324
      obtain ⟨k', polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := convexMeasureDef_606 S f1 lv c2 m0 matrix_linear_lt_lem_352 MatrixLinearSizeNs a1 a3 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => finrank_eq_lem_10 _ ρ (fun _ _ => 0) r
        (o.elim (fun e => .inl fun g => e ▸ fx (artin_galois_iff_lem_122 T.tor.2.1 T.tor.1.2.2) (m g))
          fun e => .inr (.inl fun g => e ▸ fx (artin_galois_iff_lem_122 T.tor.2.1 T.tor.1.2.2) (m g)))
      exact ⟨k', polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148.trans (Nat.mul_le_mul_right Y (a2.trans polynomial_rings_le_lem_1128)), fun k'' f l =>
        a7 k'' _ f l (by exact_mod_cast core_arithmetic_le_lem_1694 _ _ polynomial_rings_le_lem_1128 (by omega))⟩
    obtain ⟨k₁, _, a1, a2⟩ := sp core_arithmetic_exists_lem_182 (.inl rfl)
    obtain ⟨k₂, _, a3, polynomial_rings_le_lem_1128⟩ := sp polynomial_rings_eq_lem_2634 (.inr rfl)
    obtain ⟨ρ', m', r'⟩ := rep c2 m0 matrix_linear_lt_lem_352 MatrixLinearSizeNs core_arithmetic_le_lem_2850
    obtain ⟨k₃, _, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148⟩ := convexMeasureDef_606 S f1 lv c2 m0 matrix_linear_lt_lem_352 MatrixLinearSizeNs core_arithmetic_le_lem_4728 h1 g1.2.2.1.1 g1.2.2.1.2.1 fun ρ m r => finrank_eq_lem_10 _ ρ ρ' r (.inr (.inr ⟨r', fun g =>
      ⟨core_arithmetic_eq_lem_19620 D _ _ _ _ U (m g) gp.IsSumPrimeExistsPred2.1.1, fx (fun a u => gp.core_arithmetic_eq_lem_13896.1.2 a u.1 ((matrix_eq_lem_1910 _ _).trans (neg_eq_zero.2 u.2))) (m g),
        abs_exists_lem_148 _ _ _ (linear_recurrence_iff_lem_16.1 g.2) (m g) (m' g)⟩⟩))
    have a7 := core_arithmetic_le_lem_1694 _ _ ((IntermediateField.finrank_sup_le (k₁ ⊔ k₂) k₃).trans ((Nat.mul_le_mul ((IntermediateField.finrank_sup_le
      k₁ k₂).trans (Nat.mul_le_mul a1 a3)) (polynomial_rings_le_lem_1056.trans (Nat.mul_le_mul_right Y (show _ ≤ Y by omega)))).trans_eq (by ring))) le_rfl
    have core_arithmetic_le_lem_6554 := core_arithmetic_le_lem_1694 Y 1 (pow_one Y).ge (by omega)
    have artin_galois_le_lem_2288 := val_fld_1812 M artin_galois_eq_lem_10278 g1.2.2.1.1 coreArithmeticDef_2204
    obtain ⟨f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836, linear_recurrence_eq_lem_360, linear_recurrence_iff_lem_14, ι, Y', matrix_linear_eq_zero_lem_944, core_arithmetic_eq_lem_2278, core_arithmetic_eq_lem_20046⟩ := g1
    have := matrix_linear_eq_zero_lem_392 D₁ _ Γ M A 𝒢 (k₁ ⊔ k₂ ⊔ k₃) x y x' p p' v v' _ Y d R ⟨f1, f2, linear_recurrence_eq_lem_228, linear_recurrence_eq_lem_836.trans core_arithmetic_le_lem_6554, linear_recurrence_eq_lem_360.trans core_arithmetic_le_lem_6554, linear_recurrence_iff_lem_14.trans core_arithmetic_le_lem_6554, ι, Y', matrix_linear_eq_zero_lem_944,
      core_arithmetic_eq_lem_2278.trans core_arithmetic_le_lem_6554, core_arithmetic_eq_lem_20046⟩ g2 (a2 _ inferInstance (le_sup_left.trans le_sup_left) a7) (polynomial_rings_exists_lem_148 _ _ inferInstance le_sup_right
        (mvpolyPolyDef_388.trans (core_arithmetic_le_lem_1694 W 1 (by rw [pow_one]; omega) (by omega))) a7) (polynomial_rings_le_lem_1128 _ inferInstance (le_sup_right.trans le_sup_left) a7) ne coreArithmeticDef_2204
      (by exact_mod_cast core_arithmetic_le_lem_1694 (E₁ + E₂ + Y + p + p') 2 (by nlinarith) (by omega)) (submodule_le_of_witt_mvpoly_lem core_arithmetic_exists_lem_1208 le_self_add artin_galois_le_lem_2288)
      (submodule_le_of_witt_mvpoly_lem core_arithmetic_exists_lem_160 le_add_self artin_galois_le_lem_2288) matrix_linear_eq_lem_266 matrix_linear_eq_lem_11610
    rw [← pow_mul] at this
    exact absurd (by exact_mod_cast this) artin_galois_eq_lem_4184.not_ge
  obtain ⟨W, abelianHeightsDef_260, complexAnalyticDef_38, complexAnalyticDef_128⟩ : ∃ W : ℕ, X ≤ W ∧ 3 ≤ W ∧ W ≤ X ^ 2 := by
    have := Nat.ceil_lt_add_one (zero_le_two.trans core_arithmetic_le_lem_5742)
    have := Nat.le_ceil X
    exact ⟨⌈X⌉₊ + 1, by push_cast; linarith, Nat.succ_le_succ (Nat.cast_le.1 (core_arithmetic_le_lem_5742.trans this :)), by push_cast; nlinarith⟩
  obtain ⟨q, N, witt_subspace_eq_lem_336, core_arithmetic_exists_lem_182, matrix_linear_ne_zero_lem_334, j, core_arithmetic_exists_lem_1208⟩ := pair W 3 abelianHeightsDef_260 complexAnalyticDef_38 three_pos dvd_rfl
  obtain ⟨q', N', polynomial_rings_eq_lem_2634, core_arithmetic_eq_lem_8902, h_le_hyp_9824, j', core_arithmetic_exists_lem_160⟩ := pair (3 * W ^ c₃ + W) (3 * q) (abelianHeightsDef_260.trans (Nat.cast_le.2 le_add_self)) (by omega)
    (Nat.mul_pos three_pos (Nat.pos_of_ne_zero fun e => by simp [e] at witt_subspace_eq_lem_336)) (dvd_mul_right _ _)
  obtain ⟨a, b, h⟩ := Nat.Coprime.cast (R := ℤ) (polynomial_rings_eq_lem_2634.coprime_mul_left_right.pow j' j)
  refine ⟨N * N', ⟨Nat.mul_pos matrix_linear_ne_zero_lem_334 h_le_hyp_9824, 0, fun i l => ?_⟩, ?_⟩
  · convert ((core_arithmetic_exists_lem_160 i l).smul (a * N)).add ((core_arithmetic_exists_lem_1208 i l).smul (b * N')) using 1
    have := congrArg (Int.cast (R := ℂ)) h
    simp only [Matrix.smul_apply, smul_eq_mul, zsmul_eq_mul]
    push_cast at this ⊢
    linear_combination -(N * N' * ψ i l) * this
  · rw [pow_mul]
    refine le_trans ?_ (pow_le_pow_left₀ W.cast_nonneg complexAnalyticDef_128 c₄)
    exact_mod_cast (Nat.mul_le_mul (le_self_add.trans core_arithmetic_exists_lem_182) (le_self_add.trans core_arithmetic_eq_lem_8902)).trans (polynomial_rings_exists_lem_690 W (by omega))
end PureShimura.PolynomialRingsNs606.R
