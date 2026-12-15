import Proofs.ArtinGalois.CoreArithmeticNs2466ArtinGaloisLe
import Proofs.ArtinGalois.PureShimuraBoundsContainsSpecialLinear
set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs1968.CoreArithmeticNs2466
open Matrix PureShimura.CoreArithmeticNs1734 PureShimura.CoreArithmeticNs1734.K PureShimura.CoreArithmeticNs1968.Q Filter Topology IntermediateField
open PolynomialRingsNs1684 (ArtinGaloisNs2550 val_iff_lem_8)
open CoreArithmeticNs3762 (ArtinGaloisNs3002 mvpoly_poly_eq_lem_4 coeff_deg_sum_mem_lem)
open W (CombinatoricsGraphNs186 CoreArithmeticNs6 IsMatrixPrimeNormExistsPred4 CombinatoricsGraphNs12)
open MatrixLinearNs1772.Q (polynomial_rings_prop_lem_1936 matrix_linear_le_of_matrix_lem_72 mvpoly_poly_tot_deg_exists_lem_6)
open PureShimuraBounds (PolynomialRingsNs410)
variable {D : PolynomialRingsNs280} {C : D.LinearRecurrenceNs6} {k R c : ℕ}

theorem card_eq_lem_412 {z : ℂ} (h : PolynomialRingsNs410 R z) : FiniteDimensional ℚ ℚ⟮z⟯ ∧ Module.finrank ℚ ℚ⟮z⟯ ≤ R := by
  obtain ⟨P, p0, d, -, e⟩ := h
  have n : P.map (algebraMap ℤ ℚ) ≠ 0 := (Polynomial.map_ne_zero_iff (algebraMap ℤ ℚ).injective_int).2 p0
  have r : Polynomial.aeval z (P.map (algebraMap ℤ ℚ)) = 0 := (Polynomial.aeval_map_algebraMap ℚ z P).trans e
  have i : IsIntegral ℚ z := IsAlgebraic.isIntegral ⟨_, n, r⟩
  exact ⟨adjoin.finiteDimensional i, (adjoin.finrank i).trans_le
    ((Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ z r) n).trans (Polynomial.natDegree_map_le.trans d))⟩
variable (C k) in
def CoreArithmeticNs1070 (ζ : ℂ) : Prop := IsAlgebraic ℚ ζ ∧
  ∀ σ x x' x'' u u'' α β, σ ζ = ζ → D.MatrixLinearNs62 D α → D.MatrixLinearNs62 D β → C.SchemesCurvesNs244 σ x x' u → C.SchemesCurvesNs244 σ (H.matrix_linear_eq_lem_120 D α x) x'' u'' → CoreArithmeticNs2200 u u'' α β →
    ∀ i j, σ (C.θ 3 (H.matrix_linear_eq_lem_120 D α x) i / (D.detDef_26 (α.map Rat.cast) x ^ k * C.θ 3 x j)) =
      C.θ 3 (H.matrix_linear_eq_lem_120 D β x') i / (D.detDef_26 (β.map Rat.cast) x' ^ k * C.θ 3 x' j)
theorem artin_galois_exists_lem_74 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (fn : IsZetaLseriesExistsPred2) (w : ∀ i, D.ArtinGaloisNs1316 3 k fun y => C.θ 3 y i) {ζ : ℂ} (z : CoreArithmeticNs1070 C k ζ) (τ : ℂ ≃+* ℂ) (d β) (t : τ ζ = ζ)
    (t' : τ (C.ζ 3) = C.ζ 3) (h : ArtinGaloisNs3002 D D d β) : ∃ α, ArtinGaloisNs3002 D D d α ∧ ∀ y ∈ D.X, ∃ x ∈ D.X, ∀ i j,
      τ (Q.cont_measurable_norm_eq_lem k β (C.θ 3 · i) y / C.θ 3 y j) = Q.cont_measurable_norm_eq_lem k α (C.θ 3 · i) x / C.θ 3 x j := by
  obtain ⟨B, b⟩ := (complex_analytic_iff_lem_66.1 h).2.2.2.2.1
  have M0 : 0 < 3 * d ^ 2 := mul_pos three_pos (pow_pos h.1 2)
  obtain ⟨x₀, u, m, -⟩ := (C.ex 3 τ three_pos dvd_rfl t').1 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62
  obtain ⟨A₀, -, l⟩ := C.lin _ _ _ _ _ M0 (dvd_mul_right _ _) m
  obtain ⟨u', -, i⟩ := C.inv _ _ _ _ m
  have k : ∀ y ∈ D.X, ∃ α A, ArtinGaloisNs3002 D D d α ∧ PolynomialRingsNs1684.matrixMatrixDef_106 A = (d : ℚ) • α ∧ MatrixLinearNs774 (3 * d ^ 2) A (u (3 * d ^ 2) * B * u' (3 * d ^ 2)) ∧ ∃ x ∈ D.X, ∀ i j,
      τ (Q.cont_measurable_norm_eq_lem k β (C.θ 3 · i) y / C.θ 3 y j) = Q.cont_measurable_norm_eq_lem k α (C.θ 3 · i) x / C.θ 3 x j := fun y q => by
    obtain ⟨x, s, s1, s2⟩ := (l y q).1
    obtain ⟨x', r, r1, r2⟩ := (l (mvpoly_poly_eq_lem_4 β y) (h.2.1.2 y q)).1
    obtain ⟨α, A, a1, a2, a3, polynomial_rings_le_lem_1128⟩ := abs_exists_lem_148 fn h b s1 r1
    refine ⟨α, A, a1, a3, ?_, x, (C.wf _ _ _ _ s1).2.1, fun i j => by
      simp only [Q.cont_measurable_norm_eq_lem, div_div]; exact z.2 τ y x x' s r β α t (core_arithmetic_eq_lem_7758 h) (core_arithmetic_eq_lem_7758 a1) s1 r1 a2 i j⟩
    have e1 := MatrixLinearNs806.matrix_norm_iff_of_prime_lem.1 (polynomial_rings_le_lem_1128 _ M0)
    have e2 := MatrixLinearNs806.matrix_norm_iff_of_prime_lem.1 (i _ M0)
    simp only [Matrix.map_mul, MatrixLinearNs806.matrix_norm_iff_of_prime_lem.1 s2, MatrixLinearNs806.matrix_norm_iff_of_prime_lem.1 r2, MatrixLinearNs806.matrix_norm_iff_of_prime_lem, Matrix.map_one _ (map_zero _) (map_one _)] at e1 e2 ⊢
    rw [e1, mul_assoc, mul_eq_one_comm.1 e2, mul_one]
  obtain ⟨α, A, a1, a2, a3, -⟩ := k _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62
  refine ⟨α, a1, fun y q => ?_⟩
  obtain ⟨α', A', c1, c2, matrix_linear_eq_lem_12938, x, combinatoricsGraphDef_634, combinatoricsGraphDef_290⟩ := k y q
  obtain ⟨γ, g, rfl⟩ := sum_ne_zero_of_abs_lem c1 a1 c2 a2 (MatrixLinearNs806.core_arithmetic_dvd_lem_168 matrix_linear_eq_lem_12938 (MatrixLinearNs806.matrix_eq_lem_450 a3))
  exact ⟨x, combinatoricsGraphDef_634, fun i j => by rw [combinatoricsGraphDef_290, polynomial_rings_eq_lem_5958 cn (w i) g a1 combinatoricsGraphDef_634]⟩

theorem artin_galois_prop_of_det_log_lem (aut : MatrixLinearNs2372.F.IsArtinGaloisExistsPred448) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (sl : MatrixLinearNs806.SL) (abs_lt_lem_418 : PolynomialRingsNs1568.IsMvpolyPolyValIffPred2) (fn : IsZetaLseriesExistsPred2) (norm_sum_eq_lem_28 : IsMvpolyPolyFinrankExistsPred30)
    (mvpolyPolyDef_720 : ∃ e w w' : ℕ, 0 < e ∧ 0 < w ∧ 0 < w' ∧ e + w + w' ≤ c ∧ ∀ N : ℕ, 0 < N → ∃ d, d ≠ 0 ∧
      CombinatoricsGraphNs186 ((_root_.Real.log N + 2) ^ c) d ∧ ∀ α, IsMatrixPrimeNormExistsPred4 D D α N ((matrix_linear_mem_lem_2370 D.L ℤ).det.natAbs + 3) → (∀ i k, (α i k).den ∣ N) → ∃ j, D.ComplexAnalyticNs154 j ∧
        CoreArithmeticNs6 D.X ((_root_.Real.log N + 2) ^ c) d w w' (fun y i => j y * C.θ 3 (W.coreArithmeticDef_224 α y) i ^ e) (C.θ 3))
    (matrix_linear_mem_lem_616 : PolynomialRingsNs410 R (C.ζ 3)) (nm' : ∀ k, (∀ i, D.ArtinGaloisNs1316 3 k fun y => C.θ 3 y i) → ∃ ζ, PolynomialRingsNs410 R ζ ∧ CoreArithmeticNs1070 C k ζ)
    (p : ℕ) [Fact p.Prime] (v : ArtinGaloisNs2550 p) (j : ℕ) (l : 2 < p) : CoreArithmeticNs2000 C v j ((j * p + 2) ^ (2 * (R * R) + 2 + c)) := by
  obtain ⟨e₀, w, w', e0, polynomial_rings_lt_lem_158, abelianHeightsDef_260, -, t⟩ := mvpolyPolyDef_720
  obtain ⟨k, wt⟩ := (C.base 3 three_pos dvd_rfl).1.full
  obtain ⟨ζ, matrix_linear_mem_lem_1776, matrix_linear_ne_zero_lem_38⟩ := nm' k (polynomial_rings_le_lem_340 wt)
  obtain ⟨f1, n1⟩ := card_eq_lem_412 matrix_linear_mem_lem_1776
  obtain ⟨f2, polynomial_rings_not_lem_24⟩ := card_eq_lem_412 matrix_linear_mem_lem_616
  have hn : (Module.finrank ℚ ↥(ℚ⟮ζ⟯ ⊔ ℚ⟮C.ζ 3⟯) : ℝ) ≤ R * R := by
    exact_mod_cast (finrank_sup_le _ _).trans (Nat.mul_le_mul n1 polynomial_rings_not_lem_24)
  refine ⟨k, polynomial_rings_le_lem_340 wt, fun β h y m y' m' => ?_⟩
  obtain ⟨d, d1, d2, t⟩ := t _ h.1
  have core_arithmetic_ne_zero_lem_70 : (3 : ℝ) ≤ p := by exact_mod_cast (by omega : 3 ≤ p)
  have num := tensorPower (t := j * p + 2) (le_add_of_nonneg_left (by positivity)) 0 (2 * (R * R) + 2) c
  rw [Nat.cast_zero, add_zero, zero_add, one_mul] at num
  have hB : (_root_.Real.log (p ^ j : ℕ) + 2) ^ c ≤ (j * p + 2 : ℝ) ^ c :=
    pow_le_pow_left₀ (add_nonneg (_root_.Real.log_natCast_nonneg _) zero_le_two) (by
      rw [Nat.cast_pow, _root_.Real.log_pow]
      linarith [mul_le_mul_of_nonneg_left (_root_.Real.log_le_self p.cast_nonneg) (j.cast_nonneg (α := ℝ))]) c
  have WittSubspaceNs1172 : 1 ≤ (j * p + 2 : ℝ) ^ c := one_le_pow₀ (le_add_of_nonneg_of_le (by positivity) one_le_two)
  replace d2 := W.MatrixLinearNs852.mono d2 hB
  generalize (j * p + 2 : ℝ) ^ c = B at num d2 WittSubspaceNs1172
  obtain ⟨σ, s1, s2⟩ : ∃ σ : ℂ ≃+* ℂ, (∀ x ∈ ℚ⟮ζ⟯ ⊔ ℚ⟮C.ζ 3⟯, σ x = x) ∧ _root_.Real.exp (-(R * R * B + 1)) < v.ν (σ d) := by
    by_contra q
    have := mvpoly_poly_tot_deg_exists_lem_6 aut _ v d1 d2 fun σ a => not_lt.1 fun b => q ⟨σ, a, b⟩
    linarith [mul_le_mul_of_nonneg_right hn (zero_le_one.trans WittSubspaceNs1172)]
  obtain ⟨v', core_arithmetic_eq_lem_15176⟩ := mvpolyPolyDef_18 v σ
  obtain ⟨α, a, submoduleDef_184⟩ := artin_galois_exists_lem_74 cn fn (polynomial_rings_le_lem_340 wt) matrix_linear_ne_zero_lem_38 σ.symm _ β
    (σ.symm_apply_eq.2 (s1 _ (le_sup_left (a := ℚ⟮ζ⟯) (mem_adjoin_simple_self _ _))).symm)
    (σ.symm_apply_eq.2 (s1 _ (le_sup_right (a := ℚ⟮ζ⟯) (mem_adjoin_simple_self _ _))).symm) h
  obtain ⟨x, q, e⟩ := submoduleDef_184 y m
  obtain ⟨x', q', e'⟩ := submoduleDef_184 y' m'
  obtain ⟨J, matrix_eq_zero_lem_168, t1, t2⟩ := t α (complexAnalyticDef_134 a).1 (complexAnalyticDef_134 a).2
  obtain ⟨A, hA⟩ := IsMvpolyPolyCardExistsPred10 (v := v') cn sl norm_sum_eq_lem_28 wt a
  have mvpoly_poly_ideal_mem_lem_34 : ∀ (s : ℂ), ∀ y ∈ D.X, ⨆ i, v'.ν (s * C.θ 3 y i ^ e₀) = v'.ν s * val_iff_lem_8 C v' y ^ e₀ := fun s y m => by
    obtain ⟨-, i, r⟩ := fin_place_log_lt_lem (C := C) v' m
    have : Nonempty (Fin (C.r 3)) := ⟨i⟩
    simp only [map_mul, map_pow]
    exact le_antisymm (ciSup_le fun i => mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (v'.ν.nonneg _) (polynomial_rings_le_lem_518 v' y i) _) (v'.ν.nonneg _))
      (r ▸ le_ciSup (f := fun i => v'.ν s * v'.ν (C.θ 3 y i) ^ e₀) (Set.finite_range _).bddAbove i)
  have o : v'.ν d ^ 2 * submoduleAbsDef_18 C k α x v' ^ (e₀ * w) ≤ submoduleAbsDef_18 C k α x' v' ^ (e₀ * w) := IsSubmoduleAbsExistsPred20 (C := C) (v := v') abs_lt_lem_418
    (f := fun y => J y ^ w * D.detDef_26 (coeff_deg_sum_mem_lem α) y ^ (k * (e₀ * w))) ((PolynomialRingsNs1568.K.submoduleMatrixDef D).mul_mem
      ((PolynomialRingsNs1568.K.submoduleMatrixDef D).pow_mem matrix_eq_zero_lem_168 _) ((PolynomialRingsNs1568.K.submoduleMatrixDef D).pow_mem (CombinatoricsGraphNs1064.P.det_norm_ne_zero_lem cn _).1 _)) (R := fun y => submoduleAbsDef_18 C k α y v' ^ (e₀ * w)) (A := A ^ (e₀ * w))
    (e := e₀ * w) (e' := w') (v'.ν.pos d1) (fun y m => by
      have r := core_arithmetic_le_lem_1124 (C := C) (k := k) (v := v') cn a m
      have core_arithmetic_le_lem_4728 := artin_galois_le_lem_3288 v' t1 polynomial_rings_lt_lem_158 abelianHeightsDef_260 m
      have core_arithmetic_le_lem_2850 := artin_galois_le_lem_3288 v' t2 abelianHeightsDef_260 polynomial_rings_lt_lem_158 m
      rw [mvpoly_poly_ideal_mem_lem_34 _ (W.coreArithmeticDef_224 α y) (a.2.1.2 y m)] at core_arithmetic_le_lem_4728 core_arithmetic_le_lem_2850
      have polynomial_rings_le_lem_1608 := v'.ν.pos (polynomial_rings_ne_zero_lem_182 cn a m).1
      have polynomial_rings_le_lem_1756 := (fin_place_log_lt_lem (C := C) v' m).1
      have e1 : v'.ν (J y ^ w * D.detDef_26 (coeff_deg_sum_mem_lem α) y ^ (k * (e₀ * w))) * submoduleAbsDef_18 C k α y v' ^ (e₀ * w) * val_iff_lem_8 C v' y ^ (e₀ * w) =
          (v'.ν (J y) * val_iff_lem_8 C v' (mvpoly_poly_eq_lem_4 α y) ^ e₀) ^ w := by
        rw [submoduleAbsDef_18, div_pow]
        simp only [map_mul, map_pow, mul_pow, ← pow_mul]
        field_simp
      rw [e1]
      exact ⟨pow_pos r _, pow_le_pow_left₀ r.le (hA y m).1 _, by rw [← mul_pow]; exact one_le_pow₀ (hA y m).2, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩) q q'
  have r1 := IsMvpolyPolyCoeffNeZeroPred (k := k) (v := v) (v' := v') cn h a m q fun i j => by rw [core_arithmetic_eq_lem_15176, ← e, σ.apply_symm_apply]
  have r2 := IsMvpolyPolyCoeffNeZeroPred (k := k) (v := v') (v' := v) cn a h q' m' fun i j => by rw [core_arithmetic_eq_lem_15176, ← e', σ.apply_symm_apply]
  have matrix_linear_le_lem_238 := core_arithmetic_le_lem_1124 (C := C) (k := k) (v := v') cn a q'
  have matrix_linear_mem_of_mvpoly_poly_lem_134 : 1 ≤ (p : ℝ) ^ (j * p + 2) ^ (2 * (R * R) + 2 + c) * v'.ν d ^ 2 := by
    refine le_trans ?_ (mul_le_mul (pow_le_pow_left₀ (_root_.Real.exp_pos 1).le ((_root_.Real.exp_one_lt_d9.le.trans (by norm_num)).trans core_arithmetic_ne_zero_lem_70) _)
      (pow_le_pow_left₀ (_root_.Real.exp_pos _).le (s2.le.trans_eq (core_arithmetic_eq_lem_15176 d).symm) 2) (by positivity) (by positivity))
    rw [← _root_.Real.exp_nat_mul, ← _root_.Real.exp_nat_mul, ← _root_.Real.exp_add]
    refine _root_.Real.one_le_exp ?_
    push_cast at num ⊢
    linarith
  have PolynomialRingsNs244 := one_le_pow₀ (n := (j * p + 2) ^ (2 * (R * R) + 2 + c)) (show (1 : ℝ) ≤ p by linarith)
  generalize (p : ℝ) ^ (_ : ℕ) = P at matrix_linear_mem_of_mvpoly_poly_lem_134 PolynomialRingsNs244 ⊢
  have fin : submoduleAbsDef_18 C k α x v' ≤ P * submoduleAbsDef_18 C k α x' v' := le_of_pow_le_pow_left₀ (mul_pos e0 polynomial_rings_lt_lem_158).ne' (by positivity) (by
    rw [mul_pow]
    refine (le_mul_of_one_le_left (pow_pos (core_arithmetic_le_lem_1124 cn a q) _).le matrix_linear_mem_of_mvpoly_poly_lem_134).trans ?_
    rw [mul_assoc]
    exact mul_le_mul (le_self_pow₀ PolynomialRingsNs244 (mul_pos e0 polynomial_rings_lt_lem_158).ne') o (mul_pos (pow_pos (v'.ν.pos d1) _) (pow_pos (core_arithmetic_le_lem_1124 cn a q) _)).le
      (by positivity))
  have := (r1.trans fin).trans (mul_le_mul_of_nonneg_left r2 (zero_le_one.trans PolynomialRingsNs244))
  rwa [submoduleAbsDef_18, submoduleAbsDef_18, ← mul_div_assoc, div_le_div_iff₀ (norm_lt_lem cn h m) (norm_lt_lem cn h m'), mul_assoc P] at this

end PureShimura.CoreArithmeticNs1968.CoreArithmeticNs2466
