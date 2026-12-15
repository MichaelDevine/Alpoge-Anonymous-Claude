import Proofs.LinearRecurrence.ArtinGaloisNs2428LinearRecurrenceLe
import Proofs.MatrixLinear.ArtinGaloisNs2428PolynomialRingsNe
import Proofs.CoreArithmetic.NAbsLe420
import Proofs.CoreArithmetic.MatrixLinearNs2644PolyCoeffNat
import Proofs.MatrixLinear.RLinearRecurrenceEq

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs2428
open PureShimura PureShimura.PolynomialRingsNs280 Matrix PureShimura.L PureShimura.CoreArithmeticNs3740 PureShimura.CoreArithmeticNs3740.U PureShimura.MatrixLinearNs1676.CoreArithmeticNs2332 Submodule
open NormedSpace (exp)
open scoped PureShimura.N.CoreArithmeticNs3758
variable {H D : PolynomialRingsNs280} {φ : Matrix (Fin D.n) (Fin H.n) ℚ} {z : IsPolynomialRingsEqPred490 D.n ℝ} {q : ℚ}

theorem abs_exists_lem (c : ad D.L ℝ z * submoduleMatrixMatrixDef_2 φ = 0) (x : IsPolynomialRingsEqPred490 H.n ℝ) : exp (ad D.L ℝ (submoduleMatrixMatrixDef_2 φ *ᵥ x)) *ᵥ z = z := funext fun i => by
  have e : ad D.L ℝ (submoduleMatrixMatrixDef_2 φ *ᵥ x) *ᵥ z = 0 := by rw [matrix_eq_lem_1910, mulVec_mulVec, c, zero_mulVec, neg_zero]
  have : _ * _ = _ * _ := submodule_mem_lem (MatrixLinearNs442 (replicateCol (Fin 1) z)) (A := ad D.L ℝ (submoduleMatrixMatrixDef_2 φ *ᵥ x)) (B := 0)
    (show _ * _ = _ * _ from Matrix.ext fun i j => (congrFun e i).trans (by simp))
  rw [NormedSpace.exp_zero, Matrix.mul_one] at this
  exact congrFun (congrFun this i) 0
theorem primeDef (a : ∀ x, φ * ad H.L ℚ x = ad D.L ℚ (φ *ᵥ x) * φ) (c : ad D.L ℝ z * submoduleMatrixMatrixDef_2 φ = 0) (k : φᵀ * matrix_linear_mem_lem_2370 D.L ℚ * φ = q • matrix_linear_mem_lem_2370 H.L ℚ)
    (y u : IsPolynomialRingsEqPred490 H.n ℝ) : 𝐐[D, submoduleMatrixMatrixDef_2 φ *ᵥ y + z] (submoduleMatrixMatrixDef_2 φ *ᵥ u) (submoduleMatrixMatrixDef_2 φ *ᵥ u) = q * 𝐐[H, y] u u := by
  have t : matrixDef_210 D.L (submoduleMatrixMatrixDef_2 φ *ᵥ y + z) * submoduleMatrixMatrixDef_2 φ = submoduleMatrixMatrixDef_2 φ * matrixDef_210 H.L y :=
    matrix_eq_lem_650 matrix_linear_eq_lem_12524 (matrix_eq_lem_384 _ (matrix_linear_eq_lem_5712 (by rw [matrix_linear_eq_lem_7480, Matrix.add_mul, complex_analytic_eq_of_mvpoly_poly_lem_2 a, c, add_zero])))
  have k' : (submoduleMatrixMatrixDef_2 φ)ᵀ * matrix_linear_mem_lem_2370 D.L ℝ * submoduleMatrixMatrixDef_2 φ = (q : ℝ) • matrix_linear_mem_lem_2370 H.L ℝ := by
    rw [← MatrixLinearNs1676.ArtinGaloisNs1516.matrix_ne_zero_lem_12, ← MatrixLinearNs1676.ArtinGaloisNs1516.matrix_ne_zero_lem_12, show (submoduleMatrixMatrixDef_2 φ)ᵀ = submoduleMatrixMatrixDef_2 φᵀ from rfl, ← matrix_eq_lem_2850, ← matrix_eq_lem_2850, k, MatrixLinearNs1676.ArtinGaloisNs1516.polynomial_rings_eq_of_matrix_lem_24]
  show -((submoduleMatrixMatrixDef_2 φ *ᵥ u) ⬝ᵥ matrix_linear_mem_lem_2370 D.L ℝ *ᵥ matrixDef_210 D.L _ *ᵥ submoduleMatrixMatrixDef_2 φ *ᵥ u) = q * -(u ⬝ᵥ matrix_linear_mem_lem_2370 H.L ℝ *ᵥ matrixDef_210 H.L y *ᵥ u)
  rw [matrix_linear_eq_zero_lem_964 t, ← vecMul_transpose _ u, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, k', smul_mulVec, dotProduct_smul,
    smul_eq_mul, mul_neg]

theorem artin_galois_eq_lem_6632 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (matrix_linear_exists_lem_470 : IsArtinGaloisExistsPred504 F) : CoreArithmeticNs452 (IsCombinatoricsGraphLePred60 F) := fun H D φ z M R zmodZmodDef_122 h_step_hyp_36044 matrix_linear_le_lem_2338 lv sq az hm h_step_hyp_3982 m0 => by
  obtain ⟨q, matrix_linear_eq_lem_6312⟩ := matrix_linear_eq_lem_7690 H D φ matrix_linear_le_lem_2338 hm
  have hq := fun i j => K.MatrixLinearNs2644.norm_le_lem_130 R _ (K.MatrixLinearNs2644.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (sq i j))
  choose k hk using fun i j => Nat.dvd_factorial (φ i j).den_pos ((hq i j).2.2.2.2.2.2 (φ i j) rfl).1
  obtain ⟨A, hA, mvpoly_poly_card_le_lem_30⟩ : ∃ A : Matrix (Fin D.n) (Fin H.n) ℤ, (∀ i j, (A i j : ℚ) = R.factorial * φ i j) ∧
      ∀ i j, |A i j| ≤ (R.factorial * R : ℕ) := ⟨of fun i j => k i j * (φ i j).num, fun i j => by
    rw [of_apply, hk i j]; push_cast; rw [← Rat.den_mul_eq_num]; ring, fun i j => by
    rw [of_apply, abs_mul, Nat.abs_cast, Nat.cast_mul]
    exact mul_le_mul (Nat.cast_le.2 (Nat.le_of_dvd R.factorial_pos (Dvd.intro_left _ (hk i j).symm)))
      ((hq i j).2.2.2.2.2.2 (φ i j) rfl).2 (abs_nonneg _) (Nat.cast_nonneg _)⟩
  have d0 : (R.factorial : ℚ) ≠ 0 := by positivity
  have mvpolyPolyDef_588 : A.map (Int.castRingHom ℚ) = (R.factorial : ℚ) • φ := Matrix.ext hA
  have MatrixLinearNs1842 : A.map (Int.cast : ℤ → ℝ) = (R.factorial : ℝ) • submoduleMatrixMatrixDef_2 φ := Matrix.ext fun i j => by
    show ((A i j : ℤ) : ℝ) = R.factorial * (φ i j : ℝ)
    exact_mod_cast hA i j
  obtain ⟨a, poly_prop_of_coeff_lem_4, a1, a2⟩ := tensorKronecker (M := R * (R * (R.factorial * R))) (Set.range fun (p : Fin D.n × Fin H.n) i => (D.L.c i * A) p.1 p.2) (by
    rintro _ ⟨p, rfl⟩ i
    show |∑ l, D.L.c i p.1 l * A l p.2| ≤ _
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ ((R : ℤ) * (R.factorial * R : ℕ)) fun l _ =>
      (abs_mul _ _).trans_le (mul_le_mul (h_step_hyp_36044.2.1.2 ..) (mvpoly_poly_card_le_lem_30 ..) (abs_nonneg _) (Nat.cast_nonneg _))).trans ?_)
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact_mod_cast Nat.mul_le_mul_right _ h_step_hyp_36044.2.1.1) h_step_hyp_36044.2.1.1
  have e : ∀ (t : IsPolynomialRingsEqPred490 D.n ℚ) (p : Fin D.n × Fin H.n), ∑ i, ((D.L.c i * A) p.1 p.2 : ℤ) * t i = R.factorial * (ad D.L ℚ t * φ) p.1 p.2 :=
    fun t p => by
      rw [ad, Matrix.sum_mul, Matrix.sum_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Matrix.smul_mul, Matrix.smul_apply, Matrix.mul_apply, Int.cast_sum, Int.cast_mul, hA, Matrix.map_apply, smul_eq_mul,
        Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
  simp only [Set.forall_mem_range, e, mul_eq_zero_iff_left d0] at a1 a2
  replace a1 : ∀ j, ad D.L ℝ (card_iff_lem_18 (a j)) * submoduleMatrixMatrixDef_2 φ = 0 := fun j => by
    rw [card_iff_lem_18, matrix_eq_lem_2154, ← matrix_eq_lem_2850]
    exact Matrix.ext fun i l => (congrArg Rat.cast (a1 j (i, l))).trans Rat.cast_zero
  replace hq := fun i j => (hq i j).1
  clear hk k e hA sq matrix_linear_le_lem_2338
  have n1 : R + 1 ≤ F R := (PureShimuraBounds.N.polynomial_rings_le_lem_384 (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have polynomial_rings_not_lem_24 : R.factorial * R ≤ F R := (PureShimuraBounds.N.polynomial_rings_le_lem_384 (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have convexMeasureDef_106 : (2 * (R * (R * (R * (R.factorial * R)))) + 1) ^ 2 ^ R ≤ F R := (PureShimuraBounds.N.polynomial_rings_le_lem_384 (F := ack 6) (k := 9) (R := R) _).trans (g.le R)
  have polynomial_rings_le_lem_1608 : (2 * F R ^ (1 + ((23 + 1) * F R + (23 + 1) + 2) + 1) + 1) ^ ((R + R + R) * R) ≤ IsCombinatoricsGraphLePred60 F R :=
    have := PureShimuraBounds.N.matrix_linear_eq_of_mvpoly_poly_lem_4 g; PureShimuraBounds.N.polynomial_rings_le_lem_384 (F := F) (k := 99) (R := R) _
  have matrix_linear_exists_lem_470 := (matrix_linear_exists_lem_470 D R h_step_hyp_36044).1
  generalize F R = b at n1 polynomial_rings_not_lem_24 convexMeasureDef_106 polynomial_rings_le_lem_1608 matrix_linear_exists_lem_470
  have abs_lt_lem_418 : 65536 ≤ R := h_step_hyp_36044.1
  have polynomialRingsDef_480 := h_step_hyp_36044.2.1.1
  have coreArithmeticDef_438 := zmodZmodDef_122.2.1.1
  have t : (2 : ℝ) ≤ b := by exact_mod_cast (by omega : 2 ≤ b)
  have r1 : (R : ℝ) + 1 ≤ b ^ 1 := by rw [pow_one]; exact_mod_cast n1
  have al : ∀ {n} {y : IsPolynomialRingsEqPred490 n ℝ}, IsArtinGaloisEqPred1018 ℝ R y → IsPolynomialRingsNeZeroPred10 b 1 y := fun {n y} h i =>
    ((Complex.norm_real (y i)).ge.trans (K.MatrixLinearNs2644.norm_le_lem_130 R _ (K.MatrixLinearNs2644.coeff_ne_zero_lem_18 Complex.ofRealHom (h (i, ())))).1).trans r1
  have surjDef_24 : ∀ {v : IsPolynomialRingsEqPred490 D.n ℤ} {c : ℕ}, c ≤ b → (∀ i, |v i| ≤ c) → 𝐐[D, submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ + z] (card_iff_lem_18 v) (card_iff_lem_18 v) ≤ b ^ (23 + 1) := fun l h =>
    artin_galois_exists_lem_488 (by exact_mod_cast (by omega : D.n ≤ b)) t (fun i j k => le_trans (by exact_mod_cast (h_step_hyp_36044.2.1.2 i j k).trans (lt_add_one _).le) r1)
      (fun i => (abs_add_le _ _).trans (core_arithmetic_eq_lem_14088 (i := 3) t (matrix_det_sum_eq_lem (i := 1) (j := 1) (by exact_mod_cast (by omega : H.n ≤ b)) (u := submoduleMatrixMatrixDef_2 φ i)
        (fun j => ((Complex.norm_ratCast (φ i j)).ge.trans (hq i j)).trans r1) (al zmodZmodDef_122.2.2)) ((al az i).trans (computable_le_lem_16 t (by norm_num)))))
      fun i => by rw [matrix_eq_lem_2058, pow_one]; exact_mod_cast (h i).trans (Nat.cast_le.2 l)
  let v : matrixLinearDef_768 H.n → Fin H.n ⊕ Fin D.n → IsPolynomialRingsEqPred490 D.n ℤ := fun γ => Sum.elim (fun j => A *ᵥ γ.1 *ᵥ Pi.single j 1) a
  have coeffDef_70 : ∀ (γ : matrixLinearDef_768 H.n) u, card_iff_lem_18 (A *ᵥ γ.1 *ᵥ u) = submoduleMatrixMatrixDef_2 φ *ᵥ artinGaloisDef_1108 ℝ γ *ᵥ ((R.factorial : ℝ) • card_iff_lem_18 u) := fun γ u => by
    rw [submodule_abs_exists_lem_46, submodule_abs_exists_lem_46, MatrixLinearNs1842, smul_mulVec, mulVec_smul, mulVec_smul]
  have key : ∀ γ : H.core_arithmetic_eq_of_matrix_lem_476 3, ∃ δ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ s, IsPolynomialRingsNeZeroPred10 b (1 + ((23 + 1) * b + (23 + 1) + 2) + 1) (card_iff_lem_18 (δ.1 *ᵥ v γ s)) := fun γ => by
    have mvpoly_poly_tot_deg_exists_lem_18 := matrix_linear_eq_lem_4614 γ.2
    obtain ⟨w, -, hw, -⟩ := PureShimura.CoreArithmeticNs3740.A.combinatorics_graph_exists_lem_98 CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62 (mvpoly_poly_tot_deg_exists_lem_18.2 _ CombinatoricsGraphNs1064.P.mvpoly_poly_coeff_le_lem_62)
    have G := det_mem_lem_16 D (submoduleMatrixMatrixDef_2 φ *ᵥ w)
    have x1 : submoduleMatrixMatrixDef_2 φ *ᵥ artinGaloisDef_1108 ℝ γ.1 *ᵥ H.y₀ + z = exp (ad D.L ℝ (submoduleMatrixMatrixDef_2 φ *ᵥ w)) *ᵥ (submoduleMatrixMatrixDef_2 φ *ᵥ H.y₀ + z) := by
      rw [mulVec_add, abs_exists_lem h_step_hyp_3982, matrix_linear_eq_zero_lem_964 (show exp (ad D.L ℝ (submoduleMatrixMatrixDef_2 φ *ᵥ w)) * submoduleMatrixMatrixDef_2 φ = submoduleMatrixMatrixDef_2 φ * exp (ad H.L ℝ w) from
        submodule_mem_lem (MatrixLinearNs442 (submoduleMatrixMatrixDef_2 φ)) (complex_analytic_eq_of_mvpoly_poly_lem_2 hm w)), hw]
    refine PolynomialRingsStruct202 (x := submoduleMatrixMatrixDef_2 φ *ᵥ artinGaloisDef_1108 ℝ γ.1 *ᵥ H.y₀ + z) matrix_linear_exists_lem_470 (by omega) t _ (x1 ▸ G.2 _ m0) (fun s => ?_) (add_mem ?_ ?_)
    · rcases s with j | j
      · have := surjDef_24 (v := A *ᵥ (1 : matrixLinearDef_768 H.n).1 *ᵥ Pi.single j 1) polynomial_rings_not_lem_24 fun i => by
          rw [Units.val_one, one_mulVec, mulVec_single_one]; exact mvpoly_poly_card_le_lem_30 i j
        rw [coeffDef_70, matrix_eq_lem_1670, one_mulVec, primeDef hm h_step_hyp_3982 matrix_linear_eq_lem_6312, ← matrix_linear_exists_lem_320 mvpoly_poly_tot_deg_exists_lem_18.1, ← primeDef hm h_step_hyp_3982 matrix_linear_eq_lem_6312, ← coeffDef_70] at this
        exact this
      · have := surjDef_24 convexMeasureDef_106 (poly_prop_of_coeff_lem_4 j)
        rw [← matrix_linear_exists_lem_320 G.1, ← x1, abs_exists_lem (a1 j)] at this
        exact this
    · rw [show H.y₀ = ∑ j, (H.y₀ j / R.factorial) • ((R.factorial : ℝ) • card_iff_lem_18 (Pi.single j 1)) from funext fun i => by
        simp [Finset.sum_apply, Pi.single_apply, R.factorial_ne_zero], mulVec_sum, mulVec_sum]
      exact sum_mem fun j _ => by
        rw [mulVec_smul (artinGaloisDef_1108 ℝ γ.1), mulVec_smul (submoduleMatrixMatrixDef_2 φ), ← coeffDef_70]; exact smul_mem _ _ (subset_span ⟨.inl j, rfl⟩)
    refine (submodule_iff_lem_198 (U := PureShimura.N.CoreArithmeticNs3758.artin_galois_le_lem_2234 (span ℝ (Set.range fun s => card_iff_lem_18 (v γ s))))).2 (fun _ => id) (matrix_linear_iff_lem_1258.2 fun f => ?_)
    obtain ⟨c, hc⟩ := a2 (f ∘ z) fun p => by
      have := congrFun (submodule_mem_lem_92 (L := D.L) f z (φ *ᵥ Pi.single p.2 1)) p.1
      rw [← matrix_eq_lem_1592, mulVec_mulVec, h_step_hyp_3982, zero_mulVec, mulVec_mulVec, mulVec_single_one] at this
      exact this.symm.trans (map_zero f)
    rw [hc]
    exact sum_mem fun j _ => smul_mem _ _ (show card_iff_lem_18 (a j) ∈ span ℝ (Set.range fun s => card_iff_lem_18 (v γ s)) from subset_span ⟨.inr j, rfl⟩)
  choose δ d1 d2 using key
  let Γ : Subgroup (matrixLinearDef_768 H.n) :=
    { carrier := {γ ∈ H.core_arithmetic_eq_of_matrix_lem_476 3 | ∃ γ' ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, submoduleDef_162 γ' * φ = φ * submoduleDef_162 γ ∧ ∀ t, ad D.L ℚ t * φ = 0 → submoduleDef_162 γ' *ᵥ t = t}
      mul_mem' := fun ⟨m, _, a, e, f⟩ ⟨m', _, a', e', f'⟩ => ⟨mul_mem m m', _, mul_mem a a', MatrixLinearNs1676.ArtinGaloisNs1516.matrix_linear_eq_of_matrix_lem_470 e e', fun t c =>
        (congrArg (· *ᵥ t) (matrix_eq_lem_940 _ _)).trans ((mulVec_mulVec ..).symm.trans ((congrArg _ (f' t c)).trans (f t c)))⟩
      one_mem' := ⟨one_mem _, 1, one_mem _, by simp [submoduleDef_162], fun t _ => by simp [submoduleDef_162]⟩
      inv_mem' := fun ⟨m, γ', a, e, f⟩ => ⟨inv_mem m, _, inv_mem a, MatrixLinearNs1676.ArtinGaloisNs1516.matrix_eq_lem_272 e, fun t c => (congrArg _ (f t c).symm).trans
        ((mulVec_mulVec ..).trans ((congrArg (· *ᵥ t) (matrix_linear_eq_lem_8980 γ').2).trans (one_mulVec t)))⟩ }
  obtain ⟨core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850⟩ := PureShimura.CoreArithmeticNs3740.R.IsArtinGaloisLtPred2 Γ (H.core_arithmetic_eq_of_matrix_lem_476 3) (b ^ (1 + ((23 + 1) * b + (23 + 1) + 2) + 1))
    (fun γ (p : ((Fin H.n ⊕ Fin D.n) ⊕ Fin D.n) × Fin D.n) => p.1.elim (fun s => (δ γ).1 *ᵥ v γ s) (fun i j => (δ γ).1 i j % M) p.2) (by
      rintro γ ⟨s | i, j⟩
      · rw [Nat.cast_pow]; exact (congrArg abs (matrix_eq_lem_2058 _ j)).ge.trans (d2 γ s j)
      have M0 : (0 : ℤ) < M := Nat.cast_pos.2 lv.1
      have := (abs_of_nonneg (Int.emod_nonneg ((δ γ).1 i j) M0.ne')).trans_le ((Int.emod_lt_of_pos _ M0).le.trans
        (Nat.cast_le.2 ((lv.2.2.trans (by omega : R ≤ b)).trans (Nat.le_self_pow (Nat.succ_ne_zero (1 + ((23 + 1) * b + (23 + 1) + 2))) b))))
      exact_mod_cast this) fun γ γ' h => by
      have h1 : ∀ s, ((δ γ)⁻¹ * δ γ').1 *ᵥ v γ' s = v γ s := fun s => by
        rw [Units.val_mul, ← mulVec_mulVec, ← show (δ γ).1 *ᵥ v γ s = (δ γ').1 *ᵥ v γ' s from funext fun j => congrFun h (.inl s, j),
          mulVec_mulVec, (δ γ).inv_mul, one_mulVec]
      refine ⟨mul_mem γ.2 (inv_mem γ'.2), (δ γ)⁻¹ * δ γ', ((card_abs_eq_lem_4 D M).1 _).2 ⟨(((card_abs_eq_lem_4 D 3).1 _).1
        (mul_mem (inv_mem (d1 γ)) (d1 γ'))).1, fun i j => ?_⟩, ?_, fun t c => ?_⟩
      · rw [Units.val_mul, ← (δ γ).inv_mul, ← mul_sub, Matrix.mul_apply]
        exact Finset.dvd_sum fun l _ => (Int.ModEq.dvd (show (δ γ).1 l j % M = (δ γ').1 l j % M from congrFun h (.inr l, j))).mul_left _
      · generalize (δ γ)⁻¹ * δ γ' = ε at h1
        have h2 : ε.1 * A * γ'.1.1 = A * γ.1.1 := ext_of_mulVec_single fun j => by
          rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]; exact h1 (.inl j)
        have h3 : ε.1 * A = A * (γ.1 * γ'.1⁻¹).1 := by
          rw [Units.val_mul, ← Matrix.mul_assoc, ← h2, Matrix.mul_assoc, γ'.1.mul_inv, Matrix.mul_one]
        have : (ε.1 * A).map (Int.castRingHom ℚ) = (A * (γ.1 * γ'.1⁻¹).1).map (Int.castRingHom ℚ) := by rw [h3]
        rw [Matrix.map_mul, Matrix.map_mul, mvpolyPolyDef_588, Matrix.mul_smul, Matrix.smul_mul] at this
        exact smul_right_injective _ d0 this
      obtain ⟨c, rfl⟩ := a2 t fun p => by rw [c]; rfl
      rw [mulVec_sum]
      refine Finset.sum_congr rfl fun j _ => (mulVec_smul ..).trans (congrArg _ (funext fun i => ?_))
      exact ((Int.castRingHom ℚ).map_mulVec _ (a j) i).symm.trans (congrArg Int.cast (congrFun (h1 (.inr j)) i))
  refine ⟨Γ, ⟨fun _ m => m.1, core_arithmetic_le_lem_4728, core_arithmetic_le_lem_2850.trans (le_trans (Nat.pow_le_pow_right (Nat.succ_pos _) ?_) polynomial_rings_le_lem_1608)⟩, fun _ m => m.2⟩
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  exact Nat.mul_le_mul (by omega) polynomialRingsDef_480

end PureShimuraBounds.PolynomialRingsNs1402.ArtinGaloisNs2428
