import Proofs.CoreArithmetic.PolynomialRingsNs736MatrixLe198
import Proofs.MatrixLinear.KMatrixLinearEqPart6
import Proofs.CoreArithmetic.CoreArithmeticNs1906MatrixLinearEq

set_option autoImplicit false
set_option synthInstance.maxSize 150150
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs1906
open PureShimura Matrix Complex Filter K PureShimura.L PureShimura.Z.PolynomialRingsNs1000
open CombinatoricsGraphNs1064 (CoreArithmeticNs1730)
variable {D : PolynomialRingsNs280} {a : D.MatrixLinearNs1498} {R b : ℕ}

instance sum_eq_lem_1310 {s : Sc} {i j k l : ℕ} {α : Type} [MatrixLinearNs44 ℝ α] [CoreArithmeticNs1070 s a.m k] [CoreArithmeticNs1070 s D.n j] [∀ x y, CoreArithmeticNs1070 s (a.N x y).natAbs l] {f : α → Fin a.m → ℂ}
    [h : PolynomialRingsNs782 ℝ s f i] : CoreArithmeticNs226 ℝ s (fun p => a.sumDef_266 (f p)) (max (max i j) (max k l) + 4) :=
  have := h.p; have : CoreArithmeticNs1070 s (diff_deriv_eq_lem ℝ α) i := ⟨h.p.c⟩
  (inferInstance : CoreArithmeticNs226 ℝ s (fun p => ∑ j, f p j • fun i => (a.N j i : ℂ)) _).up'
theorem combinatorics_graph_le_lem_680 (a : D.MatrixLinearNs1498) : a.m ≤ D.n := by simpa using a.ind.fintype_card_le_finrank

set_option maxHeartbeats 1000000 in
theorem sum_eq_zero_lem_174 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred) (h : ArtinGaloisNs818 D R) (l : A 300 R ≤ b) (c : PolynomialRingsNs736.LinearRecurrenceNs138 R a) : ArtinGaloisNs2926 R b a := by
  have B := h.1
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 B
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 B) D 0 := ⟨h⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) a.m 0 := ⟨(combinatorics_graph_le_lem_680 a).trans h.2.1.1⟩
  have : ∀ x y, CoreArithmeticNs1070 (coreArithmeticDef_2880 B) (a.N x y).natAbs 0 := fun x y => .exp_abs_eq_lem (c.N x y)
  obtain ⟨ρ, h_step_hyp_18308, e⟩ := c.K
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) ρ 0 := ⟨h_step_hyp_18308⟩
  have mk : ∀ x, x ∈ a.K ↔ x ∈ D.X ∧ ‖x‖ ≤ ρ := fun x => by rw [e]; rfl
  obtain ⟨π, p0, p1, -, core_arithmetic_ne_zero_lem_70, matrix_linear_le_lem_512⟩ := c.matrixLinearDef_1292
  have : ∀ i, K.LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 B) (π i) 0 := fun i => .cont_measurable_norm_eq_lem (p0 i)
  have ArtinGaloisNs1956 : 1 ≤ R := le_trans (by decide) B
  have lb : ∀ j ≤ 299, A 1 (A j R) ≤ b := fun j q => (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.trans_le (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by omega))).trans l
  have sq : ∀ {α : CoreArithmeticNs1920 D.n ℚ}, IsArtinGaloisEqPred1018 ℚ ((coreArithmeticDef_2880 B).convex_measure_le_lem_54 20) α → MatrixLinearNs1734 b α := fun q => combinatorics_graph_le_lem_3198 (fun i j => q (i, j, ())) ((ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)).trans l)
  have iso := matrix_linear_le_lem_512 R (Nat.cast_pos.2 ArtinGaloisNs1956)
  have linear_recurrence_eq_lem_486 := top a p1 core_arithmetic_ne_zero_lem_70 R
  have sα : K.LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 B) (∑ i : Fin 5, (R : ℚ) ^ (2 - (i.val : ℤ)) • π i) 20 := ⟨by
    rw [Finset.sum_congr rfl fun (i : Fin 5) _ => show (R : ℚ) ^ (2 - (i.val : ℤ)) • π i = ((R : ℚ) ^ 2 * (R : ℚ)⁻¹ ^ i.val) • π i by
      rw [zpow_sub₀ (Nat.cast_pos.2 ArtinGaloisNs1956).ne', zpow_natCast, div_eq_mul_inv, inv_pow, zpow_ofNat]]
    exact core_arithmetic_le_lem _ 20⟩
  generalize (∑ i : Fin 5, (R : ℚ) ^ (2 - (i.val : ℤ)) • π i) = α at iso linear_recurrence_eq_lem_486 sα
  have H : ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.SchemesCurvesNs116 (a.sumDef_266 fun j => I * t j) x y → ‖y‖ ≤ b * (1 + ‖t‖) ∧
      ‖submoduleMatrixMatrixDef_2 α *ᵥ y‖ ≤ b + ‖y‖ / R ∧ ∀ g, CoreArithmeticNs1730 D g → (∀ j, ∃ i, 1 ≤ |(g *ᵥ fun i => (a.N j i : ℝ)) i|) →
        ‖t‖ ≤ b * (1 + ‖g *ᵥ y‖) ∧ ‖y‖ ≤ b * (1 + ‖g *ᵥ y‖) := by
    refine core_arithmetic_eventually_lem_98 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (S := fun u => ∀ x ∈ a.K, ∀ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) → ∀ y, D.SchemesCurvesNs116 (a.sumDef_266 fun j => I * t j) x y →
      ‖y‖ ≤ u * (1 + ‖t‖) ∧ ‖submoduleMatrixMatrixDef_2 α *ᵥ y‖ ≤ u + ‖y‖ / R ∧ ∀ g, CoreArithmeticNs1730 D g → (∀ j, ∃ i, 1 ≤ |(g *ᵥ fun i => (a.N j i : ℝ)) i|) →
        ‖t‖ ≤ u * (1 + ‖g *ᵥ y‖) ∧ ‖y‖ ≤ u * (1 + ‖g *ᵥ y‖)) (by simp only [mk]; exact matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 B) 150) ?_ (lb 150 (by decide))
    obtain ⟨U, IsArtinGaloisEqPred1428, hU⟩ := norm_le_lem_926 a
    obtain ⟨V, PolynomialRingsNs1990, hV⟩ := norm_abs_exists_lem_4 cn a
    obtain ⟨W, hW⟩ := matrix_linear_eq_lem_3254 a (by positivity) linear_recurrence_eq_lem_486
    filter_upwards [eventually_ge_atTop U, eventually_ge_atTop V, eventually_ge_atTop W, eventually_ge_atTop (U * V)]
      with u l1 sqrtNormIntegralDef core_arithmetic_le_lem_1308 core_arithmetic_le_lem_2090 x hx t t0 y q
    have r1 : (1 : ℝ) ≤ R := Nat.one_le_cast.2 ArtinGaloisNs1956
    refine ⟨(hU _ (le_add_of_nonneg_right (norm_nonneg t)) t (fun j => ⟨t0 j, le_add_of_nonneg_of_le zero_le_one
      ((le_abs_self _).trans (norm_le_pi_norm t j))⟩) x hx y q).trans (by gcongr), (hW x hx t t0 y q).trans (add_le_add core_arithmetic_le_lem_1308 ?_),
      fun g r i => ?_⟩
    · rw [inv_mul_eq_div, Rat.cast_natCast]
      exact div_le_div_of_nonneg_left (norm_nonneg y) (by linarith) (by nlinarith)
    have v := hV x (a.matrix_linear_exists_lem_198.2 hx) t t0 y q g r i
    exact ⟨((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => (Real.norm_of_nonneg (t0 j)).trans_le (v j)).trans (by gcongr),
      (hU _ (one_le_mul_of_one_le_of_one_le PolynomialRingsNs1990 (le_add_of_nonneg_right (norm_nonneg _))) t (fun j => ⟨t0 j, v j⟩) x hx y q).trans
        ((mul_assoc _ _ _).ge.trans (by gcongr))⟩
  have G := fun γ (g : IsMatrixLinearEqPred634 D.L D.y₀ γ) x hx t t0 y q => (H x hx t t0 y q).2.2 _ (combinatorics_graph_eq_lem_176 g) fun j => matrix_linear_exists_lem_184 γ⁻¹ (a.ind.ne_zero j)
  refine ⟨fun x hx z matrix_linear_mem_lem_1776 => ?_, fun x hx t t0 y q => ⟨(H x hx t t0 y q).1, ?_⟩, fun y _ γ g ⟨t, t0, x, hx, q⟩ => ?_,
    ⟨α, ⟨iso, sq sα.al⟩, fun y ⟨t, t0, x, hx, q⟩ => (H x hx t t0 y q).2.1⟩, fun ν s => ?_⟩
  · have E := core_arithmetic_eventually_lem_98 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (S := fun u => ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ u * (z j).im) → ∃ y, D.SchemesCurvesNs116 (a.sumDef_266 z) x y)
      (by simp only [mk]; exact matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 B) 150) (by
        obtain ⟨η, val_fld_3528, O, -, o, k, -⟩ := coreArithmeticDef_1672 D 1 a a.K one_pos a.matrix_linear_exists_lem_198.1 a.matrix_linear_exists_lem_198.2
        filter_upwards [eventually_gt_atTop η⁻¹] with u l x hx z matrix_linear_mem_lem_1776
        refine k x (a.matrix_linear_exists_lem_198.2 hx) (o ⟨x, hx, rfl⟩) z fun j => lt_of_mul_lt_mul_left (lt_of_lt_of_le ?_ (matrix_linear_mem_lem_1776 j)) ((inv_pos.2 val_fld_3528).trans l).le
        linarith [(inv_lt_iff_one_lt_mul₀ val_fld_3528).1 l]) (b := (coreArithmeticDef_2880 B).convex_measure_le_lem_54 151) ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le
    have matrix_linear_ne_zero_lem_38 : ∀ j, -1 ≤ ((coreArithmeticDef_2880 B).convex_measure_le_lem_54 151 : ℝ) * (z j).im := fun j => le_trans (by
      rw [mul_neg, mul_one_div, neg_le_neg_iff]
      exact div_le_one_of_le₀ (Nat.cast_le.2 ((ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)).trans l)) b.cast_nonneg)
        (mul_le_mul_of_nonneg_left (matrix_linear_mem_lem_1776 j) (Nat.cast_nonneg _))
    obtain ⟨y, q⟩ := E x hx z matrix_linear_ne_zero_lem_38
    exact ⟨y, q, core_arithmetic_prop_lem_1082 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (S := fun p => ∀ x ∈ a.K, ∀ z : Fin a.m → ℂ, (∀ j, -1 ≤ ((coreArithmeticDef_2880 B).convex_measure_le_lem_54 151 : ℝ) * (z j).im) → ‖z‖ ≤ p.1 →
      ∀ y, D.SchemesCurvesNs116 (a.sumDef_266 z) x y → ‖y‖ ≤ p.2 ∧ ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖ ≤ p.2 ∧ 1 ≤ p.2 * ‖D.detDef_26 (D.e2 (a.sumDef_266 z)) x‖)
      (by simp only [mk]; exact polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 B) 200) (mvpoly_poly_eq_lem_4 cn a E) (fun t t' u _ l k x hx z matrix_linear_mem_lem_1776 matrix_linear_ne_zero_lem_38 => k x hx z matrix_linear_mem_lem_1776 (matrix_linear_ne_zero_lem_38.trans l))
      (lb 200 (by decide)) (norm_nonneg z) le_rfl x hx z matrix_linear_ne_zero_lem_38 le_rfl y q⟩
  · simpa only [one_mulVec] using ((H x hx t t0 y q).2.2 1 ⟨⟨by simp, by simp⟩, fun y q => by rwa [one_mulVec]⟩ fun j => by
      have := matrix_linear_exists_lem_184 1 (a.ind.ne_zero j)
      rwa [show artinGaloisDef_1108 ℝ (1 : matrixLinearDef_768 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one] at this).1
  · simpa only [arithmeticAction, mulVec_mulVec, (matrix_linear_eq_lem_8980 γ).2, one_mulVec] using (G γ g x hx t t0 _ q).2
  · have : K.LinearRecurrenceNs138 ℚ (coreArithmeticDef_2880 B) ν 0 := ⟨fun y => s y.1⟩
    exact ⟨_, ⟨(mvpolyPolyDef_12 a ν rfl).1, sq (core_arithmetic_le_lem _ 20)⟩, (mvpolyPolyDef_12 a ν rfl).2⟩

theorem combinatoricsGraphDef_36 (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (coreArithmeticDef_1672 : CombinatoricsGraphNs1064.IsAnalyticCompactExpExistsPred) {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) : MatrixLinearNs826 (IsCombinatoricsGraphLePred60 F) :=
  fun _ R _ h l _ c => sum_eq_zero_lem_174 cn coreArithmeticDef_1672 h ((core_arithmetic_le_lem_2526 g (by decide) R).trans l) c

end PureShimuraBounds.PolynomialRingsNs736.CoreArithmeticNs1906
