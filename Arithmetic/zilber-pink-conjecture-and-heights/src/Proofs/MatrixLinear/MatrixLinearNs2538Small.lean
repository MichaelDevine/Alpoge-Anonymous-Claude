import Proofs.MatrixLinear.MatrixLinearNs2538MultiplicativeSpectrumPoint

set_option autoImplicit false
set_option linter.all false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs736.MatrixLinearNs2538
open PureShimura PureShimura.L PureShimura.N.CoreArithmeticNs3758 Matrix K
open MatrixLinearNs2372 (matrixMatrixDef_80)
variable {D : PolynomialRingsNs280} {R : ℕ} (s : ArtinGaloisNs818 D R) {w : IsPolynomialRingsEqPred490 D.n ℝ} {G : CoreArithmeticNs1920 D.n ℤ}
include s
theorem small {P : matrixLinearDef_768 D.n} (p : MatrixLinearNs1282 R P) {J : Set (Fin D.n)} {𝔮 : Submodule ℝ (IsPolynomialRingsEqPred490 D.n ℝ)} (q : ∀ x, x ∈ 𝔮 ↔ ∀ i ∈ J, (artinGaloisDef_1108 ℝ P⁻¹ *ᵥ x) i = 0)
    (o : N.A.ConvexMeasureSitesNs2 𝔮 w) {V : MatrixLinearNs1520 D.n} (e : matrixLinearDef_666 V = N.A.ev w 2) : ∃ G, IsMultiplicativeSpectrumPoint (A 47 R) G (N.A.ev w 2) := by
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 s.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 s.1) D 0 := ⟨s⟩
  have : ∀ i j, CoreArithmeticNs1070 (coreArithmeticDef_2880 s.1) (P⁻¹.1 i j).natAbs 0 := fun i j => .exp_abs_eq_lem (p i j).2
  obtain ⟨π, a, b, c⟩ := matrix_linear_iff_of_submodule_lem_24 V
  have b' : ∀ x, submoduleMatrixMatrixDef_2 π *ᵥ x ∈ N.A.ev w 2 := fun x => e ▸ matrix_linear_iff_lem_1258.2 fun φ => matrix_iff_lem_134 φ π x ▸ b _
  have c' : ∀ x ∈ N.A.ev w 2, submoduleMatrixMatrixDef_2 π *ᵥ x = x := fun x m => (submodule_iff_lem_198 (W := LinearMap.eqLocus (submoduleMatrixMatrixDef_2 π).mulVecLin .id)).2
    (fun x m => (matrix_eq_lem_1592 π x).trans (congrArg matrix_linear_prop_of_prime_lem_26 (c x m))) (e.ge m)
  have d : MatrixLinearNs1698 (A 40 R) (MatrixLinearNs342 (artinGaloisDef_1108 ℝ P⁻¹) J) := by
    unfold MatrixLinearNs342 IsMatrixLinearEqZeroPred22
    exact matrix_linear_prop_lem_1002 (coreArithmeticDef_2880 s.1) 40
  have h := ((ncard_abs_exists_lem_8 (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 s.1) (absDef (coreArithmeticDef_2880 s.1) _ 40) d (x := submoduleMatrixMatrixDef_2 π) ⟨w, ⟨(q w).1 o.1, fun z m v u => N.A.submodule_matrix_mem_lem_30.1
    (o.2.1 z ((q z).2 m) v (N.A.submodule_matrix_mem_lem_30.2 u)), by rintro v _ _ _ _ rfl rfl rfl rfl; exact o.2.2 v⟩, (transpose_map ..).symm.trans (congrArg submoduleMatrixMatrixDef_2 a),
    fun x => N.A.submodule_matrix_mem_lem_30.1 (b' x), fun x m => c' x (N.A.submodule_matrix_mem_lem_30.2 m)⟩).2 (abs_eq_lem_1092 _ _)).1
  replace h := fun i j => (CoreArithmeticNs186.norm_le_lem_130 _ _ (K.P.coeff_ne_zero_lem_18 (Rat.castHom ℂ) (linear_recurrence_le_lem (h (i, j, ()))))).2.2.2.2.2.2 _ rfl
  have k : (A 45 R).factorial * A 45 R ≤ A 47 R := absDef (coreArithmeticDef_2880 s.1) (((coreArithmeticDef_2880 s.1).convex_measure_le_lem_54 45).factorial * (coreArithmeticDef_2880 s.1).convex_measure_le_lem_54 45) 47
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at h
  generalize A 45 R = r at h k
  choose f hf using fun i j => Nat.dvd_factorial (π i j).den_pos (h i j).1
  have z : matrixMatrixDef_80 (of fun i j => f i j * (π i j).num) = (r.factorial : ℝ) • submoduleMatrixMatrixDef_2 π := Matrix.ext fun i j => by
    simp only [matrixMatrixDef_80, submoduleMatrixMatrixDef_2, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul, hf i j, Rat.cast_def]
    push_cast
    field_simp
  have abelianHeightsDef_526 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 r.factorial_ne_zero
  refine ⟨of fun i j => f i j * (π i j).num, fun i j => ?_, fun x => ⟨fun m => ⟨(r.factorial : ℝ)⁻¹ • x, by
    rw [z, smul_mulVec, mulVec_smul, c' x m, smul_inv_smul₀ abelianHeightsDef_526]⟩, ?_⟩⟩
  · rw [of_apply, abs_mul, Nat.abs_cast]
    exact (mul_le_mul (Nat.cast_le.2 (Nat.le_of_dvd r.factorial_pos (Dvd.intro_left _ (hf i j).symm))) (h i j).2 (abs_nonneg _)
      (Nat.cast_nonneg _)).trans (by exact_mod_cast k)
  · rintro ⟨v, rfl⟩
    rw [z, smul_mulVec]
    exact Submodule.smul_mem _ _ (b' v)

open Complex Filter Topology
theorem matrix_linear_eq_lem_1450 : MatrixLinearNs1698 (A 99 R) fun p : ℝ × IsPolynomialRingsEqPred490 D.n ℝ => ArtinGaloisNs636 D p.1 p.2 := by
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 s.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 s.1) D 0 := ⟨s⟩
  unfold ArtinGaloisNs636
  exact polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 s.1) 99
theorem matrix_linear_eq_lem_1508 : MatrixLinearNs1698 (A 120 R) (PolynomialRingsNs8 D R) := fun w a w' a' e ⟨m, G, i, h⟩ => ⟨m, G, i, by
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_4836.coreArithmeticDef_2880 s.1
  have : complexAnalyticDef_62 (coreArithmeticDef_2880 s.1) D 0 := ⟨s⟩
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 s.1) m 0 := ⟨i.1.trans s.2.1.1⟩
  have : ∀ j, K.LinearRecurrenceNs138 ℝ (coreArithmeticDef_2880 s.1) (matrixMatrixDef_80 (G j)) 1 := fun j =>
    have : ∀ x y, CoreArithmeticNs1070 (coreArithmeticDef_2880 s.1) (G j x y).natAbs 0 := fun x y => .exp_abs_eq_lem ((i.2.choose_spec.2.2 j).choose_spec.2.1 x y)
    .polynomial_rings_eq_of_mvpoly_poly_lem_438
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 s.1) (A 99 R) 99 := ⟨le_rfl⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 s.1) (matrix_linear_eq_lem_1450 s)).comp₂ (S := fun _ => ArtinGaloisNs636 D)
  have : MatrixLinearNs1698 (A 120 R) (ConvexMeasureNs736 G) := by
    unfold ConvexMeasureNs736
    exact polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 s.1) 120
  exact this w a w' a' e h⟩
theorem SchemesCurvesNs32 {P : matrixLinearDef_768 D.n} (p : MatrixLinearNs1282 R P) {c : ℝ} (c0 : 0 < c) : ∀ᶠ ρ in atTop, ∀ y, D.PolynomialRingsNs6 P c y → PolynomialRingsNs8 D (A 47 R) (ρ, y) := by
  obtain ⟨𝒞, -, fin, h⟩ := CombinatoricsGraphNs1064.B.SurjStruct4 {y | D.PolynomialRingsNs6 P c y} Set.univ (fun ρ : ℝ => {y | PolynomialRingsNs8 D (A 47 R) (ρ, y)}) fun 𝒰 hS => by
    obtain ⟨J, 𝔮, m, w, S, C, B, a1, a2, a3, polynomial_rings_le_lem_1128, polynomial_rings_le_lem_1056, polynomial_rings_exists_lem_148, a7⟩ := submodule_iff_lem_16 P c0 𝒰 hS
    choose G hG using fun o => small s p a1 (polynomial_rings_le_lem_1128 o).1 (polynomial_rings_le_lem_1128 o).2.2.choose_spec
    choose σ hσ using fun j => ((hG (some j)).2 _).1 (polynomial_rings_le_lem_1056 j).1
    choose ε ε0 hε using fun j => Metric.eventually_nhds_iff.1 ((Continuous.tendsto' (f := (matrixMatrixDef_80 (G (some j))).mulVec)
      (matrixMatrixDef_80 _).mulVecLin.continuous_of_finiteDimensional _ _ (hσ j)).eventually (polynomial_rings_le_lem_1056 j).2)
    obtain ⟨ρ, r1, r2⟩ := ((eventually_ge_atTop B).and (eventually_all.2 fun j => (eventually_ge_atTop ‖σ j‖).and
      (eventually_gt_atTop (ε j)⁻¹))).exists
    refine ⟨ρ, trivial, a7.mono fun y ⟨x, m, l, t, t0, tr⟩ => ⟨_, fun j => G (some j), ⟨a2, _, a3, ⟨_, hG _⟩, fun j => ⟨_, (polynomial_rings_le_lem_1128 _).2.1, hG _⟩⟩,
      x, σ, t, ⟨m, l.trans r1⟩, fun j => ⟨t0 j, fun i => (norm_le_pi_norm (σ j) i).trans (r2 j).1⟩, by simpa only [hσ] using tr,
      fun τ v k x m => (polynomial_rings_exists_lem_148 _ (fun j => matrixMatrixDef_80 (G (some j.1)) *ᵥ v j) τ (fun j => hε _ ((dist_pi_lt_iff (ε0 _)).2 fun i => ?_) (((hG _).2 _).2 ⟨_, rfl⟩)) (fun j => (k j).1) x m).imp
        fun _ q => ⟨q.1, q.2.trans r1⟩⟩⟩
    have a := (k j).2 i
    have b := (inv_pos.2 (ε0 j.1)).trans (r2 _).2
    rw [abs_mul, abs_of_pos b, ← le_div_iff₀' b, one_div] at a
    exact a.trans_lt ((inv_lt_comm₀ (ε0 _) b).1 (r2 _).2)
  obtain ⟨B, hB⟩ := fin.bddAbove
  exact (eventually_ge_atTop B).mono fun ρ l y r =>
    let ⟨_, a, m, G, i, k⟩ := h y r; ⟨m, G, i, k.up ((hB a).trans l)⟩
end PureShimuraBounds.PolynomialRingsNs736.MatrixLinearNs2538
