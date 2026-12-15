import Proofs.ArtinGalois.ArtinGaloisNs2080CoreArithmeticNs2466
import Proofs.PolynomialRings.MatrixLinearNs2338LogHeightFinrank

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2080.CoreArithmeticNs16
open Matrix Complex MvPolynomial PureShimura PureShimura.PolynomialRingsNs280 PureShimura.H PureShimura.H.ArtinGaloisNs2130 PureShimura.H.PolynomialRingsNs296 PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P ArtinGaloisNs2270
open PureShimura.ArtinGaloisNs2080 hiding PolynomialRingsNs410
open PureShimura.ArtinGaloisNs2080.MatrixLinearNs2338 (log_height_finrank_le_lem combinatorics_graph_iff_lem_6 polynomial_rings_eq_lem_5802 complex_analytic_mem_lem)
open PureShimuraBounds.H (Le)
open MatrixLinearNs2372.CurveReduction (mvpolyPolyDef_146)
open scoped IntermediateField

theorem artin_galois_le_lem_1890 {K : Type} [CommRing K] {R R' : ℕ} {z : K} (h : PureShimuraBounds.PolynomialRingsNs410 R z) (e : R ≤ R') : PureShimuraBounds.PolynomialRingsNs410 R' z :=
  h.imp fun _ a => ⟨a.1, a.2.1.trans e, fun i => (a.2.2.1 i).trans (Int.ofNat_le.2 e), a.2.2.2⟩
theorem artin_galois_le_lem_2014 {α : Type} [MatrixLinearNs44 ℂ α] {R R' : ℕ} {S : α → Prop} (e : R ≤ R') (h : IsArtinGaloisEqPred1512 R S) : IsArtinGaloisEqPred1512 R' S := fun w a w' a' q =>
  h w a w' a' fun P Q p p' => q P Q ⟨p.1.trans e, fun m => artin_galois_le_lem_1890 (p.2 m) e⟩ ⟨p'.1.trans e, fun m => artin_galois_le_lem_1890 (p'.2 m) e⟩
theorem artin_galois_le_lem_514 {D : PolynomialRingsNs280} {R R' : ℕ} (h : ArtinGaloisNs818 D R) (e : R ≤ R') : ArtinGaloisNs818 D R' :=
  ⟨h.1.trans e, ⟨h.2.1.1.trans e, fun i j k => (h.2.1.2 i j k).trans (Int.ofNat_le.2 e)⟩, fun i => artin_galois_le_lem_1890 (h.2.2 i) e⟩
theorem artin_galois_le_lem_2838 {D : PolynomialRingsNs280} {R R' : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (h : PolynomialRingsNs1402.CoreArithmeticNs782 D R y) (e : R ≤ R') : PolynomialRingsNs1402.CoreArithmeticNs782 D R' y := ⟨h.1, fun i => artin_galois_le_lem_1890 (h.2 i) e⟩
theorem artin_galois_le_lem_902 {R R' : ℕ} (e : R ≤ R') : MvpolyPolyStruct378 R ≤ MvpolyPolyStruct378 R' := IntermediateField.adjoin.mono _ _ _ fun _ h => artin_galois_le_lem_1890 h e
theorem artin_galois_le_lem_3232 {n : ℕ} {K K' : AlgClosureLoc10} {q : ℕ} {α g : CoreArithmeticNs1920 n ℚ} (h : PolynomialRingsNs64 K q α g) (e : K ≤ K') : PolynomialRingsNs64 K' q α g := fun v μ u =>
  (h v μ u).imp fun _ h => ⟨⟨e h.1.1, h.1.2⟩, h.2⟩
theorem mono_abs_le_lem_2 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (i : ℕ) : ∀ x, PureShimuraBounds.A (9 * i) x ≤ F^[i] x := by
  induction i with
  | zero => exact fun _ => le_rfl
  | succ i h => exact fun x => by rw [Function.iterate_succ_apply', mul_add, add_comm, ← core_arithmetic_le_lem_2860]; exact (g.le _).trans (g.mono (h x))
theorem mono_le_lem_108 (j : ℕ) : Monotone (PureShimuraBounds.A j) := (ack_mono_right 6).iterate j
theorem artin_galois_le_lem_3326 {F : ℕ → ℕ} (g : PolynomialRingsNs712 F) (R a : ℕ) (h : a ≤ PureShimuraBounds.A 325 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R)))) : a ≤ IsCombinatoricsGraphLePred60 F R := by
  have absDef_184 : id ≤ F := fun x => (IsIdealAbsExistsPred le_rfl).trans (g.le x)
  have h1 : PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R) ≤ F^[16] R :=
    (core_arithmetic_le_lem_2860 (j := 80) (k := 60) (R := R)).trans_le ((core_arithmetic_le_lem_5182 (by decide : 80 + 60 ≤ 9 * 16)).trans (mono_abs_le_lem_2 g 16 R))
  have h2 : F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R)) ≤ F^[17] R := (g.mono h1).trans_eq (Function.iterate_succ_apply' F 16 R).symm
  calc a ≤ PureShimuraBounds.A 325 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := h
    _ ≤ PureShimuraBounds.A (9 * 37) (F^[17] R) := (core_arithmetic_le_lem_5182 (by decide)).trans (mono_le_lem_108 _ h2)
    _ ≤ F^[37] (F^[17] R) := mono_abs_le_lem_2 g 37 _
    _ = F^[54] R := (Function.iterate_add_apply F 37 17 R).symm
    _ ≤ F^[99] R := Function.monotone_iterate_of_id_le absDef_184 (by decide : 54 ≤ 99) R
theorem artin_galois_le_lem_2290 {Z c1 q n : ℕ} (ArtinGaloisNs2428 : 2 ≤ Z) (h : q ≤ Z ^ c1) : (3 * q ^ 3) ^ n ≤ Z ^ ((3 * c1 + 2) * n) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ n
  have : 4 ≤ Z ^ 2 := by nlinarith
  calc 3 * q ^ 3 ≤ Z ^ 2 * (Z ^ c1) ^ 3 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h 3)
    _ = Z ^ (3 * c1 + 2) := by ring
theorem artin_galois_le_lem_2006 {Z c1 q c0 : ℕ} (ArtinGaloisNs2428 : 2 ≤ Z) (h : q ≤ Z ^ c1) : (q + 2) ^ c0 ≤ Z ^ ((c1 + 2) * c0) := by
  rw [pow_mul]
  refine Nat.pow_le_pow_left ?_ c0
  have h1 : 1 ≤ Z ^ c1 := Nat.one_le_pow _ _ (by omega)
  have h4 : 4 ≤ Z ^ 2 := by nlinarith
  have := Nat.mul_le_mul_left (Z ^ c1) h4
  calc q + 2 ≤ Z ^ c1 * Z ^ 2 := by linarith
    _ = Z ^ (c1 + 2) := (pow_add ..).symm

theorem combinatorics_graph_eq_lem_5776 (kf : PureShimuraBounds.ArtinGaloisNs2080.IsGaloisExistsPred2) (core : PureShimuraBounds.ArtinGaloisNs2080.IsPolynomialRingsLePred174) (polynomial_rings_le_lem_176 : PureShimuraBounds.ArtinGaloisNs2080.IsSumLtPred2) (convexMeasureDef_860 : PureShimuraBounds.ArtinGaloisNs2080.IsPolynomialRingsExistsPred296) (ExpStruct28 : PureShimuraBounds.ArtinGaloisNs2080.IsCardExistsPred134)
    (lv : PureShimura.F.CanonicalHeights) (cn : PureShimura.CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (m0 : PureShimura.MatrixLinearNs806.MatrixLinearNs14) (pc : PureShimura.MatrixLinearNs806.TensorLiouvilleNs122) (hk : PureShimura.MatrixLinearNs806.IsMatrixLinearExistsPred430) (cos : PureShimura.ArtinGaloisNs2080.MeasurableSubmoduleStruct4) (artin_galois_eq_lem_8370 : PureShimura.ArtinGaloisNs2080.IsPolynomialRingsEqPred850)
    (convexMeasureDef_462 : PureShimura.ArtinGaloisNs2080.IsPolynomialRingsEqPred1560) (mvpoly_poly_le_lem_86 : PureShimura.ArtinGaloisNs2080.ConvexMeasureNs2218) (sep : PureShimura.ArtinGaloisNs2080.IsPolyCoeffNatDegNeZeroPred8) : PureShimuraBounds.ArtinGaloisNs2080.IsMatrixLinearExistsPred296 := by
  intro F diffOnDiffProdDef D C R ⟨sd, gen, h_step_hyp_55988, supp_coeff_eq_lem_16, c, k, z, y, w, sz, matrixLinearDef_1020, cm, polynomial_rings_eq_of_mvpoly_poly_lem_1356⟩
  have B : ContainsSpecialLinear R := sd.1
  obtain ⟨-, -, -, ζ, h_step_hyp_20382, h_eq_hyp_7378, h_step_hyp_7094⟩ := kf R B
  have hasDerivDef_8 : IsArtinGaloisMemPred14 C ζ := ⟨h_eq_hyp_7378, by rw [h_step_hyp_7094]; exact IntermediateField.subset_adjoin ℚ _ h_step_hyp_55988⟩
  have G := convexMeasureDef_860 D C c k w R z ζ matrixLinearDef_1020 hasDerivDef_8 h_step_hyp_7094.ge
  obtain ⟨N₀, hN, Δ, MatrixLinearNs996, core⟩ := core D R y cm.1.1 sd gen cm.2
  have e1 : R ≤ PureShimuraBounds.A 60 R := IsIdealAbsExistsPred le_rfl
  obtain ⟨α, ⟨q₀, hq₀, h_abs_lt_hyp_14, dα⟩, h_step_hyp_45966, h_step_hyp_43008, c1, hc1, polynomial_rings_le_lem_176⟩ := polynomial_rings_le_lem_176 D (PureShimuraBounds.A 60 R) y N₀ (artin_galois_le_lem_514 sd e1) (artin_galois_le_lem_2838 cm e1) MatrixLinearNs996 hN
  have e2 : PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R) ≤ F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R)) := (IsIdealAbsExistsPred le_rfl).trans (diffOnDiffProdDef.le _)
  have coreArithmeticDef_1016 : R ≤ F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R)) := (IsIdealAbsExistsPred (IsIdealAbsExistsPred le_rfl)).trans e2
  have ke : MvpolyPolyStruct378 (PureShimuraBounds.A 60 R) ≤ MvpolyPolyStruct378 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := artin_galois_le_lem_902 ((IsIdealAbsExistsPred le_rfl).trans e2)
  have matrixDetDef_42 : CoreArithmeticNs598 C c k (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) ζ z y α :=
    ⟨⟨artin_galois_le_lem_514 sd coreArithmeticDef_1016, artin_galois_le_lem_2838 cm coreArithmeticDef_1016, fun i j => artin_galois_le_lem_1890 (h_step_hyp_45966 i j) e2, sz.trans coreArithmeticDef_1016⟩,
      ⟨G, matrixLinearDef_1020.1, fun I => (matrixLinearDef_1020.2 I).imp fun _ h => ⟨h.1, fun ν => artin_galois_le_lem_1890 (h.2.1 ν) coreArithmeticDef_1016, h.2.2⟩⟩, h_step_hyp_43008,
      polynomial_rings_eq_of_mvpoly_poly_lem_1356 _ (IsIdealAbsExistsPred (IsIdealAbsExistsPred le_rfl)) q₀ hq₀ α h_abs_lt_hyp_14 dα h_step_hyp_45966⟩
  obtain ⟨c0, hc0, ExpStruct28⟩ := ExpStruct28 D C c k w _ ζ z y α matrixDetDef_42 (artin_galois_le_lem_2014 coreArithmeticDef_1016 supp_coeff_eq_lem_16)
  have polynomial_rings_eq_lem_4016 : ContainsSpecialLinear (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := (artin_galois_le_lem_514 sd coreArithmeticDef_1016).1
  have linear_recurrence_eq_lem_486 : c1 ≤ PureShimuraBounds.A 320 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := IsIdealAbsExistsPred (hc1.trans e2)
  have combinatoricsGraphDef_234 : D.n ≤ PureShimuraBounds.A 320 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := IsIdealAbsExistsPred (sd.2.1.1.trans coreArithmeticDef_1016)
  have t1 : 3 * c1 + 2 ≤ PureShimuraBounds.A 322 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := ad polynomial_rings_eq_lem_4016 (core_arithmetic_le_lem_90 polynomial_rings_eq_lem_4016 (IsAbelianHeightsLePred24 polynomial_rings_eq_lem_4016 (by decide)) linear_recurrence_eq_lem_486) (IsAbelianHeightsLePred24 polynomial_rings_eq_lem_4016 (by decide))
  have t2 : D.n ^ 2 ≤ PureShimuraBounds.A 321 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := tensorPower polynomial_rings_eq_lem_4016 combinatoricsGraphDef_234 (IsAbelianHeightsLePred24 polynomial_rings_eq_lem_4016 (by decide))
  have matrix_linear_le_lem_2088 : (3 * c1 + 2) * D.n ^ 2 ≤ PureShimuraBounds.A 323 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := core_arithmetic_le_lem_90 polynomial_rings_eq_lem_4016 t1 (up t2)
  have matrix_linear_lt_lem_352 : (c1 + 2) * c0 ≤ PureShimuraBounds.A 322 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) := core_arithmetic_le_lem_90 polynomial_rings_eq_lem_4016 (ad polynomial_rings_eq_lem_4016 linear_recurrence_eq_lem_486 (IsAbelianHeightsLePred24 polynomial_rings_eq_lem_4016 (by decide))) (up hc0)
  have matrix_linear_eq_lem_12402 : (3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1 ≤ PureShimuraBounds.A 325 (F (PureShimuraBounds.A 80 (PureShimuraBounds.A 60 R))) :=
    ad polynomial_rings_eq_lem_4016 (ad polynomial_rings_eq_lem_4016 matrix_linear_le_lem_2088 (up matrix_linear_lt_lem_352)) (up linear_recurrence_eq_lem_486)
  have artinGaloisDef_324 : Fintype.card (MatrixLinearNs1568 C c) = C.r 3 ^ (c.N + 1) * ((c.N + 1) * C.r 3) := by simp [MatrixLinearNs1568]
  have m1 : Fintype.card (MatrixLinearNs1568 C c) ≤ PureShimuraBounds.A 3 R := by
    have r1 : C.r 3 ≤ PureShimuraBounds.A 1 R := IsIdealAbsExistsPred (by omega)
    have n1 : c.N + 1 ≤ PureShimuraBounds.A 1 R := ad B (IsIdealAbsExistsPred (by omega)) (IsAbelianHeightsLePred24 B (by decide))
    rw [artinGaloisDef_324]; exact core_arithmetic_le_lem_90 B (tensorPower B r1 n1) (up (core_arithmetic_le_lem_90 B n1 r1))
  refine ⟨ζ, artin_galois_le_lem_1890 h_step_hyp_20382 (artin_galois_le_lem_3326 diffOnDiffProdDef R _ ((mono_le_lem_108 1 coreArithmeticDef_1016).trans (core_arithmetic_le_lem_5182 (by decide)))), hasDerivDef_8, Fintype.card (MatrixLinearNs1568 C c),
    artin_galois_le_lem_3326 diffOnDiffProdDef R _ (m1.trans ((mono_le_lem_108 3 coreArithmeticDef_1016).trans (core_arithmetic_le_lem_5182 (by decide)))), _, artin_galois_le_lem_3326 diffOnDiffProdDef R _ matrix_linear_eq_lem_12402, fun Z N ArtinGaloisNs2428 n0 h_step_hyp_61738 => ?_⟩
  obtain ⟨l, q, O, lp, PolynomialRingsNs1146, idealNormIdealDiscrDef_2, lq, q0, h_step_hyp_48730, polynomial_rings_eq_lem_1228, finrank_log_ne_zero_of_inf_place_lem, fl⟩ := polynomial_rings_le_lem_176 Z N ArtinGaloisNs2428 n0 h_step_hyp_61738
  obtain ⟨r, p, abelianHeightsDef_526, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := ExpStruct28 q q0
  obtain ⟨_, -, -, cos⟩ := cos D q q0
  have MatrixLinearSysNs : 1 ≤ Z := by omega
  have mvpoly_poly_eq_lem_1986 : (3 * q ^ 3) ^ D.n ^ 2 ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (artin_galois_le_lem_2290 ArtinGaloisNs2428 h_step_hyp_48730).trans (Nat.pow_le_pow_right MatrixLinearSysNs ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have polynomial_rings_eq_lem_4406 : (q + 2) ^ c0 ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (artin_galois_le_lem_2006 ArtinGaloisNs2428 h_step_hyp_48730).trans (Nat.pow_le_pow_right MatrixLinearSysNs ((Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))
  have polynomial_rings_eq_lem_3516 : l ≤ Z ^ ((3 * c1 + 2) * D.n ^ 2 + (c1 + 2) * c0 + c1) :=
    (Nat.le_of_dvd q0 lq).trans (h_step_hyp_48730.trans (Nat.pow_le_pow_right MatrixLinearSysNs (Nat.le_add_left c1 _)))
  have aut := fun γ h => (((lv D 3).1 γ).1 h).1
  have matrix_linear_eq_zero_of_norm_lem_2 : ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ x ∈ D.X, ∀ i, C.θ 3 (arithmeticAction γ x) i = D.detDef_26 (IsAbsPropPred2 D γ) x ^ k * C.θ 3 x i := fun γ a x b i =>
    mul_one k ▸ ((w.2 1 fun y => C.θ 3 y i).2 ⟨X i, isHomogeneous_X _ _, fun _ _ => (eval_X _).symm⟩).2 γ a x b
  generalize hj : (c.N + 1) * k + 1 = j at p2
  have matrix_linear_exists_of_finrank_matrix_lem : ∀ α, D.MatrixLinearNs62 D α → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, ∀ a, ∀ x ∈ D.X, r * (z * matrix_det_ne_zero_of_lin_indep_lem_4 C c k α a (arithmeticAction γ x)) =
      (D.detDef_26 (IsAbsPropPred2 D γ) x ^ k) ^ j * (r * (z * matrix_det_ne_zero_of_lin_indep_lem_4 C c k (α * submoduleDef_162 γ) a x)) := fun α i γ g a x b => by
    have := (schemesCurvesDef_654 cn (aut γ g) b).1
    rw [((mvpoly_poly_le_lem_86 D C c k w α i a).2 γ g x b).2, CombinatoricsGraphNs1064.idealIdealDef, hj, pow_mul]
    field_simp
  obtain ⟨𝒜, h𝒜⟩ : ∃ 𝒜 : Set (CoreArithmeticNs1920 D.n ℚ), ∀ α, α ∈ 𝒜 ↔ complexAnalyticDef_62 D q α ∧ ∀ a, ∀ x ∈ D.X,
    p.eval₂ (mvpolyPolyDef_146 (C.θ 3 x)) (r * (z * matrix_det_ne_zero_of_lin_indep_lem_4 C c k α a x)) = 0 := ⟨setOf _, fun _ => Iff.rfl⟩
  have h_mem_hyp_1466 : ∀ α ∈ 𝒜, ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 3, α * submoduleDef_162 γ ∈ 𝒜 := fun α h γ g => (h𝒜 _).2 ⟨(cos α ((h𝒜 α).1 h).1).2 γ g, fun a x b => by
    have := ((h𝒜 α).1 h).2 a _ (polynomial_rings_mem_lem_578 (aut γ g) b)
    rw [matrix_linear_exists_of_finrank_matrix_lem α ((h𝒜 α).1 h).1.1.1 γ g a x b, log_height_finrank_le_lem p2 (matrix_linear_eq_zero_of_norm_lem_2 γ g x b)] at this
    exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ (pow_ne_zero _ (schemesCurvesDef_654 cn (aut γ g) b).1))⟩
  refine ⟨l, lp, PolynomialRingsNs1146, polynomial_rings_eq_lem_3516, idealNormIdealDiscrDef_2, convexMeasureDef_462 D C ζ l q j _ 𝒜 _ (fun α a x => r * (z * matrix_det_ne_zero_of_lin_indep_lem_4 C c k α ((Fintype.equivFin _).symm a) x))
    ⟨⟨q0, lq, mvpoly_poly_eq_lem_1986⟩, fun α h => ⟨((h𝒜 α).1 h).1, fun a => (CoreArithmeticNs3660 D).smul_mem ((CoreArithmeticNs3660 D).smul_mem
      (mvpoly_poly_le_lem_86 D C c k w α ((h𝒜 α).1 h).1.1.1 _).1 z) (r : ℂ)⟩, fun α h γ g => ⟨h_mem_hyp_1466 α h γ g, fun a x b => ⟨?_, fun i => ?_⟩⟩,
    fun σ x x' u e mk α h => ?_, ⟨p, PolynomialRingsNs2178.polynomial_rings_eq_lem_1980 p1 polynomial_rings_eq_lem_4406, fun α h i x b t a => ?_⟩, fun α h β h' x b e => ?_, fun v a b d e => ?_⟩⟩
  · rw [((mvpoly_poly_le_lem_86 D C c k w α ((h𝒜 α).1 h).1.1.1 _).2 γ g x b).1]
  · rw [matrix_linear_exists_of_finrank_matrix_lem α ((h𝒜 α).1 h).1.1.1 γ g _ x b, matrix_linear_eq_zero_of_norm_lem_2 γ g x b]; ring
  · obtain ⟨d, h⟩ := (h𝒜 α).1 h
    obtain ⟨x'', v, mk', -⟩ := (C.ex 3 σ three_pos dvd_rfl (artin_galois_eq_lem_9588 G.1 e)).1 _ (d.1.1.2.2.2 x (C.wf _ _ _ _ mk).1)
    obtain ⟨β, i, abs_exists_lem_148, -, un⟩ := hk D D _ _ σ α x x' x'' u v (pc D D C C) d.1.1 mk mk'
    obtain ⟨M, M0, un⟩ := un 1 one_pos
    have g := G.2.2 σ u α β M e d.1.1 i M0 fun a b m => (un a b m).imp fun _ => And.left
    rw [hj] at g
    obtain ⟨⟨u', -, coreArithmeticDef_1202, core_arithmetic_iff_lem_206⟩, -, -, deriv_norm_integral_le_lem_2⟩ := m0 D (MatrixLinearNs806.matrixLinearDef_1564 C) σ x x' u mk
    refine ⟨β, (h𝒜 β).2 ⟨artin_galois_eq_lem_8370 D C σ _ _ u _ _ v α β q mk mk' abs_exists_lem_148 i d, fun a t b => ?_⟩, ⟨_, _, v, mk', abs_exists_lem_148⟩, fun i a => ?_⟩
    · have LinearRecurrenceNs110 := mul_pos three_pos M0
      obtain ⟨t', m⟩ := (MatrixLinearNs806.matrixLinearDef_1564 C).tot (3 * M) _ _ _ u' LinearRecurrenceNs110 (dvd_mul_right _ _) coreArithmeticDef_1202 t b
      obtain ⟨s, -, s1, s2⟩ := g t' t ((deriv_norm_integral_le_lem_2 _ _ _ LinearRecurrenceNs110 (dvd_mul_right _ _) ((core_arithmetic_iff_lem_206 _ LinearRecurrenceNs110 _ _).2 m)).1 M (dvd_mul_left _ _))
      have := congrArg σ.toRingHom (h a t' (m.elim fun _ m => (C.wf _ _ _ _ m.1).2.1))
      rw [Polynomial.hom_eval₂, map_mul, map_natCast, map_zero, show σ.toRingHom.comp (mvpolyPolyDef_146 (C.θ 3 t')) = mvpolyPolyDef_146 fun i => σ (C.θ 3 t' i) from
        RingHom.ext (matrix_linear_eq_lem_3166 σ.toRingHom _)] at this
      rw [s2, mul_left_comm, log_height_finrank_le_lem p2 (t' := C.θ 3 t) (t := fun i => σ (C.θ 3 t' i)) fun i => (s1 i).1]
      exact mul_eq_zero_of_right _ this
    · obtain ⟨s, s0, s1, s2⟩ := g x x' ⟨u, mk, fun _ _ => by simp⟩
      rw [s2, show C.θ 3 x' i = s * σ (C.θ 3 x i) from (s1 i).1, mul_pow, mul_left_comm (r : ℂ) (s ^ j),
        mul_div_mul_left _ _ (pow_ne_zero _ s0), map_div₀, map_mul, map_natCast, map_pow]
  · rw [div_eq_inv_mul, ← inv_pow, log_height_finrank_le_lem p2 (t := C.θ 3 x) (t' := MatrixLinearNs2372.F.linear_recurrence_le_lem (C.θ 3) i x) fun _ => div_eq_inv_mul _ _, ((h𝒜 α).1 h).2 _ x b, mul_zero]
  · exact sep D C c k w q α β ((h𝒜 α).1 h).1 ((h𝒜 β).1 h').1 x b fun a => by
      simpa [abelianHeightsDef_526.ne', G.2.1] using e (Fintype.equivFin _ a)
  have lt := combinatorics_graph_iff_lem_6 lp polynomial_rings_eq_lem_1228
  have mvpolyPolyDef_976 := Int.natCast_dvd_natCast.2 lq
  refine fun i j => (lt _).1 (core O v finrank_log_ne_zero_of_inf_place_lem (((O.valuation_le_one_iff _).2 (intCast_mem O _)).eq_or_lt.resolve_right fun h =>
    (Nat.prime_iff_prime_int.1 lp).not_unit (a.isUnit_of_dvd' ((lt _).1 h) mvpolyPolyDef_976)) (fun a i j => (lt _).2 (mvpolyPolyDef_976.trans (b a i j)))
    (fun a h i => (lt _).2 (mvpolyPolyDef_976.trans (d a h i))) (fun δ _ σ i j => ?_) i j)
  obtain ⟨g, g1, ⟨g2, coreArithmeticDef_2922⟩, coreArithmeticDef_2204⟩ := fl σ
  obtain ⟨s, hs⟩ := e _ (h_mem_hyp_1466 g ((h𝒜 g).2 ⟨g1, core_arithmetic_ne_zero_lem_70 g g1 ⟨g2, artin_galois_le_lem_3232 coreArithmeticDef_2922 ke⟩⟩) _ (inv_mem δ.2))
  have submoduleDef_176 : ∀ γ, (IsAbsPropPred2 D γ).map σ = IsAbsPropPred2 D γ := fun γ => Matrix.ext fun _ _ => map_intCast σ _
  rw [polynomial_rings_eq_lem_5802 cn (aut _ δ.2), Matrix.map_mul, Matrix.map_mul, submoduleDef_176, submoduleDef_176]
  exact complex_analytic_mem_lem ((isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 (linearIndependent_iff_card_eq_finrank_span.2
    ((Fintype.card_fin _).trans (g1.1.1.1.symm.trans (rank_eq_finrank_span_row g)))))) hs coreArithmeticDef_2204 i j

end PureShimuraBounds.ArtinGaloisNs2080.CoreArithmeticNs16
