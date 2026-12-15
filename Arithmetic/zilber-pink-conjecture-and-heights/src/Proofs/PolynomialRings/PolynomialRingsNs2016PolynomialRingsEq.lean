import Proofs.PolynomialRings.PolynomialRingsNs2016ComplexAnalyticLe

set_option autoImplicit false
noncomputable section
namespace PureShimuraBounds.PolynomialRingsNs120.PolynomialRingsNs2016
open PureShimura PureShimura.PolynomialRingsNs280 Matrix MvPolynomial Complex Filter Topology
open scoped Real
variable {D : PolynomialRingsNs280} {a b r q m M R R' : ℕ} {y : V a → IsPolynomialRingsEqPred490 D.n ℝ} {T : Fin a → matrixLinearDef_768 D.n} {O : Set (IsPolynomialRingsEqPred490 D.n ℝ)} {ψ : IsPolynomialRingsEqPred490 D.n ℝ → V r}
  {G : IsPolynomialRingsEqPred490 D.n ℝ → matrixDef_346 D.n q} {G' : IsPolynomialRingsEqPred490 D.n ℝ → matrixDef_346 q D.n} {S₀ : CombinatoricsGraphNs978 q} {S₁ : matrixDef_346 q D.n} {φ : V a → V r} {f : V a → V m} {ι : Fin r → Fin m}

theorem polynomial_rings_eq_lem_6666 (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (p : ConvexMeasureNs2114 M y T) {z : V a} (u : z ∈ IsPolynomialRingsExistsPred124 1 a) {g : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} (h : MatrixLinearNs826.IsMatrixLinearEventuallyPred26 D g (y z)) :
    AnalyticAt ℂ (fun w => g (y w)) z := analytic_exists_lem_6 c ((complex_analytic_le_lem_4.eventually_mem u).mono fun _ v => p.2.1 v) (p.2.2.1 z u) h

theorem polynomial_rings_eq_lem_3536 (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (p : ConvexMeasureNs2114 M y T) (e : ∀ z ∈ IsPolynomialRingsExistsPred124 1 a, y z ∈ O) (fr : MatrixLinearNs718 D M b O ψ G G' S₀ S₁)
    (hT : ∀ j, (CombinatoricsGraphNs1064.IsAbsPropPred2 D (T j) - 1) ^ 3 = 0 ∧ MatrixLinearNs1282 R (T j)) (d : a ≤ R ∧ D.n ≤ R ∧ q ≤ R)
    (matrixLinearDef_1292 : ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, (∀ j, |(z j).re| ≤ 1) → tensorPower b (‖y z‖ + ‖ψ (y z)‖) ≤ R * Real.exp (R * ∑ j, ((z j).im + 1))) :
    TensorLiouvilleNs16 R (fun z => G (y z)) (fun z => G' (y z)) fun j => CombinatoricsGraphNs1064.IsAbsPropPred2 D (T j) where
  dim := d
  matrix_linear_eq_lem_6810 i k := ⟨fun z u => polynomial_rings_eq_lem_6666 c p (lin_indep_iff_of_mvpoly_poly_lem u) (fr.artin_galois_prop_lem_1672.2 _ (e z (lin_indep_iff_of_mvpoly_poly_lem u)) i k).1, fun z u => polynomial_rings_eq_lem_6666 c p (lin_indep_iff_of_mvpoly_poly_lem u) (fr.artin_galois_prop_lem_1672.2 _ (e z (lin_indep_iff_of_mvpoly_poly_lem u)) i k).2⟩
  threeSiteGhzOrWittVar j := ⟨(hT j).1, fun l => ((p.2.2.2 j).2.1 l).units_val.map (Int.castRingHom ℂ).mapMatrix, fun i k =>
    (Complex.norm_intCast ((T j).1 i k)).trans_le (by exact_mod_cast ((hT j).2 i k).1)⟩
  convex_measure_exists_lem_240 z u := ⟨(fr.fl _ (e z (lin_indep_iff_of_mvpoly_poly_lem u))).1, fun j => by
    simp only [(p.2.2.2 j).2.2 z (lin_indep_iff_of_mvpoly_poly_lem u)]
    exact fr.inv _ (p.2.2.2 j).1 (hT j).1 _ (e z (lin_indep_iff_of_mvpoly_poly_lem u))⟩
  matrixLinearDef_1292 z u v i k := (fr.matrixLinearDef_1292 _ (e z (lin_indep_iff_of_mvpoly_poly_lem u)) i k).imp (·.trans (matrixLinearDef_1292 z u v)) (·.trans (matrixLinearDef_1292 z u v))

theorem core_arithmetic_eq_lem_18476 (c : ComplexAnalyticNs6.ComplexAnalyticNs30 D) (p : ConvexMeasureNs2114 M y T) (e : ∀ z ∈ IsPolynomialRingsExistsPred124 1 a, y z ∈ O) (fr : MatrixLinearNs718 D M b O ψ G G' S₀ S₁) (mvpoly_poly_eq_lem_1152 : PolynomialRingsNs1072 R (MatrixLinearNs1610 1000 a) f)
    (hι : ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, ∀ k, ψ (y z) k = f (complexAnalyticDef_42 z) (ι k)) (l : 1 + R + b ≤ R') :
    WittSubspaceNs1120 R' (fun z => Fin.append (f (complexAnalyticDef_42 z)) (complexAnalyticDef_42 z)) fun z => G (y z) := fun j => by
  obtain ⟨Ω, d, h⟩ := fr.deriv_sum_eq_of_coeff_lem
  refine ⟨fun z => ∑ t, (2 * π * I * (complexAnalyticDef_42 z j * fderiv ℂ f (complexAnalyticDef_42 z) (Pi.single j 1) (ι t))) • (Ω t).map (eval (ψ (y z))),
    fun i k => ?_, fun z u i k => ?_⟩
  · refine (CoreArithmeticNs226.core_arithmetic_prop_lem_8 (u := fun t z => 2 * π * I * (complexAnalyticDef_42 z j * fderiv ℂ f (complexAnalyticDef_42 z) (Pi.single j 1) (ι t)) * eval (ψ (y z)) (Ω t i k))
      Finset.univ fun t _ => ?_).congr fun z _ => Matrix.sum_apply ..
    exact ((((CoreArithmeticNs226.matrix_linear_prop_lem_36 (g := (complexAnalyticDef_42 · j)) ⟨Fin.natAdd m j, fun z _ => (Fin.append_right (f (complexAnalyticDef_42 z)) (complexAnalyticDef_42 z) j).symm⟩).mul
      (((mvpoly_poly_eq_lem_1152.2 (ι t) j).pull abs_exists_lem_26).ext fun i => ⟨Fin.castAdd a i, fun z _ => (Fin.append_left (f (complexAnalyticDef_42 z)) (complexAnalyticDef_42 z) i).symm⟩)).matrix_det_eq_zero_lem_2 _).mul
      (CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (u := fun z => ψ (y z)) (d t i k) fun s => CoreArithmeticNs226.matrix_linear_prop_lem_36 ⟨Fin.castAdd a (ι s), fun z u =>
        (hι z u s).trans (Fin.append_left (f (complexAnalyticDef_42 z)) (complexAnalyticDef_42 z) _).symm⟩)).mono (by omega)
  · have n : AnalyticAt ℂ (fun w : ℂ => z + w • (Pi.single j 1 : V a)) 0 := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
    have z0 : z + (0 : ℂ) • (Pi.single j 1 : V a) = z := by simp
    have ev : ∀ᶠ w : ℂ in 𝓝 0, z + w • (Pi.single j 1 : V a) ∈ IsPolynomialRingsExistsPred124 (3 / 4) a :=
      n.continuousAt.eventually (complex_analytic_le_lem_4.eventually_mem (Set.mem_of_eq_of_mem z0 u))
    have linear_recurrence_eq_lem_486 := h (fun w => y (z + w • Pi.single j 1)) (ev.mono fun w v => e _ (lin_indep_iff_of_mvpoly_poly_lem v)) ((p.2.2.1 z (lin_indep_iff_of_mvpoly_poly_lem u)).comp_of_eq n z0) i k
    have dl : ∀ t, deriv (fun w : ℂ => ψ (y (z + w • Pi.single j 1)) t) 0 =
        2 * π * I * (complexAnalyticDef_42 z j * fderiv ℂ f (complexAnalyticDef_42 z) (Pi.single j 1) (ι t)) := fun t => by
      have H : HasDerivAt (fun w : ℂ => f (complexAnalyticDef_42 (z + w • Pi.single j 1))) (fderiv ℂ f (complexAnalyticDef_42 z) (deriv_eq_zero_lem z (Pi.single j 1))) 0 :=
        ((mvpoly_poly_eq_lem_1152.1 _ (abs_exists_lem_26 u)).differentiableAt.hasFDerivAt.comp z (polynomial_rings_eq_lem_2192 z)).hasLineDerivAt _
      refine (EventuallyEq.deriv_eq (ev.mono fun w v => hι _ v t)).trans ((hasDerivAt_pi.1 H (ι t)).deriv.trans ?_)
      rw [inj_abs_eq_lem_16, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc]
    simp only [dl, z0] at linear_recurrence_eq_lem_486
    exact (HasDerivAt.deriv ((polynomial_rings_eq_lem_6666 c p (lin_indep_iff_of_mvpoly_poly_lem u) (fr.artin_galois_prop_lem_1672.2 _ (e z (lin_indep_iff_of_mvpoly_poly_lem u)) i k).1).differentiableAt.hasFDerivAt.hasLineDerivAt _)).symm.trans linear_recurrence_eq_lem_486

section
variable (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (convexMeasureDef_860 : IsMatrixExistsPred44) (mvpoly_poly_le_of_submodule_lem : IsCoreArithmeticExistsPred514) (un : MatrixStruct62) (no : MvpolyPolyPrimeStruct46) (IsNormAbsLtPred : IsAbsExistsPred366) (prod_eq_of_matrix_sum_lem : IsDetNeZeroPred) (cn : IsIdealNcardEventuallyPred)
  {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} {𝒯 : Finset (Finset κ)} (M0 : 0 < M) (LinearRecurrenceNs110 : 3 ∣ M) (bs : D.Base M θ 𝒯)
  {s : ℕ} {ζ : V s} {F : ℕ → ℕ} (o : PolynomialRingsNs1454 ζ F) (g : CoreArithmeticNs1034 D b) (l : b ≤ R) (ac : MatrixLinearNs2194 D M θ ζ b O ψ) (fr : MatrixLinearNs718 D M b O ψ G G' S₀ S₁)
include o in
theorem abs_le_of_mono_lem_12 {j k : ℕ} (h : j ≤ k) (x : ℕ) : F^[j] x ≤ F^[k] x :=
  Function.monotone_iterate_of_id_le (fun x => (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl).trans (o.matrixLinearDef_1292.le x)) h x
include matrix_linear_le_lem_368 convexMeasureDef_860 mvpoly_poly_le_of_submodule_lem un no IsNormAbsLtPred prod_eq_of_matrix_sum_lem cn M0 LinearRecurrenceNs110 bs o g l ac fr

theorem abelianHeightsDef_4 (c : PolynomialRingsNs50 ζ R 1000 φ) (mp : Set.MapsTo φ (MatrixLinearNs1610 1000 a) (ψ '' O)) :
    ∃ 𝔉, PureShimuraBounds.F.IsCardAbsExistsPred4 D θ 𝔉 (fun δ e => absDef_436 (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ ArtinGaloisNs846 a, ∃ w ∈ O, 𝔉 w ∧ ArtinGaloisNs3170 (A 8 (F^[2] R)) w ∧ ψ w = φ x := by
  obtain ⟨K, -⟩ := matrix_linear_le_lem_368 D
  have matrix_linear_eq_lem_6810 := c.1.matrix_linear_eq_lem_6810
  have IsMvpolyPolyExistsPred142 : ContainsSpecialLinear R := le_trans g.matrix_linear_le_lem_2338.1 l
  have gp : ∀ k, ∀ x ∈ MatrixLinearNs1610 900 a, ‖φ x k‖ * ∏ j, ‖x j‖ ^ R ≤ (F^[2] R : ℕ) := fun k =>
    convexMeasureDef_860 s ζ F R o IsMvpolyPolyExistsPred142 a c.1.1 (φ · k) (fun x u => analyticAt_pi_iff.1 (matrix_linear_eq_lem_6810 x u) k) (c.1.complex_analytic_eq_lem_432 k)
  have IsMvpolyPolyIrredExistsPred : R ≤ F^[2] R := abs_le_of_mono_lem_12 o (j := 0) zero_le_two R
  generalize F^[2] R = S at gp IsMvpolyPolyIrredExistsPred
  obtain ⟨⟨matrixLinearDef_978, -, m, submodule_iff_lem_122, f, mvpoly_poly_eq_lem_1152, complex_analytic_eq_lem_432, hk⟩, im⟩ := c
  choose ι hι using hk
  have B : ContainsSpecialLinear S := le_trans IsMvpolyPolyExistsPred142 IsMvpolyPolyIrredExistsPred
  have artinGaloisDef_1354 := l.trans IsMvpolyPolyIrredExistsPred
  have convexMeasureDef_254 := g.matrix_linear_le_lem_2338.2.1.trans artinGaloisDef_1354
  have matrix_linear_le_lem_2040 : (1 : V a) ∈ ArtinGaloisNs846 a := fun j => ⟨one_ne_zero, norm_one.le⟩
  obtain ⟨y₀, u₀, e₀⟩ := mp (complex_analytic_mem_lem_158 (by norm_num) matrix_linear_le_lem_2040)
  obtain ⟨γ, hγ, h_step_hyp_27466⟩ := ac.sum_ne_zero_of_abs_lem y₀ u₀
  obtain ⟨y, T, p, sumDef_200, e⟩ := mvpoly_poly_le_of_submodule_lem D M κ θ 𝒯 M0 LinearRecurrenceNs110 bs s ζ b r O ψ a φ ac matrix_linear_eq_lem_6810 mp _ (ac.inv γ hγ y₀ u₀).1 ((ac.inv γ hγ y₀ u₀).2.trans e₀)
  have n0 : ‖y 0‖ ≤ A 3 S := by
    have n1 : ‖ψ y₀‖ ≤ S := e₀ ▸ (pi_norm_le_iff_of_nonneg S.cast_nonneg).2 fun k => by simpa using gp k 1 (complex_analytic_mem_lem_158 (by norm_num) matrix_linear_le_lem_2040)
    have := exp_le_lem_436 (b := b) (B := S) (C := A 3 S) (norm_nonneg (ψ y₀)) le_rfl le_rfl (le_trans (by decide) B) (by simpa using n1) (by simp)
      (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (j := 0) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) le_rfl)) (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354)) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl))
    rw [add_zero, mul_zero, Real.exp_zero, mul_one] at this
    exact sumDef_200 ▸ h_step_hyp_27466.trans this
  obtain ⟨N, matrixLinearDef_216, hT, gy⟩ := un D M (A 3 S) a y T (polynomial_rings_prop_lem_1702 g (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354)) (ArtinGaloisNs2270.IsIdealAbsExistsPred (matrixLinearDef_978.trans IsMvpolyPolyIrredExistsPred)) p n0
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at matrixLinearDef_216 hT gy
  have hψ : ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, ∀ k, ψ (y z) k = f (complexAnalyticDef_42 z) (ι k) := fun z u k => (congrFun (e z (lin_indep_iff_of_mvpoly_poly_lem u)).2 k).trans (hι k _ (abs_exists_lem_26 u))
  have finrankDef_12 : TensorLiouvilleNs16 (A 9 S) (fun z => G (y z)) (fun z => G' (y z)) fun j => CombinatoricsGraphNs1064.IsAbsPropPred2 D (T j) :=
    polynomial_rings_eq_lem_3536 K p (fun z u => (e z u).1) fr (fun j => ⟨(hT j).1 ▸ matrix_eq_zero_lem_44 (matrixLinearDef_216.2.2 j j j).2, polynomial_rings_le_lem_834 (hT j).2 (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide))⟩)
      ⟨ArtinGaloisNs2270.IsIdealAbsExistsPred (matrixLinearDef_978.trans IsMvpolyPolyIrredExistsPred), ArtinGaloisNs2270.IsIdealAbsExistsPred convexMeasureDef_254, ArtinGaloisNs2270.IsIdealAbsExistsPred (fr.artin_galois_prop_lem_1672.1.trans artinGaloisDef_1354)⟩ fun z u v =>
      exp_le_lem_436 (B := A 6 S) (norm_nonneg _) (norm_nonneg _) (Finset.sum_nonneg fun j _ => exp_norm_sum_le_lem_8 u j) (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide))
        ((gy z u).trans (exp_norm_le_of_abs_lem_2 u v (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)) (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) le_rfl)) (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide))))
        ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => (e z (lin_indep_iff_of_mvpoly_poly_lem u)).2 ▸
          submodule_zmod_eventually_lem_2 u (gp k _ (exp_mem_lem_18 u)) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) (ArtinGaloisNs2270.IsIdealAbsExistsPred IsMvpolyPolyIrredExistsPred)))
        (ArtinGaloisNs2270.tensorPower B (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) le_rfl)) (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354)) (ArtinGaloisNs2270.core_arithmetic_le_lem_90 B (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354) (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)))
  have fl : ∀ z ∈ IsPolynomialRingsExistsPred124 (3 / 4) a, CoreArithmeticNs2402 D S₀ S₁ (y z) (G (y z)) := fun z u => (fr.fl _ (e z (lin_indep_iff_of_mvpoly_poly_lem u)).1).2
  obtain ⟨mvpolyPolyIdealDef_138, ho⟩ := no D M _ _ a q y T N _ _ S₀ S₁ (polynomial_rings_prop_lem_1702 g (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354)) p (n0.trans (Nat.cast_le.2 (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)))) matrixLinearDef_216
    (fun j => (hT j).1) finrankDef_12 fl
  obtain ⟨Γ, h_step_hyp_39186, hΓ⟩ := fr.artinGaloisDef_1108
  have cl := prod_eq_of_matrix_sum_lem s ζ (A 9 S) a D.n q m f _ _ _ (matrix_linear_mem_lem_2370 D.L ℂ) (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (ArtinGaloisNs2270.IsIdealAbsExistsPred (submodule_iff_lem_122.trans IsMvpolyPolyIrredExistsPred)) (mvpoly_poly_eq_lem_1152.mono (ArtinGaloisNs2270.IsIdealAbsExistsPred IsMvpolyPolyIrredExistsPred) subset_rfl)
    (fun i => (complex_analytic_eq_lem_432 i).mono (ArtinGaloisNs2270.IsIdealAbsExistsPred IsMvpolyPolyIrredExistsPred) subset_rfl fun _ _ => rfl) finrankDef_12
    (core_arithmetic_eq_lem_18476 K p (fun z u => (e z u).1) fr mvpoly_poly_eq_lem_1152 hψ (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.IsAbelianHeightsLePred24 B (by decide)) (ArtinGaloisNs2270.IsIdealAbsExistsPred IsMvpolyPolyIrredExistsPred)) (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354))) (PureShimura.L.det_ne_zero_lem_14 D.mem)
    fun i k => ((CoreArithmeticNs226.poly_eq_of_mvpoly_lem_20 (u := fun z => ψ (y z)) (h_step_hyp_39186 i k) fun t => CoreArithmeticNs226.matrix_linear_prop_lem_36 ⟨ι t, fun z u => hψ z u t⟩).mono
      ((mul_one b).trans_le (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354))).congr fun z u => congrFun₂ (hΓ _ (e z (lin_indep_iff_of_mvpoly_poly_lem u)).1) i k
  rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at cl ho
  obtain ⟨ι₀, h₀⟩ := ac.mvpolyPolyDef_720
  refine ⟨_, cn D κ θ M _ a m q y T (fun z => f (complexAnalyticDef_42 z)) (fun i => ι (ι₀ i)) _ S₀ S₁ (ArtinGaloisNs2270.matrix_linear_mem_of_mvpoly_poly_lem_134 B) (ArtinGaloisNs2270.IsIdealAbsExistsPred convexMeasureDef_254) p
    (fun z u => (mvpoly_poly_eq_lem_1152.1 _ (abs_exists_lem_26 (artin_galois_eq_lem_2998 u))).comp (deriv_eq_lem_706 z)) (fun i k => (finrankDef_12.matrix_linear_eq_lem_6810 i k).1.mono artin_galois_eq_lem_2998) (fun z u => ⟨?_, fl z (artin_galois_eq_lem_2998 u), ?_⟩) cl,
    fun x u => ?_⟩
  · exact (h₀ _ (e z (lin_indep_iff_of_mvpoly_poly_lem (artin_galois_eq_lem_2998 u))).1).imp fun c w => ⟨w.1, fun i => (w.2 i).trans (congrArg (c * ·) (hψ z (artin_galois_eq_lem_2998 u) _))⟩
  · refine ((abelian_heights_eventually_lem_10 (matrix_linear_eq_lem_6810 _ (abs_exists_lem_26 (artin_galois_eq_lem_2998 u))).differentiableAt (im _ (abs_exists_lem_26 (artin_galois_eq_lem_2998 u))) (φ (complexAnalyticDef_42 z))).and
      (nhdsWithin_le_nhds (complex_analytic_le_lem_4.mem_nhds (lin_indep_iff_of_mvpoly_poly_lem (artin_galois_eq_lem_2998 u))))).mono fun w v h => v.1 ?_
    rw [← (e w v.2).2, h, (e z (lin_indep_iff_of_mvpoly_poly_lem (artin_galois_eq_lem_2998 u))).2]
  · obtain ⟨z, hz, rfl⟩ := abs_le_lem_878 u
    have surjDef_24 : z ∈ MatrixLinearNs2108 a := fun j => ⟨(hz j).1, lt_of_lt_of_le (by norm_num) (hz j).2⟩
    obtain ⟨x, hx, IsCombinatoricsGraphLePred60, tr⟩ := ho z fun j => ⟨(hz j).1.le, (hz j).2⟩
    have := IsNormAbsLtPred D _ a N (polynomial_rings_prop_lem_1702 g (ArtinGaloisNs2270.IsIdealAbsExistsPred artinGaloisDef_1354)) (polynomial_rings_le_lem_960 matrixLinearDef_216 (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide))) mvpolyPolyIdealDef_138 (fun j => (z j).im) (fun j => (hz j).2) x hx IsCombinatoricsGraphLePred60 _ tr
    rw [ArtinGaloisNs2270.core_arithmetic_le_lem_2860] at this
    exact ⟨y z, (e z (lin_indep_iff_of_mvpoly_poly_lem (artin_galois_eq_lem_2998 surjDef_24))).1, ⟨z, surjDef_24, rfl⟩, this, (e z (lin_indep_iff_of_mvpoly_poly_lem (artin_galois_eq_lem_2998 surjDef_24))).2⟩

theorem artin_galois_eq_lem_7100 (IsNormLePred22 : CoreArithmeticNs1474 ζ R (Set.univ : Set (V r)) (IsDiffMatrixExistsPred6 ζ b)) :
    ∃ 𝔉, PureShimuraBounds.F.IsCardAbsExistsPred4 D θ 𝔉 (fun δ e => R * absDef_436 (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ O, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, 𝔉 (arithmeticAction γ x) ∧ ArtinGaloisNs3170 (A 8 (F^[2] R)) (arithmeticAction γ x) := by
  obtain ⟨N, hN, a, φ, c, IsNormLePred22⟩ := IsNormLePred22
  have : ∀ i, ∃ 𝔉, PureShimuraBounds.F.IsCardAbsExistsPred4 D θ 𝔉 (fun δ e => absDef_436 (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ ArtinGaloisNs846 (a i), φ i x ∈ ψ '' O → ∃ w ∈ O, 𝔉 w ∧ ArtinGaloisNs3170 (A 8 (F^[2] R)) w ∧ ψ w = φ i x := fun i => by
    by_cases h : ∃ x ∈ ArtinGaloisNs846 (a i), φ i x ∈ ψ '' O
    · obtain ⟨x, u, w, v, e⟩ := h
      have u' : x ∈ MatrixLinearNs1610 1000 (a i) := complex_analytic_mem_lem_158 (by norm_num) u
      exact (abelianHeightsDef_4 matrix_linear_le_lem_368 convexMeasureDef_860 mvpoly_poly_le_of_submodule_lem un no IsNormAbsLtPred prod_eq_of_matrix_sum_lem cn M0 LinearRecurrenceNs110 bs o g l ac fr (c i).1 fun x' u'' => ac.im w v _ fun Q z => e ▸ ((c i).2 Q z).elim
        (fun k => iff_of_true (k x u') (k x' u'')) fun k => iff_of_false (k x u') (k x' u'')).imp fun _ k => ⟨k.1, fun x u _ => k.2 x u⟩
    · exact ⟨_, polynomial_rings_eq_lem_554, fun x u v => (h ⟨x, u, v⟩).elim⟩
  choose 𝔉 h h' using this
  refine ⟨_, polynomial_rings_exists_of_card_lem_6 h ((Fintype.card_fin N).trans_le hN), fun x u => ?_⟩
  obtain ⟨i, z, v, e⟩ := IsNormLePred22 (ψ x) trivial
  obtain ⟨w, u', k, k', e'⟩ := h' i z v ⟨x, u, e.symm⟩
  obtain ⟨ι, t⟩ := ac.mvpolyPolyDef_720
  obtain ⟨c, c0, d⟩ := t x u
  obtain ⟨c', h_ne_zero_hyp_170, d'⟩ := t w u'
  obtain ⟨γ, hγ, rfl⟩ := (bs.sep x (ac.op.2 x u).1 w (ac.op.2 w u').1).1 ⟨c' / c, div_ne_zero h_ne_zero_hyp_170 c0, funext fun j => by
    rw [Pi.smul_apply, d, d', e', e, smul_eq_mul, ← mul_assoc, div_mul_cancel₀ _ c0]⟩
  exact ⟨γ, hγ, ⟨i, k⟩, k'⟩
end

theorem top (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (ce : IsComplexAnalyticLePred6) (convexMeasureDef_860 : IsMatrixExistsPred44) (mvpoly_poly_le_of_submodule_lem : IsCoreArithmeticExistsPred514) (un : MatrixStruct62) (no : MvpolyPolyPrimeStruct46) (IsNormAbsLtPred : IsAbsExistsPred366) (prod_eq_of_matrix_sum_lem : IsDetNeZeroPred) (cn : IsIdealNcardEventuallyPred) (matrix_linear_exists_lem_470 : IsComplexAnalyticExistsPred74) : IsMatrixLinearEqPred862 := by
  intro D M κ _ θ 𝒯 M0 LinearRecurrenceNs110 bs s ζ F b o g ⟨𝒪, n, IsNormLePred22, h⟩ P sp
  have B := g.matrix_linear_le_lem_2338.1
  have l : b ≤ F^[115 * b] b := abs_le_of_mono_lem_12 o (j := 0) (Nat.zero_le _) b
  have L : A 12 (F^[2] (F^[115 * b] b)) ≤ artinGaloisDef (IsCombinatoricsGraphLePred60 F) b := by
    have polynomial_rings_eq_lem_4406 : b + b ≤ IsCombinatoricsGraphLePred60 F b := ((ArtinGaloisNs2270.ad B (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl) (ArtinGaloisNs2270.IsIdealAbsExistsPred le_rfl)).trans (o.matrixLinearDef_1292.le b)).trans (abs_le_of_mono_lem_12 o (j := 1) (k := 99) (by decide) b)
    have mvpoly_poly_eq_lem_1986 : 1 ≤ b := le_trans (by decide) B
    have a2 : ∀ x, A 12 x ≤ F^[2] x := fun x =>
      (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (k := 9 + 9) (by decide)).trans (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.ge.trans ((o.matrixLinearDef_1292.le _).trans (o.matrixLinearDef_1292.mono (o.matrixLinearDef_1292.le x))))
    refine (a2 _).trans ?_
    rw [← Function.iterate_add_apply, ← Function.iterate_add_apply, artinGaloisDef]
    generalize IsCombinatoricsGraphLePred60 F b = t at polynomial_rings_eq_lem_4406
    rw [IsCombinatoricsGraphLePred60, ← Function.iterate_mul]
    exact abs_le_of_mono_lem_12 o (by omega) b
  have cl : ∀ r ≤ b, CoreArithmeticNs1474 ζ (F^[115 * b] b) (Set.univ : Set (V r)) (IsDiffMatrixExistsPred6 ζ b) := fun r k =>
    (ce s ζ F b r o B k).mono (abs_le_of_mono_lem_12 o (Nat.mul_le_mul_left _ k) b) subset_rfl
  generalize F^[115 * b] b = R at l L cl
  have : ∀ O : 𝒪, ∃ 𝔉, PureShimuraBounds.F.IsCardAbsExistsPred4 D θ 𝔉 (fun δ e => R * absDef_436 (D.n ^ 2 + 40) (δ + e + A 12 (F^[2] R))) ∧
      ∀ x ∈ O.1, ∃ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, 𝔉 (arithmeticAction γ x) ∧ ArtinGaloisNs3170 (A 8 (F^[2] R)) (arithmeticAction γ x) := fun O =>
    let ⟨r, _, _, _, _, _, _, ac, fr⟩ := h O.1 O.2
    artin_galois_eq_lem_7100 matrix_linear_le_lem_368 convexMeasureDef_860 mvpoly_poly_le_of_submodule_lem un no IsNormAbsLtPred prod_eq_of_matrix_sum_lem cn M0 LinearRecurrenceNs110 bs o g l ac fr (cl r ac.op.1)
  choose 𝔉 k k' using this
  have IsMvpolyPolyIrredExistsPred : R ≤ F^[2] R := abs_le_of_mono_lem_12 o (j := 0) zero_le_two R
  generalize F^[2] R = S at L k k' IsMvpolyPolyIrredExistsPred
  have artinGaloisDef_1354 : b ≤ A 8 S := ArtinGaloisNs2270.IsIdealAbsExistsPred (l.trans IsMvpolyPolyIrredExistsPred)
  refine polynomial_rings_prop_lem_1046 (matrix_linear_exists_lem_470 D M κ θ 𝒯 M0 LinearRecurrenceNs110 bs (A 8 S) _ _ P (le_trans B artinGaloisDef_1354) (g.matrix_linear_le_lem_2338.2.1.trans artinGaloisDef_1354) (polynomial_rings_le_lem_834 sp artinGaloisDef_1354) (fun x u => ?_)
    (polynomial_rings_exists_of_card_lem_6 k ((Fintype.card_coe 𝒪).trans_le n))) (fun x u => polynomial_rings_eq_zero_lem_218 u (one_div_le_one_div_of_le
      (Nat.cast_pos.2 (lt_of_lt_of_le (by decide) B)) (Nat.cast_le.2 artinGaloisDef_1354))) fun δ e => ?_
  · obtain ⟨O, v, w⟩ := IsNormLePred22 x u
    obtain ⟨γ, hγ, p, p'⟩ := k' ⟨O, v⟩ x w
    exact ⟨γ, hγ, ⟨_, p⟩, p'⟩
  · have t : ∀ x j, x ≤ A 12 S → x ≤ absDef_436 j (δ + e + artinGaloisDef (IsCombinatoricsGraphLePred60 F) b) := fun x j p =>
      ((p.trans L).trans le_add_self).trans (polynomial_rings_le_lem_1338 (j := 0) j.zero_le)
    exact (witt_poly_eq_lem (t _ _ (ArtinGaloisNs2270.core_arithmetic_le_lem_2860.le.trans (ArtinGaloisNs2270.core_arithmetic_le_lem_5182 (by decide)))) (witt_poly_eq_lem (t _ _ (ArtinGaloisNs2270.IsIdealAbsExistsPred (l.trans IsMvpolyPolyIrredExistsPred))) (witt_poly_eq_lem (t _ _ (ArtinGaloisNs2270.IsIdealAbsExistsPred IsMvpolyPolyIrredExistsPred))
      (core_arithmetic_le_lem_4264 _ (Nat.add_le_add_left L _))))).trans (polynomial_rings_le_lem_1338 (by omega))

end PureShimuraBounds.PolynomialRingsNs120.PolynomialRingsNs2016
