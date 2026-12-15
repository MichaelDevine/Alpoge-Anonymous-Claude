import Proofs.ArtinGalois.ArtinGaloisNs2080Abs20
import Proofs.PolynomialRings.PolynomialRingsNs882MatrixEq1302
import Proofs.PolynomialRings.PAbsEqZero
import Proofs.CoreArithmetic.ConvexMeasureSitesNsMatrixMatrix208

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PureShimuraBounds.ArtinGaloisNs2080.PolynomialRingsNs596
open Matrix MvPolynomial PureShimura PureShimura.PolynomialRingsNs280 PureShimuraBounds.K
open PureShimura.H (matrix_linear_eq_lem_120)
open PureShimura.ArtinGaloisNs2080 (mvpolyPolyDef_720 coeff_deg_sum_mem_lem complexAnalyticDef_62)
open PureShimura.ArtinGaloisNs2080.P (polynomial_rings_le_lem_56 matrix_eq_lem_170 core_arithmetic_mem_lem_912 convexMeasureDef_598 matrixLinearDef_888 mvpoly_poly_eq_lem_2286 polynomial_rings_eq_lem_1772)
open PureShimura.Z.ConvexMeasureSitesNs (MatrixLinearNs2774 val_exists_lem_92 artin_galois_le_lem_2804 core_arithmetic_mem_lem_1012 core_arithmetic_mem_lem_410 det_eq_lem_328 det_eq_lem_346 det_mem_lem_28 matrix_lt_lem_142)
open PureShimura.MatrixLinearNs806.Ab (polynomial_rings_eq_lem_7414)
open PureShimuraBounds.PolynomialRingsNs1402 (PolynomialRingsNs402 CoreArithmeticNs782 AbelianHeightsNs490 Val CoreArithmeticNs1462 abs_eq_lem_1510 polynomial_rings_le_lem_860 core_arithmetic_le_lem_4240 matrix_linear_eq_lem_12628 matrix_linear_le_lem_554 matrix_iff_lem_174)
variable {D : PolynomialRingsNs280} {α : CoreArithmeticNs1920 D.n ℚ} {q k n r M Z : ℕ} {f : IsPolynomialRingsEqPred490 D.n ℝ → ℂ} {θ g : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ} {y : IsPolynomialRingsEqPred490 D.n ℝ} {F : ℕ → ℕ} {S : WittSubspaceNs1120}
  (lv : PureShimura.F.CanonicalHeights) (it : AbelianHeightsNs16.CoreArithmeticNs1416) (cn : CombinatoricsGraphNs1064.IsDiffAbsExistsPred) (sl : MatrixLinearNs806.SL)

theorem IsMatrixLinearLePred76 {κ : Type} [Fintype κ] (i₀ : κ) (x : κ → ℂ) : ∃ i, ‖x‖ ≤ ‖x i‖ :=
  have : Nonempty κ := ⟨i₀⟩
  (Finite.exists_max fun i => ‖x i‖).imp fun _ h => (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 h
theorem mvpoly_poly_inj_eq_lem_2 {z : ℚ} (h : PolynomialRingsNs410 Z z) : PolynomialRingsNs410 Z (z : ℝ) := h.imp fun P u => ⟨u.1, u.2.1, u.2.2.1,
  (Polynomial.aeval_algHom_apply (Rat.castHom ℝ).toIntAlgHom z P).trans (by rw [u.2.2.2, map_zero])⟩
def artin_galois_prop_of_ideal_lem_22 (θ g : IsPolynomialRingsEqPred490 D.n ℝ → Fin r → ℂ) (n : ℕ) (x : IsPolynomialRingsEqPred490 D.n ℝ) (p : Fin r × Fin r) : ℂ := θ x p.1 ^ n * g x p.2
theorem polynomial_rings_eq_lem_5244 (B : ContainsSpecialLinear Z) (l : n ≤ Z) (a : PolynomialRingsNs402 Z (θ y)) (b : PolynomialRingsNs402 Z (g y)) : PolynomialRingsNs402 (A 2 Z) (artin_galois_prop_of_ideal_lem_22 θ g n y) := by
  obtain ⟨a0, s, s0, a⟩ := a
  obtain ⟨matrix_linear_eq_lem_4104, t, t0, b⟩ := b
  obtain ⟨i, u⟩ := Function.ne_iff.1 a0
  obtain ⟨j, v⟩ := Function.ne_iff.1 matrix_linear_eq_lem_4104
  refine ⟨Function.ne_iff.2 ⟨(i, j), mul_ne_zero (pow_ne_zero n u) v⟩, s ^ n * t, mul_ne_zero (pow_ne_zero n s0) t0, fun p => ?_⟩
  rw [artin_galois_prop_of_ideal_lem_22, mul_mul_mul_comm, ← mul_pow]
  exact polynomial_rings_eq_lem_24 B (MatrixLinearNs98 B (j := 0) (a p.1) l) (PureShimuraBounds.ArtinGaloisNs2080.absDef_20 (b p.2))
theorem polynomial_rings_eq_of_norm_abs_lem (W : AbelianHeightsNs16.ConvexMeasureNs1494 D 3 θ k) {c : ℝ} (h : ∀ y ∈ D.X, ∃ j, ‖θ y‖ ≤ |c| * ‖g y j‖) : AbelianHeightsNs490 D ((n + 1) * k) (artin_galois_prop_of_ideal_lem_22 θ g n) := by
  refine ⟨Nat.mul_pos n.succ_pos W.1, fun j f m => ?_⟩
  rw [mul_comm _ k, mul_assoc] at m
  obtain ⟨P, p, e⟩ := (W.2 _ f).1 m
  obtain ⟨C, b⟩ := PolynomialRingsNs1402.PolynomialRingsNs882.hb p
  refine ⟨|C| * |c| ^ j, fun y u => ?_⟩
  obtain ⟨l, v⟩ := h y u
  obtain ⟨i, w⟩ := IsMatrixLinearLePred76 l (θ y)
  have t : ‖θ y‖ ^ (n + 1) ≤ |c| * ‖artin_galois_prop_of_ideal_lem_22 θ g n y‖ := by
    have := norm_le_pi_norm (artin_galois_prop_of_ideal_lem_22 θ g n y) (i, l)
    rw [artin_galois_prop_of_ideal_lem_22, norm_mul, norm_pow] at this
    rw [pow_succ]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) w n) v (norm_nonneg _) (by positivity)).trans
      ((mul_left_comm _ _ _).trans_le (mul_le_mul_of_nonneg_left this (abs_nonneg c)))
  rw [e y u, mul_assoc, ← mul_pow]
  refine (b _).trans (mul_le_mul (le_abs_self C) ?_ (by positivity) (abs_nonneg C))
  rw [pow_mul]
  exact pow_le_pow_left₀ (by positivity) t j
theorem abs_exists_lem_268 (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (z : ContainsSpecialLinear Z) (n : D.n ≤ Z) (h : D.MatrixLinearNs62 D α) (s : MatrixLinearNs1734 Z α) (c : CoreArithmeticNs782 D Z y) :
    CoreArithmeticNs782 D (A 1 Z) (matrix_linear_eq_lem_120 D α y) := by
  obtain ⟨-, -, a, b, -⟩ := complex_analytic_eq_lem_634 D D _ _ y h (L.abelian_heights_eq_lem_404 (core_arithmetic_le_lem_6338 D ⊤ y ⟨c.1.1, fun _ _ _ _ => trivial, fun _ _ => L.matrix_linear_mem_lem_2534⟩).2.2.2.2.1)
  exact ⟨((abs_subset_lem D).2.1 _ (convexMeasureDef_598 h c.1.1)).2 ((congrArg (D.finrankDef_12 · _) b).trans (a.trans (((abs_subset_lem D).2.1 y c.1.1).1 c.1))),
    PolynomialRingsNs1402.PolynomialRingsNs882.matrix_linear_eq_lem_120 z n (fun x => mvpoly_poly_inj_eq_lem_2 (s x.1 x.2.1)) c.2⟩
theorem co (G : PolynomialRingsNs712 F) (nm : ExplicitInequalities F S) (sd : ArtinGaloisNs818 D Z) (l : ConvexMeasureSitesNs M Z) (c : CoreArithmeticNs782 D Z y) : IsArtinGaloisEqPred1512 (F (F Z)) (IsArtinGaloisExistsPred436 D ((S.C D).θ M)) := by
  have z : submoduleMatrixMatrixDef_2 (0 : CoreArithmeticNs1920 D.n ℚ) = 0 := Matrix.map_zero _ Rat.cast_zero
  have d := nm.matrixLinearDef_1292 D D 0 y M M Z sd sd l l (fun _ _ => PolynomialRingsNs274.polynomial_rings_le_lem_102 (l.1.trans_le l.2.2)) c.2
    ⟨fun x => by simp, ⟨by rw [z, Matrix.mul_zero], c.1.2⟩, fun x _ => by rw [z, zero_mulVec, zero_add]; exact c.1.1⟩
  simp only [z, zero_mulVec, zero_add] at d
  have r := (nm.nm D M Z sd l).r
  have B : ContainsSpecialLinear (F Z) := sd.1.trans (abs_eq_lem_1510 G Z)
  generalize (S.C D).θ M = θ at *
  have := CoreArithmeticNs186.core_arithmetic_eq_lem_8224.coreArithmeticDef_2880 B
  have : CoreArithmeticNs1070 (coreArithmeticDef_2880 B) ((S.C D).r M) 0 := ⟨r⟩
  have := (CoreArithmeticNs2824.convexMeasureDef_16 (s := coreArithmeticDef_2880 B) d).comp
  have e : IsArtinGaloisEqPred1512 (A 9 (F Z)) fun x : Fin ((S.C D).r M) → ℂ => ∃ a, IsPolynomialRingsExistsPred280 D.X θ (fun _ => θ y) (x, a) := polynomial_rings_mem_lem_620 (coreArithmeticDef_2880 B) 9
  have e' : (fun x : Fin ((S.C D).r M) → ℂ => ∃ a, IsPolynomialRingsExistsPred280 D.X θ (fun _ => θ y) (x, a)) = IsArtinGaloisExistsPred436 D θ := _root_.funext fun x => propext
    ⟨fun ⟨_, u, m, s, _, a, _, b⟩ => ⟨u, m, s, a, congrArg Prod.fst b⟩,
      fun ⟨u, m, s, a, b⟩ => ⟨_, u, m, s, 1, a, one_ne_zero, Prod.ext b rfl⟩⟩
  rw [e'] at e
  exact matrix_iff_lem_174 e (G.le _)

include lv it in
theorem IsMvpolyPolyCardExistsPred10 {𝒯} (B : D.Base 3 θ 𝒯) (W : AbelianHeightsNs16.ConvexMeasureNs1494 D 3 θ k) (p : 0 < M) (m : D.ArtinGaloisNs1316 M k f) : ∃ c : ℝ, ∀ y ∈ D.X, ‖f y‖ ≤ c * ‖θ y‖ := by
  have L := CoreArithmeticNs3740.J.polynomial_rings_prop_lem_952 (D := D) lv p
  obtain ⟨P, o, e⟩ := it D 3 _ θ 𝒯 (by decide) dvd_rfl B k 1 _ f m.1 W ⟨L.1, ⟨L.2.1.ne'⟩⟩ fun γ i y u => by
    rw [mul_one]; exact m.2 γ i.1 y u
  refine (PolynomialRingsNs1402.PolynomialRingsNs882.IsCoreArithmeticEqPred2272 o 1).imp fun c h y u => ?_
  have ρ := norm_pos_iff.2 (B.model.ne y u)
  have := h _ (by rw [norm_smul, norm_inv, Complex.norm_real, norm_norm, inv_mul_cancel₀ ρ.ne']) _ (e (‖θ y‖ : ℂ)⁻¹ y u)
  rwa [pow_one, norm_mul, norm_inv, Complex.norm_real, norm_norm, inv_mul_le_iff₀' ρ] at this
include cn sl
theorem polynomial_rings_eq_lem_3100 (h : D.MatrixLinearNs62 D α) (a : q • α ∈ MatrixLinearNs2774 D.n) (a' : q • α⁻¹ ∈ MatrixLinearNs2774 D.n) (m : D.ArtinGaloisNs1316 3 k f) : D.ArtinGaloisNs1316 (3 * q ^ 2) k (PureShimura.ArtinGaloisNs2080.cont_measurable_norm_eq_lem α k f) := by
  obtain ⟨M, -, s⟩ := (sl D α h).1 3 three_pos
  refine ⟨(s k f m).1, fun γ i y u => ?_⟩
  obtain ⟨S, s, e⟩ := val_exists_lem_92 h a a' dvd_rfl (core_arithmetic_mem_lem_1012 i)
  obtain ⟨δ, d, e'⟩ := artin_galois_le_lem_2804 (det_eq_lem_328 (det_eq_lem_328 h (core_arithmetic_mem_lem_410 i)) (det_eq_lem_346 h)) s e
  have e1 := polynomial_rings_le_lem_56 cn (α := α) (k := k) (f := f) (core_arithmetic_mem_lem_410 i) u
  have e2 := polynomial_rings_le_lem_56 cn (α := submoduleDef_162 δ) (k := k) (f := f) h u
  rw [matrix_eq_lem_170] at e1 e2
  rw [e', mul_assoc, nonsing_inv_mul _ (det_mem_lem_28 h), mul_one, e1] at e2
  have matrix_linear_eq_lem_9940 : PureShimura.ArtinGaloisNs2080.cont_measurable_norm_eq_lem α k (CombinatoricsGraphNs1064.idealIdealDef D δ k f) y = PureShimura.ArtinGaloisNs2080.cont_measurable_norm_eq_lem α k f y := congrArg (· / _) (core_arithmetic_mem_lem_912 cn m d (convexMeasureDef_598 h u))
  exact ((div_eq_iff (pow_ne_zero k (CombinatoricsGraphNs1064.P.schemesCurvesDef_654 cn (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 i) u).1)).1 (e2.trans matrix_linear_eq_lem_9940)).trans (mul_comm _ _)
include lv it
theorem low {𝒯} (B : D.Base 3 θ 𝒯) (W : AbelianHeightsNs16.ConvexMeasureNs1494 D 3 θ k) (h : D.MatrixLinearNs62 D α) :
    ∃ c : ℝ, ∀ y ∈ D.X, ∃ j, ‖θ y‖ ≤ |c| * ‖PureShimura.ArtinGaloisNs2080.cont_measurable_norm_eq_lem α k (θ · j) y‖ := by
  obtain ⟨M, p, s⟩ := (sl D _ (det_eq_lem_346 h)).1 3 three_pos
  choose c hc using fun i => IsMvpolyPolyCardExistsPred10 lv it (f := PureShimura.ArtinGaloisNs2080.cont_measurable_norm_eq_lem α⁻¹ k (θ · i)) B W p (s k _ (mvpoly_poly_eq_lem_2286 W i))
  obtain ⟨C, l⟩ := Finite.exists_le c
  refine ⟨C, fun y u => ?_⟩
  obtain ⟨i₀, -⟩ := Function.ne_iff.1 (B.model.ne y u)
  obtain ⟨i, a⟩ := IsMatrixLinearLePred76 i₀ (θ y)
  obtain ⟨j, b⟩ := IsMatrixLinearLePred76 i₀ (θ (matrix_linear_eq_lem_120 D α y))
  have e := polynomial_rings_le_lem_56 cn (α := α⁻¹) (k := k) (f := (θ · i)) h u
  rw [nonsing_inv_mul _ (det_mem_lem_28 h), ← show submoduleDef_162 (1 : matrixLinearDef_768 D.n) = 1 from Matrix.map_one _ Int.cast_zero Int.cast_one, matrix_eq_lem_170,
    core_arithmetic_mem_lem_912 cn (mvpoly_poly_eq_lem_2286 W i) (one_mem _) u] at e
  refine ⟨j, a.trans ((congrArg norm e).trans_le ?_)⟩
  change ‖PureShimura.ArtinGaloisNs2080.cont_measurable_norm_eq_lem α⁻¹ k (θ · i) (matrix_linear_eq_lem_120 D α y) / D.detDef_26 (coeff_deg_sum_mem_lem α) y ^ k‖ ≤ |C| * ‖θ (matrix_linear_eq_lem_120 D α y) j / D.detDef_26 (coeff_deg_sum_mem_lem α) y ^ k‖
  rw [norm_div, norm_div, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((hc i _ (convexMeasureDef_598 h u)).trans (mul_le_mul ((l i).trans (le_abs_self C)) b (norm_nonneg _) (abs_nonneg C)))
    (norm_nonneg _)

variable (ho : AbelianHeightsNs16.IsAnalyticContNormExistsPred) (core_arithmetic_le_lem_6338 : PureShimura.F.MatrixLinearNs992) (complex_analytic_eq_lem_634 : PureShimura.F.PolynomialRingsNs2336) (abs_subset_lem : PureShimura.F.IsAbsMemPred16) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (G : PolynomialRingsNs712 F) (nm : ExplicitInequalities F S)
include ho core_arithmetic_le_lem_6338 complex_analytic_eq_lem_634 abs_subset_lem G nm
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1356 (coeff_sum_mem_lem_80 : PolynomialRingsNs1194.IsPolynomialRingsEqPred1030 F) (va : PolynomialRingsNs1194.IsFinrankLogAbsExistsPred F S) {B Y : ℕ} (sd : ArtinGaloisNs818 D B) (W : AbelianHeightsNs16.ConvexMeasureNs1494 D 3 ((S.C D).θ 3) k) (linear_recurrence_eq_lem_486 : k ≤ B) (r1 : (S.C D).r 3 ≤ B)
    (c : CoreArithmeticNs782 D B y) (l : q ≤ B) (p : 0 < q) (d : complexAnalyticDef_62 D q α) (s : MatrixLinearNs1734 B α) (val_fld_2586 : F^[30] B ≤ Y) : CoreArithmeticStruct98 (S.C D) k Y y α := by
  have u := abs_eq_lem_1510 G
  have up : ∀ j ≤ 30, F^[j] B ≤ Y := fun j e => (polynomial_rings_le_lem_860 G e B).trans val_fld_2586
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 sd.1) q 0 := ⟨l⟩
  have MvpolyPolyCardStruct14 : ConvexMeasureSitesNs (3 * q ^ 2) (F B) := ⟨by positivity, dvd_mul_right _ _, PolynomialRingsNs1402.PolynomialRingsNs882.CombinatoricsGraphNs6 G (polynomial_rings_le_of_abs_lem_2 sd.1 _)⟩
  have core_arithmetic_le_lem_1308 : ConvexMeasureSitesNs 3 B := ⟨by decide, dvd_rfl, le_trans (by decide) sd.1⟩
  have f1 := fun i => polynomial_rings_eq_lem_3100 cn sl d.1.1 (matrix_lt_lem_142 d.1.2) (matrix_lt_lem_142 d.2.1.2) (mvpoly_poly_eq_lem_2286 W i)
  generalize 3 * q ^ 2 = M at MvpolyPolyCardStruct14 f1
  have s1 := matrix_linear_eq_lem_12628 sd (u B)
  have N := nm.nm D M _ s1 MvpolyPolyCardStruct14
  obtain ⟨k', linear_recurrence_eq_lem_500, bs⟩ := N.bs
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero bs.2.1.ne'
  have polynomial_rings_eq_lem_4406 := (u B).trans (u _)
  have polynomial_rings_eq_lem_3516 := polynomial_rings_eq_lem_4406.trans (u _)
  have SchemesCurvesNs650 : ContainsSpecialLinear (F (F B)) := le_trans sd.1 polynomial_rings_eq_lem_4406
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 SchemesCurvesNs650) n 0 := ⟨n.le_succ.trans linear_recurrence_eq_lem_500⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 SchemesCurvesNs650) k 0 := ⟨linear_recurrence_eq_lem_486.trans polynomial_rings_eq_lem_4406⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 SchemesCurvesNs650) ((S.C D).r M) 0 := ⟨N.r⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 SchemesCurvesNs650) ((S.C D).r 3) 0 := ⟨r1.trans polynomial_rings_eq_lem_4406⟩
  have sz : n + 1 + (S.C D).r M + k + (S.C D).r 3 * (S.C D).r 3 ≤ F (F (F B)) := PolynomialRingsNs1402.PolynomialRingsNs882.CombinatoricsGraphNs6 G (polynomial_rings_le_of_abs_lem_2 SchemesCurvesNs650 _)
  have linear_recurrence_eq_lem_228 : F ≤ F^[3] := fun x => polynomial_rings_le_lem_860 G (j := 1) (k := 3) (by decide) x
  have h_eq_hyp_8952 : Val F D (F B) ((S.C D).θ M) := va D M _ s1 MvpolyPolyCardStruct14
  have v3 : Val F D B ((S.C D).θ 3) := va D 3 B sd core_arithmetic_le_lem_1308
  have linear_recurrence_eq_lem_96 := fun i => polynomial_rings_eq_lem_7414 lv MvpolyPolyCardStruct14.2.1 (mvpoly_poly_eq_lem_2286 W i)
  have T : ∀ g : _ → Fin _ → ℂ, (∀ j, D.ArtinGaloisNs1316 M k (g · j)) → (∃ c : ℝ, ∀ y ∈ D.X, ∃ j, ‖(S.C D).θ 3 y‖ ≤ |c| * ‖g y j‖) →
      (∀ Z ≥ B, ∀ x, CoreArithmeticNs782 D Z x → PolynomialRingsNs402 (F (F Z)) (g x)) → ∀ i, CoreArithmeticNs1462 D (PolynomialRingsNs410 Y) k ((S.C D).θ M) fun x j => artin_galois_prop_of_ideal_lem_22 ((S.C D).θ 3) g n x (i, j) := by
    rintro g fg ⟨c, hc⟩ polynomial_rings_eq_of_inj_prod_lem i
    obtain ⟨t, P, t0, h⟩ := PolynomialRingsNs1402.PolynomialRingsNs882.artin_galois_prop_lem_2328 lv (fun D M a b => ⟨_, _, _, ((S.C D).base M a b).1⟩) it ho (PolynomialRingsNs1402.abs_le_lem_2042 G (j := 3) (by decide)) D B
      (PolynomialRingsNs1402.CoreArithmeticNs842.mono linear_recurrence_eq_lem_228 le_rfl (coeff_sum_mem_lem_80 D B sd).1) _ polynomial_rings_eq_lem_3516 M (n + 1) _ _ k _ (artin_galois_prop_of_ideal_lem_22 ((S.C D).θ 3) g n) (PolynomialRingsNs1402.core_arithmetic_le_lem_6596 MvpolyPolyCardStruct14 ((u _).trans (u _))) (by simpa using sz)
      (PolynomialRingsNs1402.matrix_linear_exists_lem_1514 bs) (PolynomialRingsNs1402.Val.mono linear_recurrence_eq_lem_228 ((u _).trans (u _)) h_eq_hyp_8952)
      (fun p => by rw [add_one_mul]; exact PureShimura.MatrixLinearNs806.Ab.witt_subspace_eq_lem_688 (polynomial_rings_eq_lem_1772 (linear_recurrence_eq_lem_96 p.1) n) (fg p.2)) (polynomial_rings_eq_of_norm_abs_lem W hc) fun Z z x m =>
        (polynomial_rings_eq_lem_5244 (le_trans sd.1 ((polynomial_rings_eq_lem_3516.trans z).trans ((u Z).trans (u _)))) ((n.le_succ.trans linear_recurrence_eq_lem_500).trans (G.mono (G.mono (polynomial_rings_eq_lem_3516.trans z))))
          ((v3 Z (polynomial_rings_eq_lem_3516.trans z) x m).mono (u _)) (polynomial_rings_eq_of_inj_prod_lem Z (polynomial_rings_eq_lem_3516.trans z) x m)).mono ((core_arithmetic_le_lem_4240 (by decide) _).trans (G.le _))
    exact ⟨t, fun j => P (i, j), t0, fun j => ⟨(h _).1, fun m => matrix_linear_le_lem_554 ((h _).2.1 m) (up 30 le_rfl), (h (i, j)).2.2⟩⟩
  have b := ((S.C D).base 3 (by decide) dvd_rfl).1
  refine ⟨M, n + 1, MvpolyPolyCardStruct14.1, MvpolyPolyCardStruct14.2.1, (PolynomialRingsNs1402.matrix_linear_exists_lem_1514 bs).2, (le_trans (by omega) sz).trans (up 3 (by decide)), f1,
    matrix_iff_lem_174 (co G nm s1 MvpolyPolyCardStruct14 (c.mono (u B))) (up 3 (by decide)), (h_eq_hyp_8952 _ le_rfl y (c.mono (u B))).mono (up 2 (by decide)),
    (v3 B le_rfl y c).mono (up 1 (by decide)), fun i => ⟨T _ linear_recurrence_eq_lem_96 ⟨1, fun y m => ?_⟩ (fun Z z x m => (v3 Z z x m).mono (u _)) i,
      T (fun x j => PureShimura.ArtinGaloisNs2080.cont_measurable_norm_eq_lem α k (mvpolyPolyDef_720 (S.C D) j) x) f1 (low lv it cn sl b W d.1.1) (fun Z z x m => ?_) i⟩⟩
  · simpa only [abs_one, one_mul] using IsMatrixLinearLePred76 i _
  · have z' := matrix_linear_eq_lem_12628 sd z
    have := PolynomialRingsNs1402.PolynomialRingsNs882.matrix_eq_lem_1302 (v3 _ (z.trans (u Z)) _ ((abs_exists_lem_268 core_arithmetic_le_lem_6338 complex_analytic_eq_lem_634 abs_subset_lem z'.1 z'.2.1.1 d.1.1 (PolynomialRingsNs1402.core_arithmetic_le_of_matrix_lem_48 s z) m).mono (PolynomialRingsNs1402.PolynomialRingsNs882.CombinatoricsGraphNs6 G le_rfl)))
      (inv_ne_zero (pow_ne_zero k (matrixLinearDef_888 cn d.1.1 m.1.1)))
    simp only [← div_eq_inv_mul] at this
    exact this
variable (cm : PolynomialRingsNs736.CombinatoricsGraphNs366 F) (coeff_sum_mem_lem_80 : PolynomialRingsNs1194.IsPolynomialRingsEqPred1030 F) (va : PolynomialRingsNs1194.IsFinrankLogAbsExistsPred F S) (wr : PolynomialRingsNs1194.IsPolynomialRingsLePred28 F S)
include matrix_linear_le_lem_368 cm coeff_sum_mem_lem_80 va wr
theorem polynomial_rings_eq_lem_6374 {H : ℕ → ℕ} (hH : ∀ x, F^[30] x ≤ H x) {R R' : ℕ} (sd : ArtinGaloisNs818 D R) (l : F (F (F R)) ≤ R') : IsArtinGaloisMemPred6 H (S.C D) R' := by
  have u := abs_eq_lem_1510 G
  have sqrtNormIntegralDef := (u _).trans l
  have l1 := (u _).trans sqrtNormIntegralDef
  have convexMeasureDef_642 := (u _).trans l1
  have core_arithmetic_le_lem_1308 : ∀ x, ContainsSpecialLinear x → ConvexMeasureSitesNs 3 x := fun x b => ⟨by decide, dvd_rfl, le_trans (by decide) b⟩
  have s1 := matrix_linear_eq_lem_12628 sd (u R)
  have N := nm.nm D 3 R sd (core_arithmetic_le_lem_1308 R sd.1)
  obtain ⟨k, linear_recurrence_eq_lem_486, bs⟩ := N.bs
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨y, m, a, e⟩ := cm D R _ sd le_rfl
  have ideal_norm_ideal_iff_lem : CoreArithmeticNs782 D (F R) y := ⟨⟨m.1, e⟩, a⟩
  obtain ⟨t, Q, t0, h⟩ := wr D 3 _ s1 (core_arithmetic_le_lem_1308 _ s1.1) c k linear_recurrence_eq_lem_486 bs
  have cN : c.N ≤ D.n := by simpa using LinearMap.finrank_le_finrank_of_injective (f := c.B.mulVecLin) c.op.2.2.2.1
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 s1.1) c.N 0 := ⟨cN.trans s1.2.1.1⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 s1.1) k 0 := ⟨linear_recurrence_eq_lem_486⟩
  have : CoreArithmeticNs1070 (witt_subspace_le_lem_560 s1.1) ((S.C D).r 3) 0 := ⟨N.r⟩
  refine ⟨matrix_linear_eq_lem_12628 sd convexMeasureDef_642, PolynomialRingsNs1402.core_arithmetic_le_lem_6114 ((coeff_sum_mem_lem_80 D R sd).1.gen R le_rfl 3 (core_arithmetic_le_lem_1308 R sd.1)) l1, matrix_linear_le_lem_554 N.ζ l1, matrix_iff_lem_174 (co G nm s1 (core_arithmetic_le_lem_1308 _ s1.1) ideal_norm_ideal_iff_lem) l, c, k, t⁻¹, y,
    (PolynomialRingsNs1402.matrix_linear_exists_lem_1514 bs).2, (PolynomialRingsNs1402.PolynomialRingsNs882.CombinatoricsGraphNs6 G (polynomial_rings_le_of_abs_lem_2 s1.1 _)).trans sqrtNormIntegralDef, ⟨inv_ne_zero t0, fun I => ⟨Q I, by rw [mul_comm]; exact (h I).1,
      fun ν => matrix_linear_le_lem_554 ((h I).2.1 ν) sqrtNormIntegralDef, fun x v => (congrArg (t⁻¹ * ·) ((h I).2.2 x v)).trans (inv_mul_cancel_left₀ t0 _)⟩⟩, ideal_norm_ideal_iff_lem.mono l1,
    fun B b q lq α p d s => polynomial_rings_eq_of_mvpoly_poly_lem_1356 lv it cn sl ho core_arithmetic_le_lem_6338 complex_analytic_eq_lem_634 abs_subset_lem G nm coeff_sum_mem_lem_80 va (matrix_linear_eq_lem_12628 sd (convexMeasureDef_642.trans b)) (PolynomialRingsNs1402.matrix_linear_exists_lem_1514 bs).2 (linear_recurrence_eq_lem_486.trans (l1.trans b))
      (N.r.trans (l1.trans b)) (ideal_norm_ideal_iff_lem.mono (l1.trans b)) lq p d s (hH B)⟩
theorem matrix_linear_eq_lem_220 (D : PolynomialRingsNs280) (R : ℕ) (sd : ArtinGaloisNs818 D R) : IsArtinGaloisMemPred6 (IsCombinatoricsGraphLePred60^[3] F) (S.C D) (IsCombinatoricsGraphLePred60^[3] F R) := by
  rw [PolynomialRingsNs1402.abs_le_lem_1068]
  exact polynomial_rings_eq_lem_6374 lv it cn sl ho core_arithmetic_le_lem_6338 complex_analytic_eq_lem_634 abs_subset_lem matrix_linear_le_lem_368 G nm cm coeff_sum_mem_lem_80 va wr (polynomial_rings_le_lem_860 G (by norm_num)) sd (polynomial_rings_le_lem_860 G (j := 3) (by norm_num) R)

end PureShimuraBounds.ArtinGaloisNs2080.PolynomialRingsNs596
