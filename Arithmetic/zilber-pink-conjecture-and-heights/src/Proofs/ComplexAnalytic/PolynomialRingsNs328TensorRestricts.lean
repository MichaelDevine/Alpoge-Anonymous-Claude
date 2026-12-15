import Proofs.PolynomialRings.PolynomialRingsNs328MatrixLinearNs2450

set_option autoImplicit false
noncomputable section
namespace PureShimura.N.PolynomialRingsNs328
open Matrix Complex Filter Topology PureShimura.PolynomialRingsNs280 MatrixLinearNs642.B PureShimura.N.CoreArithmeticNs322 PureShimura.N.MatrixLinearNs2780 Metric MvPolynomial
open MatrixLinearNs2372.Count2 (polynomial_rings_eq_lem_5644 MatrixLinearNs100 ComplexAnalyticNs60 matrix_linear_prop_of_mvpoly_poly_lem_16 Germ IsMvpolyPolyAbsExistsPred20)
open PureShimura.N.CoreArithmeticNs2508 (complexAnalyticDef_2 polynomial_rings_prop_lem_12)
variable {D : PolynomialRingsNs280}

def TensorRestricts (V : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (p : IsPolynomialRingsEqPred490 D.n ℝ) (v : CoreArithmeticNs1920 D.n ℤ) : Prop := ∃ (y : ℂ → IsPolynomialRingsEqPred490 D.n ℝ) (w : ℂ → CoreArithmeticNs1920 D.n ℂ),
  D.ArtinGaloisNs2220 y ∧ MatrixLinearNs2372.ComplexAnalyticNs154 (MatrixLinearNs2372.artinGaloisDef_934 w) ∧ y 0 = p ∧ w 0 = v.map (Int.cast : ℤ → ℂ) ∧ MatrixLinearNs2372.IsMvpolyPolyMatrixExistsPred142 1 (MatrixLinearNs2372.artinGaloisDef_934 w) ∧
    ∀ t ∈ ball (0 : ℂ) 1, y t ∈ V ∧ D.WittSubspacePointsNs4 (w t) (y t)
def PolynomialRingsNs2228 (V : Set (IsPolynomialRingsEqPred490 D.n ℝ)) (T : ℝ) (p : IsPolynomialRingsEqPred490 D.n ℝ) (v : CoreArithmeticNs1920 D.n ℤ) : Prop :=
  p ∈ V ∧ D.WittSubspacePointsNs4 (v.map (Int.cast : ℤ → ℂ)) p ∧ ∀ i j, |(v i j : ℝ)| ≤ T
def CoreArithmeticNs3092 (a : D.MatrixLinearNs1498) (B : ℝ) (s : Set (IsPolynomialRingsEqPred490 D.n ℝ)) : Set (IsPolynomialRingsEqPred490 D.n ℝ) := {y | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ∃ x ∈ s,
  D.SchemesCurvesNs116 (a.sumDef_266 fun j => I * t j) x y ∧ ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
def IsConvexMeasureExistsPred2 (g : CoreArithmeticNs1920 D.n ℂ) (x : IsPolynomialRingsEqPred490 D.n ℝ) : IsPolynomialRingsEqPred490 D.n ℝ := Classical.epsilon fun y => IsTensorLiouvilleMemPred2 D g x y
theorem sumDef_200 : D.y₀ ∈ D.X := mem_connectedComponentIn D.mem

theorem abs_le_of_norm_lem_10 (a : D.MatrixLinearNs1498) {k M : ℕ} {v : CoreArithmeticNs1920 D.n ℤ} {B c : ℝ}
    (h : ∀ (ζ : Fin (a.m + k) → ℂ) (t : Fin a.m → ℝ) y, (∀ j, ‖ζ (Fin.castAdd k j) - I * (t j / (2 * M) : ℝ)‖ ≤ 2) →
      (∀ i, ‖ζ (Fin.natAdd a.m i)‖ ≤ 2) → ‖y + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ |B| →
      v.map (Int.cast : ℤ → ℂ) * D.artinGaloisDef_152 y = D.artinGaloisDef_152 y * v.map (Int.cast : ℤ → ℂ) → ‖matrix_linear_prop_of_mvpoly_poly_lem_16 (IsSubmoduleIffPred42 a v) ζ‖ ≤ c)
    (e : (Fin D.n × Fin D.n) ⊕ Fin k) (l : Fin (a.m + k)) : |(IsSubmoduleIffPred42 a v e l : ℝ)| ≤ c := by
  have s : ∀ i, ‖(Pi.single l 1 : _ → ℂ) i‖ ≤ 2 := fun i => by rw [Pi.single_apply]; split_ifs <;> norm_num
  have := (norm_le_pi_norm _ e).trans (h (Pi.single l 1) 0 0 (fun j => by simpa using s _) (fun i => s _) (by simp)
    (by rw [matrix_eq_lem_994, matrix_linear_eq_lem_13338, map_zero, Matrix.map_zero _ ofReal_zero, mul_zero, zero_mul]))
  simpa [matrix_linear_prop_of_mvpoly_poly_lem_16, Pi.single_apply] using this

variable (artinGaloisDef_260 : IsArtinGaloisExistsPred448) {x₀ y₁ : IsPolynomialRingsEqPred490 D.n ℝ} (h₀ : x₀ ∈ D.X)
include artinGaloisDef_260 h₀
theorem witt_eq_of_prime_lem_20 {g : CoreArithmeticNs1920 D.n ℂ} (u : MatrixLinearNs34 D g) (t : IsTensorLiouvilleMemPred2 D g x₀ y₁) : IsConvexMeasureExistsPred2 g x₀ = y₁ :=
  (((artinGaloisDef_260 D).2.2 x₀ h₀).2.2.2 _ _ u t).1 _ (Classical.epsilon_spec (p := fun y => IsTensorLiouvilleMemPred2 D g x₀ y) ⟨_, t⟩)
theorem sum_iff_lem {v : CoreArithmeticNs1920 D.n ℤ} (h : D.WittSubspacePointsNs4 (v.map (Int.cast : ℤ → ℂ)) x₀) :
    v.map (Int.cast : ℤ → ℂ) * D.artinGaloisDef_152 x₀ = D.artinGaloisDef_152 x₀ * v.map (Int.cast : ℤ → ℂ) := by
  have e : v.map (Int.cast : ℤ → ℂ) = (v.map (Int.cast : ℤ → ℝ)).map ofReal := Matrix.ext fun _ _ => (ofReal_intCast _).symm
  rw [e] at h ⊢
  have := congrArg ofRealHom.mapMatrix (((artinGaloisDef_260 D).2.2 x₀ h₀).2.2.1 _ h)
  rw [map_mul, map_mul] at this
  rw [matrix_eq_lem_994]
  exact this

theorem abs_ne_zero_of_mvpoly_poly_lem_22 (abelian_heights_le_lem_94 : IsAbsExistsPred366) {g : ℂ → CoreArithmeticNs1920 D.n ℂ} (matrix_linear_eq_lem_6810 : PolynomialRingsRingNs (coreArithmeticDef_1116 0) g) (complex_analytic_eq_lem_432 : ∀ s, MatrixLinearNs34 D (g s)) (t : IsTensorLiouvilleMemPred2 D (g 0) x₀ y₁) :
    AnalyticAt ℂ (fun s => D.co D.y₀ (IsConvexMeasureExistsPred2 (g s) x₀)) 0 ∧ ∀ᶠ s in 𝓝 0, IsTensorLiouvilleMemPred2 D (g s) x₀ (IsConvexMeasureExistsPred2 (g s) x₀) := by
  obtain ⟨Φ, core_arithmetic_mem_of_det_lem, -, val_fld_2292⟩ := abelian_heights_le_lem_94 D _ sumDef_200 y₁ t.1
  have i := polynomial_rings_prop_lem_12 (complex_analytic_eq_lem_432 0)
  have h_eq_hyp_7766 : AnalyticAt ℂ (F := CoreArithmeticNs2252 D.n) (fun s => g s * complexAnalyticDef_2 (g 0)) 0 := (matrix_linear_eq_lem_6810.mul (PolynomialRingsRingNs.const _)).matrix_linear_eq_lem_6810
  have T : Tendsto (fun s => g s * complexAnalyticDef_2 (g 0)) (𝓝 0) (𝓝 1) := by rw [← i]; exact h_eq_hyp_7766.continuousAt
  have ev : ∀ᶠ s in 𝓝 0, IsTensorLiouvilleMemPred2 D (g s) x₀ (IsConvexMeasureExistsPred2 (g s) x₀) ∧ Φ (g s * complexAnalyticDef_2 (g 0)) = D.co D.y₀ (IsConvexMeasureExistsPred2 (g s) x₀) :=
    (T.eventually (val_fld_2292 _ univ_mem)).mono fun s e => by
      have u := matrix_linear_eq_lem_2506 (complex_analytic_eq_lem_432 s) (matrix_linear_eq_lem_110 (complex_analytic_eq_lem_432 0) i)
      obtain ⟨y, -, b, c⟩ := e u
      rw [(((artinGaloisDef_260 D).2.2 x₀ h₀).2.2.2 _ _ (complex_analytic_eq_lem_432 0) t).2.1 _ _ u, mul_assoc, mul_eq_one_comm.1 i, mul_one] at b
      rw [witt_eq_of_prime_lem_20 artinGaloisDef_260 h₀ (complex_analytic_eq_lem_432 s) b]
      exact ⟨b, c.symm⟩
  exact ⟨(core_arithmetic_mem_of_det_lem.comp_of_eq h_eq_hyp_7766 i).congr (ev.mono fun _ e => e.2), ev.mono fun _ e => e.1⟩

variable {a : D.MatrixLinearNs1498} {k M : ℕ} {ξ : Fin k → IsPolynomialRingsEqPred490 D.n ℂ} (hξ : ∀ i, D.pm x₀ *ᵥ ξ i = ξ i) {r : ℝ} {V : Set (IsPolynomialRingsEqPred490 D.n ℝ)}
include hξ
theorem mvpolyPolyDef_12 {p : (Fin a.m → ℂ) × (Fin k → ℂ)} (t : IsTensorLiouvilleMemPred2 D (G a ξ p) x₀ y₁) (z : Fin a.m → ℂ) (y : IsPolynomialRingsEqPred490 D.n ℝ) :
    D.SchemesCurvesNs116 (a.sumDef_266 z) y₁ y ↔ IsTensorLiouvilleMemPred2 D (G a ξ ((z, 0) + p)) x₀ y := by
  rw [convex_measure_eq_lem_5582 a ξ artinGaloisDef_260]
  exact (((artinGaloisDef_260 D).2.2 x₀ h₀).2.2.2 _ _ (matrix_linear_prop_lem_1686 a artinGaloisDef_260 h₀ hξ p) t).2.1 _ _ (matrix_linear_mem_lem_592 a artinGaloisDef_260 z)

theorem tensor_liouville_le_lem_2 (abelian_heights_le_lem_94 : IsAbsExistsPred366) {Q : (Fin D.n × Fin D.n → ℂ) → (Fin (a.m + k) → ℂ) → Prop} {v : CoreArithmeticNs1920 D.n ℤ} {p : Fin (a.m + k) → ℂ}
    (t : IsTensorLiouvilleMemPred2 D (G a ξ (P M r p)) x₀ y₁) (hQ : ∀ᶠ ζ in 𝓝 p, (IsTensorLiouvilleMemPred2 D (G a ξ (P M r ζ)) x₀ y₁ → ζ = p) ∧
      ∀ d y, IsTensorLiouvilleMemPred2 D (G a ξ (P M r ζ)) x₀ y → Q d ζ → y ∈ V ∧ D.WittSubspacePointsNs4 (matrixDef d) y)
    (h : Germ Q (fun e => v e.1 e.2) p) : TensorRestricts V y₁ v := by
  obtain ⟨d, ζ, h1, h2, rfl, h4, h5, core_arithmetic_eq_lem_23628, h7⟩ := h
  choose H H0 hH using h7
  obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406⟩ := abs_ne_zero_of_mvpoly_poly_lem_22 artinGaloisDef_260 h₀ abelian_heights_le_lem_94 (g := fun s => G a ξ (P M r (ζ s)))
    (matrix_linear_eq_lem_14042 a ξ (polynomial_rings_eq_lem_7300 M r (core_arithmetic_iff_lem_476.2 h2)).1 (polynomial_rings_eq_lem_7300 M r (core_arithmetic_iff_lem_476.2 h2)).2) (fun s => matrix_linear_prop_lem_1686 a artinGaloisDef_260 h₀ hξ _) t
  obtain ⟨ρ, c1, c2⟩ := matrix_linear_prop_lem_2074 (mvpoly_poly_eq_lem_1986.eventually_analyticAt.and (h1.eventually_analyticAt.and (polynomial_rings_eq_lem_4406.and
    ((h2.continuousAt.eventually hQ).and (core_arithmetic_eq_lem_23628.and (eventually_all.2 fun e => eventually_all.2 (hH e)))))))
  have e : IsConvexMeasureExistsPred2 (G a ξ (P M r (ζ (ρ * 0)))) x₀ = y₁ := by rw [mul_zero]; exact witt_eq_of_prime_lem_20 artinGaloisDef_260 h₀ (matrix_linear_prop_lem_1686 a artinGaloisDef_260 h₀ hξ _) t
  refine ⟨fun t => IsConvexMeasureExistsPred2 (G a ξ (P M r (ζ (ρ * t)))) x₀, fun t => matrixDef (d (ρ * t)), ⟨artin_galois_prop_lem_1672 fun t ht => (c1 t ht).1,
    fun t ht => (c1 t ht).2.2.1.1, by_contra fun n => h5 (c2 (fun s => ζ s = ζ 0) fun t ht => (c1 t ht).2.2.2.1.1 ?_)⟩,
    artin_galois_prop_lem_1672 (f := d) fun t ht => (c1 t ht).2.1, e, ?_, fun j => ⟨H (j 0) (j 1), H0 _ _, fun t ht => ?_⟩,
    fun t ht => (c1 t ht).2.2.2.1.2 _ _ (c1 t ht).2.2.1 (c1 t ht).2.2.2.2.1⟩
  · have m : IsConvexMeasureExistsPred2 (G a ξ (P M r (ζ (ρ * t)))) x₀ = y₁ := (by_contra fun m => n ⟨t, ht, m⟩ : _ = _).trans e
    rw [← m]
    exact (c1 t ht).2.2.1
  · change matrixDef (d (ρ * 0)) = _
    rw [mul_zero, h4]
    rfl
  · refine (congrArg (eval · _) (funext fun i => ?_)).trans ((c1 t ht).2.2.2.2.2 (j 0) (j 1))
    fin_cases i <;> rfl

theorem card_eq_lem_12 {v : CoreArithmeticNs1920 D.n ℤ} {s : Fin (a.m + k) → ℂ} (h : matrix_linear_prop_of_mvpoly_poly_lem_16 (IsSubmoduleIffPred42 a v) s = 0) (ζ : Fin (a.m + k) → ℂ) :
    (G a ξ (P M r (ζ + s)))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r (ζ + s)) =
      (G a ξ (P M r ζ))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r ζ) := by
  have c : Commute (v.map (Int.cast : ℤ → ℂ)) (ad D.L ℂ (a.sumDef_266 ((2 * M : ℂ) • fun j => s (Fin.castAdd k j)))) := by
    rw [matrix_linear_eq_zero_lem_604, map_smul, matrix_linear_eq_lem_13338, map_smul, ← matrix_linear_eq_lem_13338]
    exact Commute.smul_right (sub_eq_zero.1 (Matrix.ext fun i j => (polynomial_rings_eq_lem_6480 a v s i j).symm.trans (congrFun h _))).symm _
  have c' : Commute (v.map (Int.cast : ℤ → ℂ)) (D.e2 (a.sumDef_266 ((2 * M : ℂ) • fun j => s (Fin.castAdd k j)))) :=
    ((Commute.one_right _).add_right c).add_right ((c.pow_right 2).smul_right _)
  rw [convex_measure_eq_lem_6886 M r ζ fun i => (polynomial_rings_eq_lem_4168 a v s i).symm.trans (congrFun h _), convex_measure_eq_lem_5582 a ξ artinGaloisDef_260, Matrix.mul_inv_rev, mul_assoc, mul_assoc,
    ← mul_assoc (v.map _), c'.eq, mul_assoc, nonsing_inv_mul_cancel_left _ _ (matrix_linear_mem_lem_592 a artinGaloisDef_260 _).1, mul_assoc]

variable (abelian_heights_le_lem_94 : IsAbsExistsPred366) (hM : 0 < M) {κ : Type} [Fintype κ] {θ : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (hV : MatrixLinearNs2372.F.Closed2 D.X (MatrixLinearNs2372.F.polynomial_rings_iff_lem_218 θ) V) {η : ℝ}
  (val_fld_3528 : 0 < η) {Θ : (Fin a.m → ℂ) × IsPolynomialRingsEqPred490 D.n ℂ → κ → ℂ}
  (matrix_linear_eq_lem_6810 : AnalyticOnNhd ℂ Θ (ball 0 (Real.exp (Real.pi * η / M)) ×ˢ ball (D.co D.y₀ x₀) η))
  (coreArithmeticDef_2634 : ∀ᶠ x in 𝓝[D.X] x₀, ∀ z y, (∀ j, -η < (z j).im) → D.SchemesCurvesNs116 (a.sumDef_266 z) x y →
    MatrixLinearNs2372.ConvexMeasureNs1122 (Θ (fun j => MatrixLinearNs2372.ex (z j / (2 * M)), D.co D.y₀ x)) (θ y))
include abelian_heights_le_lem_94 val_fld_3528 in
theorem IsSuppAbsLePred {W : Set (IsPolynomialRingsEqPred490 D.n ℝ)} (hW : W ∈ 𝓝[D.X] x₀) : ∃ (ψ : (Fin k → ℂ) → IsPolynomialRingsEqPred490 D.n ℂ) (r : ℝ), 0 < r ∧ ∀ u ∈ ball 0 r,
    AnalyticAt ℂ ψ u ∧ ψ u ∈ ball (D.co D.y₀ x₀) η ∧ ∃ x ∈ W, IsTensorLiouvilleMemPred2 D (G a ξ (0, u)) x₀ x ∧ D.co D.y₀ x = ψ u := by
  obtain ⟨Φ, core_arithmetic_mem_of_det_lem, -, val_fld_2292⟩ := abelian_heights_le_lem_94 D _ sumDef_200 x₀ h₀
  have i : AnalyticAt ℂ (fun u : Fin k → ℂ => ((0 : Fin a.m → ℂ), u)) 0 := analyticAt_const.prod analyticAt_id
  have h_mem_hyp_1194 : AnalyticAt ℂ (fun u => Φ (G a ξ (0, u))) 0 :=
    (core_arithmetic_mem_of_det_lem.comp_of_eq (discr_eq_zero_lem a ξ 0) (convex_measure_eq_zero_lem_32 a ξ)).comp_of_eq i rfl
  have ev : ∀ᶠ u in 𝓝 0, ∃ x ∈ W, IsTensorLiouvilleMemPred2 D (G a ξ (0, u)) x₀ x ∧ D.co D.y₀ x = Φ (G a ξ (0, u)) :=
    (((tendsto_sum_eq_lem a ξ).comp i.continuousAt).eventually (val_fld_2292 W hW)).mono fun u e => e (matrix_linear_prop_lem_1686 a artinGaloisDef_260 h₀ hξ _)
  obtain ⟨x, -, t, e⟩ := ev.self_of_nhds
  rw [show G a ξ (0, 0) = 1 from convex_measure_eq_zero_lem_32 a ξ] at t
  rw [(((artinGaloisDef_260 D).2.2 x₀ h₀).2.2.2 _ _ matrix_linear_eq_zero_lem_90 (det_ne_zero_lem_2 h₀)).1 x t] at e
  rw [e]
  exact ⟨_, Metric.eventually_nhds_iff_ball.1 (h_mem_hyp_1194.eventually_analyticAt.and
    ((h_mem_hyp_1194.continuousAt.eventually_mem (ball_mem_nhds _ val_fld_3528)).and ev))⟩

include abelian_heights_le_lem_94 hM hV val_fld_3528 matrix_linear_eq_lem_6810 coreArithmeticDef_2634
theorem artin_galois_eq_lem_7100 : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ → r ≤ 1 / 4 → ∃ (n : ℕ) (F : Fin n → (Fin (a.m + k) → ℂ) → ℂ),
    (∀ q ∈ closure (polynomial_rings_eq_lem_5644 '' {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r}), ∀ i, AnalyticAt ℂ (F i) q) ∧
    ∀ ζ y, (∀ j, -r < ((P M r ζ).1 j).im) → ‖(P M r ζ).2‖ < r → IsTensorLiouvilleMemPred2 D (G a ξ (P M r ζ)) x₀ y →
      (y ∈ V ↔ ∀ i, F i (polynomial_rings_eq_lem_5644 ζ) = 0) := by
  obtain ⟨ψ, r₁, abelianHeightsDef_526, hψ⟩ := IsSuppAbsLePred artinGaloisDef_260 h₀ hξ abelian_heights_le_lem_94 val_fld_3528 (a := a) coreArithmeticDef_2634
  obtain ⟨n, Q, hQ⟩ := mvpoly_poly_exists_lem_76 hV
  clear coreArithmeticDef_2634 hV abelian_heights_le_lem_94
  refine ⟨min r₁ η, lt_min abelianHeightsDef_526 val_fld_3528, fun r abelianHeightsDef_526 r1 r2 => ⟨n, fun i q => eval (Θ (fun j => Real.exp (Real.pi * r / M) *
    q (Fin.castAdd k j), ψ fun i => matrixLinearDef_900 (q (Fin.natAdd a.m i)))) (Q i), fun q hq i => ?_, fun ζ y h1 h2 t => ?_⟩⟩
  · obtain ⟨witt_subspace_eq_lem_336, u, hu, e⟩ : q ∈ closedBall 0 1 ∩ (fun q i => q (Fin.natAdd a.m i)) ⁻¹'
        ((fun u i => exp (2 * Real.pi * I * (u i + I))) '' closedBall (0 : Fin k → ℂ) r) := by
      refine closure_minimal ?_ (isClosed_closedBall.inter
        (((isCompact_closedBall _ _).image (by fun_prop)).isClosed.preimage (by fun_prop))) hq
      rintro _ ⟨ζ, ⟨b, c⟩, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_), _,
        mem_closedBall_zero_iff.2 c.le, funext fun i => by simp only [P, polynomial_rings_eq_lem_5644, sub_add_cancel]⟩
      rw [polynomial_rings_eq_lem_5644, norm_exp, Real.exp_le_one_iff]
      simpa using mul_nonneg Real.two_pi_pos.le (b j)
    rw [mem_closedBall_zero_iff] at witt_subspace_eq_lem_336 hu
    have l := fun i => polynomial_rings_eq_of_norm_lem_12 (((norm_le_pi_norm u i).trans hu).trans r2)
    simp only [fun i => show exp (2 * Real.pi * I * (u i + I)) = q (Fin.natAdd a.m i) from congrFun e i] at l
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, -⟩ := hψ u (mem_ball_zero_iff.2 (hu.trans_lt (r1.trans_le (min_le_left _ _))))
    have c : ∀ j, AnalyticAt ℂ (fun q : Fin (a.m + k) → ℂ => q j) q := core_arithmetic_iff_lem_476.2 analyticAt_id
    have e' : (fun i => matrixLinearDef_900 (q (Fin.natAdd a.m i))) = u := funext fun i => (l i).1
    have c1 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) i => matrixLinearDef_900 (q (Fin.natAdd a.m i))) q :=
      core_arithmetic_iff_lem_476.1 fun i => (l i).2.comp_of_eq (c _) rfl
    have c2 : AnalyticAt ℂ (fun (q : Fin (a.m + k) → ℂ) j => (Real.exp (Real.pi * r / M) : ℂ) * q (Fin.castAdd k j)) q :=
      core_arithmetic_iff_lem_476.1 fun j => analyticAt_const.mul (c _)
    refine MatrixLinearNs2372.Count2.mvpoly_poly_eq_lem_776 _ q (core_arithmetic_iff_lem_476.2 ((matrix_linear_eq_lem_6810 _ ⟨mem_ball_zero_iff.2 ((pi_norm_lt_iff (Real.exp_pos _)).2 fun j => ?_),
      ?_⟩).comp_of_eq (c2.prod (mvpoly_poly_eq_lem_1986.comp_of_eq c1 e')) rfl)) (Q i)
    · refine (norm_mul _ _).trans_lt ((mul_le_of_le_one_right (norm_nonneg _) ((norm_le_pi_norm q _).trans witt_subspace_eq_lem_336)).trans_lt ?_)
      rw [Complex.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_exp]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (r1.trans_le (min_le_right _ _)) Real.pi_pos) (Nat.cast_pos.2 hM)
    · rwa [← e'] at polynomial_rings_eq_lem_4406
  · obtain ⟨-, -, x, m, t', e⟩ := hψ _ (mem_ball_zero_iff.2 (h2.trans (r1.trans_le (min_le_left _ _))))
    have := m _ y (fun j => (neg_lt_neg (r1.trans_le (min_le_right _ _))).trans (h1 j)) ((mvpolyPolyDef_12 artinGaloisDef_260 h₀ hξ t' _ y).2 (by
      rwa [Prod.mk_add_mk, add_zero, zero_add]))
    rw [e] at this
    have e1 : (fun j => (Real.exp (Real.pi * r / M) : ℂ) * polynomial_rings_eq_lem_5644 ζ (Fin.castAdd k j)) =
        fun j => MatrixLinearNs2372.ex ((P M r ζ).1 j / (2 * M)) := funext fun j => by
      simp only [MatrixLinearNs2372.ex, polynomial_rings_eq_lem_5644, P]
      rw [ofReal_exp, ← exp_add, sub_div, mul_div_cancel_left₀ _ (MatrixLinearNs14 hM)]
      congr 1
      push_cast
      linear_combination (Real.pi * r / M : ℂ) * I_mul_I
    have e2 : (fun i => matrixLinearDef_900 (polynomial_rings_eq_lem_5644 ζ (Fin.natAdd a.m i))) = (P M r ζ).2 := funext fun i => by
      simpa only [P, polynomial_rings_eq_lem_5644, sub_add_cancel] using (polynomial_rings_eq_of_norm_lem_12 (((norm_le_pi_norm _ i).trans h2.le).trans r2)).1
    exact hQ y t.1 _ (by rw [e1, e2]; exact this)

omit hξ
theorem core_arithmetic_eq_lem_236 (h0 : IsMvpolyPolyAbsExistsPred20) (sl : IsSumEventuallyPred8) (B : ℝ) {ε : ℝ} (hε : 0 < ε) : ∃ s ∈ 𝓝[D.X] x₀, MatrixLinearNs2450 ε (PolynomialRingsNs2228 V) (TensorRestricts V) (CoreArithmeticNs3092 a B s) := by
  classical
  obtain ⟨k, ξ, hξ, s1, O, hO, s2⟩ := sl D a x₀ h₀
  replace s1 : ∀ O ∈ 𝓝 0, {x | ∃ p ∈ O, IsTensorLiouvilleMemPred2 D (G a ξ p) x₀ x} ∈ 𝓝[D.X] x₀ := s1
  replace s2 : ∀ p ∈ O, ∀ p' ∈ O, ∀ x, IsTensorLiouvilleMemPred2 D (G a ξ p) x₀ x → IsTensorLiouvilleMemPred2 D (G a ξ p') x₀ x → p = p' := s2
  obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 hO
  obtain ⟨r₁, abelianHeightsDef_526, hr⟩ := artin_galois_eq_lem_7100 artinGaloisDef_260 h₀ hξ abelian_heights_le_lem_94 hM hV val_fld_3528 matrix_linear_eq_lem_6810 coreArithmeticDef_2634
  obtain ⟨r, abelianHeightsDef_526, r1⟩ := exists_between (lt_min abelianHeightsDef_526 (lt_min δ0 (by norm_num : (0 : ℝ) < 1 / 4)))
  rw [lt_min_iff, lt_min_iff] at r1
  obtain ⟨n, F, PolynomialRingsNs1186, MatrixLinearNs1124⟩ := hr r abelianHeightsDef_526 r1.1 r1.2.2.le
  obtain ⟨R, hR⟩ := rel a ξ M r x₀
  obtain ⟨c, c1, hc⟩ := norm_abs_sum_le_lem_24 a (k := k) M hM B
  clear hr coreArithmeticDef_2634 matrix_linear_eq_lem_6810 hV sl
  have complex_analytic_eq_lem_432 := matrix_linear_prop_lem_1686 a artinGaloisDef_260 h₀ hξ
  simp only [fun p => (inv_eq_right_inv (polynomial_rings_prop_lem_12 (complex_analytic_eq_lem_432 p))).symm] at hR
  have abs_ne_zero_lem_140 : ∀ {ζ y} d, IsTensorLiouvilleMemPred2 D (G a ξ (P M r ζ)) x₀ y → (MatrixLinearNs100 R d ζ ↔ D.WittSubspacePointsNs4 (matrixDef d) y) := fun d t =>
    (hR d _).trans ((((artinGaloisDef_260 D).2.2 x₀ h₀).2.2.2 _ _ (complex_analytic_eq_lem_432 _) t).2.2 _).symm
  have hE : ∀ ζ, ComplexAnalyticNs60 F (fun i j => if i = j then 1 else 0) ζ ↔ ∀ i, F i (polynomial_rings_eq_lem_5644 ζ) = 0 := fun ζ => by simp [ComplexAnalyticNs60]
  let 𝔉 : Set (Fin (a.m + k) → ℂ) := {ζ | ∃ t : Fin a.m → ℝ, (∀ j, 0 ≤ t j) ∧ ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r ∧
    (∃ x, IsTensorLiouvilleMemPred2 D (G a ξ ((-fun j => I * (t j : ℂ), 0) + P M r ζ)) x₀ x) ∧ IsTensorLiouvilleMemPred2 D (G a ξ (P M r ζ)) x₀ (IsConvexMeasureExistsPred2 (G a ξ (P M r ζ)) x₀) ∧
      ‖IsConvexMeasureExistsPred2 (G a ξ (P M r ζ)) x₀ + ∑ j, (t j / 2) • fun i => (a.N j i : ℝ)‖ ≤ B}
  have sub : 𝔉 ⊆ {ζ | (∀ j, 0 ≤ (ζ j).im) ∧ ‖(P M r ζ).2‖ < r} :=
    fun ζ ⟨t, ht, e, _⟩ => ⟨fun j => ((box hM e abelianHeightsDef_526 r1.2.2.le ht).1 j).1, (sum_ne_zero_of_abs_lem hM e).2⟩
  obtain ⟨C, hC⟩ := h0 _ (Finset.univ.sup fun l => (R l).totalDegree) (Fin D.n × Fin D.n)
    ((Fin D.n × Fin D.n) ⊕ (Fin D.n × Fin D.n)) ((Fin D.n × Fin D.n) ⊕ Fin k) (Fin n) (Fin n) F 𝔉 1
    (fun ζ ⟨t, ht, e, _⟩ => (box hM e abelianHeightsDef_526 r1.2.2.le ht).1) (fun q hq => PolynomialRingsNs1186 q (closure_mono (Set.image_mono sub) hq)) ε hε
  refine ⟨_, s1 _ (ball_mem_nhds 0 abelianHeightsDef_526), C * c ^ ε, fun T S v hT hS hcard => ?_⟩
  obtain ⟨S', hS', rfl⟩ := (Finset.subset_set_image_iff (s := 𝔉) (f := fun ζ => IsConvexMeasureExistsPred2 (G a ξ (P M r ζ)) x₀)).1 fun y hy => by
    obtain ⟨t, ht, x, ⟨p, m, u⟩, w, b⟩ := (hS y hy).1
    obtain ⟨ζ, e⟩ := surj_norm_le_lem r hM ((fun j => I * (t j : ℂ), 0) + p)
    have e' : (-fun j => I * (t j : ℂ), 0) + P M r ζ = p := by
      rw [e]; exact Prod.ext (neg_add_cancel_left _ _) (by simp)
    have w' := (mvpolyPolyDef_12 artinGaloisDef_260 h₀ hξ u _ y).1 w
    rw [← e] at w'
    have f := witt_eq_of_prime_lem_20 artinGaloisDef_260 h₀ (complex_analytic_eq_lem_432 _) w'
    exact ⟨ζ, ⟨t, ht, by rw [e']; exact mem_ball_zero_iff.1 m, ⟨x, by rw [e']; exact u⟩, by rwa [f], by rwa [f]⟩, f⟩
  have hS2 := fun ζ (h : ζ ∈ S') => (hS _ (Finset.mem_image_of_mem _ h)).2
  have hT' : T ≤ c * T := le_mul_of_one_le_left (by linarith) c1
  have matrix_le_lem_204 : ∀ (v : CoreArithmeticNs1920 D.n ℤ) ζ, MatrixLinearNs100 R (fun e => (v e.1 e.2 : ℂ)) ζ ↔
      D.WittSubspacePointsNs4 ((G a ξ (P M r ζ))⁻¹ * v.map (Int.cast : ℤ → ℂ) * G a ξ (P M r ζ)) x₀ := fun v => hR _
  have matrix_linear_eq_lem_6312 : ∀ {ζ y} (v : CoreArithmeticNs1920 D.n ℤ), IsTensorLiouvilleMemPred2 D (G a ξ (P M r ζ)) x₀ y →
      (MatrixLinearNs100 R (fun e => (v e.1 e.2 : ℂ)) ζ ↔ D.WittSubspacePointsNs4 (v.map (Int.cast : ℤ → ℂ)) y) := fun v => abs_ne_zero_lem_140 _
  have key : ∀ v : CoreArithmeticNs1920 D.n ℤ, (∀ i j, |(v i j : ℝ)| ≤ T) → (∀ e j, |(IsSubmoduleIffPred42 a (k := k) v e j : ℝ)| ≤ c * T) ∧
      (∀ s ζ, matrix_linear_prop_of_mvpoly_poly_lem_16 (IsSubmoduleIffPred42 a v) s = 0 → MatrixLinearNs100 R (fun e => (v e.1 e.2 : ℂ)) ζ → MatrixLinearNs100 R (fun e => (v e.1 e.2 : ℂ)) (ζ + s)) ∧
      ∀ p ∈ S', MatrixLinearNs100 R (fun e => (v e.1 e.2 : ℂ)) p → ‖matrix_linear_prop_of_mvpoly_poly_lem_16 (IsSubmoduleIffPred42 a v) p‖ ≤ c * T := fun v b => by
    refine ⟨abs_le_of_norm_lem_10 a (hc v T hT b), fun s ζ hs h => ?_, fun p hp h => ?_⟩
    · rwa [matrix_le_lem_204, card_eq_lem_12 artinGaloisDef_260 h₀ hξ hs ζ, ← matrix_le_lem_204]
    · obtain ⟨t, ht, e, -, w, b'⟩ := hS' hp
      exact hc v T hT b p t _ (box hM e abelianHeightsDef_526 r1.2.2.le ht).2.1 (box hM e abelianHeightsDef_526 r1.2.2.le ht).2.2.1
        (b'.trans (le_abs_self _)) (sum_iff_lem artinGaloisDef_260 w.1 ((matrix_linear_eq_lem_6312 v w).1 h))
  obtain ⟨p, hp, p', hp', hG⟩ := hC (c * T) S' (fun ζ e => v (IsConvexMeasureExistsPred2 (G a ξ (P M r ζ)) x₀) e.1 e.2)
    (fun i j => if i = j then 1 else 0) R (hT.trans hT')
    (fun l => Finset.le_sup (f := fun l => (R l).totalDegree) (Finset.mem_univ l))
    (fun p hp => by
      obtain ⟨t, ht, e, -, w, -⟩ := hS' hp
      exact ⟨hS' hp, (hE p).2 ((MatrixLinearNs1124 _ _ (box hM e abelianHeightsDef_526 r1.2.2.le ht).2.2.2 (sum_ne_zero_of_abs_lem hM e).2 w).1 (hS2 p hp).1),
        (matrix_linear_eq_lem_6312 (v _) w).2 (hS2 p hp).2.1, fun e => ((hS2 p hp).2.2 _ _).trans hT'⟩)
    (fun p' hp' => ⟨_, key (v _) (hS2 p' hp').2.2⟩)
    (by
      rw [Real.mul_rpow (by linarith) (by linarith), ← mul_assoc]
      exact hcard.trans_le (Nat.cast_le.2 Finset.card_image_le))
  obtain ⟨t, ht, e, ⟨x, u⟩, w, -⟩ := hS' hp
  have ev : ∀ᶠ ζ in 𝓝 p, ‖(-fun j => I * (t j : ℂ), 0) + P M r ζ‖ < r :=
    (continuous_const.add (cont_eq_zero_lem_2 M r)).norm.continuousAt.eventually_lt continuousAt_const e
  exact ⟨_, Finset.mem_image_of_mem _ hp, _, Finset.mem_image_of_mem _ hp', tensor_liouville_le_lem_2 artinGaloisDef_260 h₀ hξ abelian_heights_le_lem_94
    (Q := fun d ζ => ComplexAnalyticNs60 F (fun i j => if i = j then 1 else 0) ζ ∧ MatrixLinearNs100 R d ζ) w (ev.mono fun ζ e' =>
      ⟨fun w' => inj_surj_eq_lem_2 r hM (add_left_cancel (s2 _ (hδ (mem_ball_zero_iff.2 (e'.trans r1.2.1))) _
        (hδ (mem_ball_zero_iff.2 (e.trans r1.2.1))) x ((mvpolyPolyDef_12 artinGaloisDef_260 h₀ hξ w' _ x).1 ((mvpolyPolyDef_12 artinGaloisDef_260 h₀ hξ w _ x).2 u)) u)),
      fun d y w' q => ⟨(MatrixLinearNs1124 _ _ (box hM e' abelianHeightsDef_526 r1.2.2.le ht).2.2.2 (sum_ne_zero_of_abs_lem hM e').2 w').2 ((hE ζ).1 q.1), (abs_ne_zero_lem_140 _ w').1 q.2⟩⟩) hG⟩

omit artinGaloisDef_260 h₀ abelian_heights_le_lem_94 hM hV val_fld_3528 matrix_linear_eq_lem_6810 coreArithmeticDef_2634
theorem count_2 : polynomial_rings_eq_lem_4150 := fun h0 _ artinGaloisDef_260 abelian_heights_le_lem_94 sl IsMvpolyPolyCardExistsPred10 coreArithmeticDef_2634 D M κ _ θ 𝒯 hM h3 b a V ε hV hε => by
  obtain ⟨B, hB⟩ := IsMvpolyPolyCardExistsPred10 D a
  obtain ⟨C, hC⟩ := a.matrix_linear_exists_lem_198.1.induction_on (p := fun s => MatrixLinearNs2450 ε (PolynomialRingsNs2228 V) (TensorRestricts V) (CoreArithmeticNs3092 a B s))
    (MatrixLinearNs2450.mvpoly_poly_eq_lem_20 fun _ ⟨_, _, _, h, _⟩ => h)
    (fun _ _ e h => h.convex_measure_prop_of_measurable_lem h fun _ ⟨t, ht, x, m, w⟩ => Or.inl ⟨t, ht, x, e m, w⟩)
    (fun _ _ h k => h.convex_measure_prop_of_measurable_lem k fun _ ⟨t, ht, x, m, w⟩ => m.imp (fun m => ⟨t, ht, x, m, w⟩) fun m => ⟨t, ht, x, m, w⟩)
    fun x hx => by
      obtain ⟨η, val_fld_3528, Θ, matrix_linear_eq_lem_6810, m⟩ := coreArithmeticDef_2634 D M κ θ 𝒯 hM h3 b a x hx
      obtain ⟨s, hs, h⟩ := core_arithmetic_eq_lem_236 artinGaloisDef_260 (a.matrix_linear_exists_lem_198.2 hx) abelian_heights_le_lem_94 hM hV val_fld_3528 matrix_linear_eq_lem_6810 m h0 sl B hε
      exact ⟨s, nhdsWithin_mono _ a.matrix_linear_exists_lem_198.2 hs, h⟩
  exact ⟨C, fun T S v hT hS => hC T S v hT fun p hp => ⟨hB (hS p hp).2.1, (hS p hp).1, (hS p hp).2.2⟩⟩

end PureShimura.N.PolynomialRingsNs328
