import Proofs.CombinatoricsGraph.PolynomialRingsNs1004CombinatoricsGraphNs812

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.PolynomialRingsNs1004
open MvPolynomial Matrix W W.PolynomialRingsNs1122 PolynomialRingsNs1568.A Filter Topology

variable {A κ : Type} [Fintype κ] {Y : Set A} {z : A → κ → ℂ} {σ τ : Type} {d : ℕ}
def idealSumDef (a : σ × κ → ℂ) (x : κ → ℂ) (o : σ) : ℂ := ∑ i, a (o, i) * x i
def L (a : σ × κ → ℂ) (o : σ) : MvPolynomial κ ℂ := ∑ i, C (a (o, i)) * X i
theorem polynomial_rings_eq_lem_7448 (a : σ × κ → ℂ) (o : σ) : (L a o).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _
theorem mvpoly_poly_eq_lem_1494 (a : σ × κ → ℂ) (x : κ → ℂ) (o : σ) : eval x (L a o) = idealSumDef a x o := by
  simp [L, idealSumDef]
theorem mvpoly_poly_eq_lem_320 (a : σ × κ → ℂ) (x : κ → ℂ) (F : MvPolynomial σ ℂ) : eval x (aeval (L a) F) = eval (idealSumDef a x) F := by
  simp only [sum_exists_of_mvpoly_poly_lem_4, mvpoly_poly_eq_lem_1494]
theorem polynomial_rings_eq_of_mvpoly_poly_lem_730 (a : σ × κ → ℂ) {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) : (aeval (L a) F).IsHomogeneous d := by
  exact ArtinGaloisNs3004.matrix_linear_eq_of_matrix_lem (w := 1) (w' := 1) (polynomial_rings_eq_lem_7448 a) h
theorem tot_deg_sum_eq_of_mvpoly_poly_lem {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) (x : κ → ℂ) : CombinatoricsGraphNs812 d fun a => eval (idealSumDef a x) F := by
  refine ⟨aeval (fun o => ∑ i, C (x i) * X (o, i)) F, IsHomogeneous.totalDegree_le (ArtinGaloisNs3004.matrix_linear_eq_of_matrix_lem (w := 1) (w' := 1)
    (fun o => IsHomogeneous.sum _ _ _ fun i _ => (isHomogeneous_X _ _).C_mul _) h), fun a => ?_⟩
  rw [sum_exists_of_mvpoly_poly_lem_4]
  exact congrArg (eval · F) (funext fun o => by simp [idealSumDef, mul_comm])
theorem polynomial_rings_eq_of_mvpoly_poly_lem_856 {F : MvPolynomial σ ℂ} (h : F.IsHomogeneous d) (t : ℂ) (x : σ → ℂ) : eval (t • x) F = t ^ d * eval x F := by
  exact ArtinGaloisNs3004.artin_galois_le_lem_3452 (RingHom.id ℂ) h t x
theorem cont_eq_lem_190 (a : σ × κ → ℂ) (t : ℂ) (x : κ → ℂ) : idealSumDef a (t • x) = t • idealSumDef a x := by
  funext o
  simp [idealSumDef, Finset.mul_sum, mul_left_comm]
theorem mvpoly_poly_cont_eq_zero_lem (a : σ × κ → ℂ) : Continuous (idealSumDef a) := by
  unfold idealSumDef; fun_prop

section
omit [Fintype κ]
theorem val_mem_lem {P : MvPolynomial κ ℂ} (h : ConvexMeasureNs736 Y 1 z P = 0) (j : ℕ) (y : A) (hy : y ∈ Y) : eval (z y) (homogeneousComponent j P) = 0 := by
  refine (matrix_linear_prop_of_zmod_lem_10 Y 1 z P ⟨y, hy⟩ j).symm.trans ?_
  rw [surj_iff_of_mvpoly_poly_lem.1 h]; rfl
theorem mvpoly_poly_abs_iff_lem : MatrixLinearNs332 Y 1 z = {x | ∀ j (P : MvPolynomial κ ℂ), P.IsHomogeneous j → (∀ y ∈ Y, eval (z y) P = 0) → eval x P = 0} := by
  refine Set.ext fun x => ⟨fun h j P hP h0 => matrix_linear_eq_zero_of_mvpoly_poly_lem_90 hP h0 h, fun h P hP => ?_⟩
  rw [← sum_homogeneousComponent P, map_sum]
  exact Finset.sum_eq_zero fun j _ => h j _ (homogeneousComponent_isHomogeneous j P) (val_mem_lem (cont_iff_lem.2 hP) j)
theorem polynomial_rings_iff_of_mvpoly_poly_lem_54 {P : MvPolynomial κ ℂ} : ConvexMeasureNs736 Y 1 z P = 0 ↔ ∀ x ∈ MatrixLinearNs332 Y 1 z, eval x P = 0 := by
  exact cont_iff_lem.trans ⟨fun h x hx => hx P h, fun h x hx => h x fun P hP => hP x hx⟩
theorem matrix_eq_lem_2082 (x : κ → ℂ) (hx : x ∈ MatrixLinearNs332 Y 1 z) (t : ℂ) : t • x ∈ MatrixLinearNs332 Y 1 z := by
  rw [mvpoly_poly_abs_iff_lem] at hx ⊢
  exact fun j P hP h0 => (ArtinGaloisNs3004.artin_galois_le_lem_3452 (RingHom.id ℂ) hP t x).trans (mul_eq_zero_of_right _ (hx j P hP h0))
theorem closed_exists_lem : IsClosed (MatrixLinearNs332 Y 1 z) := by
  simp only [MatrixLinearNs332, Set.ofPred_forall]
  exact isClosed_iInter fun P => isClosed_iInter fun _ => isClosed_eq P.continuous_eval continuous_const
theorem IsConvexMeasureExistsPred2 {x : κ → ℂ} (hx : x ∈ MatrixLinearNs332 Y 1 z) : ∃ χ : PolynomialRingsNs1660 Y 1 z →+* ℂ, ∀ P, χ (ConvexMeasureNs736 Y 1 z P) = eval x P := by
  exact ⟨(ConvexMeasureNs736 Y 1 z).toRingHom.liftOfSurjective surj_eq_lem_46 ⟨eval x, fun P hP => polynomial_rings_iff_of_mvpoly_poly_lem_54.1 hP x hx⟩, fun P =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ P⟩
end

variable (Y z) in
def PolynomialRingsNs756 (a : σ × κ → ℂ) (F : MvPolynomial σ ℂ) : Prop := ∀ x ∈ MatrixLinearNs332 Y 1 z, eval (idealSumDef a x) F = 0
theorem mvpoly_poly_eq_of_lin_indep_lem_2 {a : σ × κ → ℂ} {F : MvPolynomial σ ℂ} : ConvexMeasureNs736 Y 1 z (aeval (L a) F) = 0 ↔ PolynomialRingsNs756 Y z a F := by
  simp only [polynomial_rings_iff_of_mvpoly_poly_lem_54, mvpoly_poly_eq_lem_320, PolynomialRingsNs756]
variable (Y z) in
def schemesCurvesDef_666 (a : Option τ × κ → ℂ) (j : τ) : PolynomialRingsNs1660 Y 1 z := ConvexMeasureNs736 Y 1 z (L a (some j))
variable (Y z) in
def PolynomialRingsNs1822 (a : Option τ × κ → ℂ) : Prop := ∀ T, ConvexMeasureGenNs T → (∀ j, schemesCurvesDef_666 Y z a j ∈ T) → ∀ x, x ∈ T
theorem polynomial_rings_eq_of_mvpoly_poly_lem_1110 {x : κ → ℂ} {χ : PolynomialRingsNs1660 Y 1 z →+* ℂ} (h : ∀ P, χ (ConvexMeasureNs736 Y 1 z P) = eval x P) (a : Option τ × κ → ℂ) (F : MvPolynomial τ ℂ) :
    χ (aeval (schemesCurvesDef_666 Y z a) F) = eval (idealSumDef a x ∘ some) F := by
  rw [show aeval (schemesCurvesDef_666 Y z a) F = _ from (comp_aeval_apply _ (ConvexMeasureNs736 Y 1 z) F).symm, h, sum_exists_of_mvpoly_poly_lem_4]
  simp only [mvpoly_poly_eq_lem_1494]
  rfl
theorem PolynomialRingsNs1822.int {a : Option τ × κ → ℂ} (h : PolynomialRingsNs1822 Y z a) : (aeval (schemesCurvesDef_666 Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.IsIntegral := by
  let _ := (aeval (schemesCurvesDef_666 Y z a) : MvPolynomial τ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
  have : IsScalarTower ℂ (MvPolynomial τ ℂ) (PolynomialRingsNs1660 Y 1 z) := IsScalarTower.of_algebraMap_eq fun r => ((aeval _).commutes r).symm
  exact polynomial_rings_prop_lem_536 _ h (MvPolynomial τ ℂ) fun j => ⟨X j, aeval_X _ j⟩
theorem PolynomialRingsNs1822.convex_measure_eq_lem_120 {a : Option τ × κ → ℂ} (h : PolynomialRingsNs1822 Y z a) (c : τ → ℂ) : {x ∈ MatrixLinearNs332 Y 1 z | idealSumDef a x ∘ some = c}.Finite := by
  choose p p1 p2 using fun i => h.int (ConvexMeasureNs736 Y 1 z (X i))
  refine (Set.Finite.pi' fun i => Polynomial.finite_setOfPred_isRoot ((p1 i).map (eval c)).ne_zero).subset ?_
  rintro x ⟨hx, rfl⟩ i
  obtain ⟨χ, hχ⟩ := IsConvexMeasureExistsPred2 hx
  have := congrArg χ (p2 i)
  rw [Polynomial.hom_eval₂, map_zero, hχ, eval_X, show χ.comp _ = eval (idealSumDef a x ∘ some) from RingHom.ext (polynomial_rings_eq_of_mvpoly_poly_lem_1110 hχ a)] at this
  exact (Polynomial.eval_map _ _).trans this
theorem PolynomialRingsNs1822.mvpoly_poly_eq_lem_20 {a : Option τ × κ → ℂ} (h : PolynomialRingsNs1822 Y z a) (x : κ → ℂ) (hx : x ∈ MatrixLinearNs332 Y 1 z) (h0 : idealSumDef a x = 0) : x = 0 := by
  by_contra hn
  exact (h.convex_measure_eq_lem_120 0).not_infinite (Set.infinite_of_injective_forall_mem (smul_left_injective ℂ hn)
    fun t => ⟨matrix_eq_lem_2082 x hx t, by rw [cont_eq_lem_190, h0, smul_zero]; rfl⟩)

def core_arithmetic_prop_of_inj_lem_8 (a : Option τ × κ → ℂ) (b : κ → ℂ) : Option τ × κ → ℂ := fun p => p.1.elim (b p.2) fun j => a (some j, p.2)
omit [Fintype κ] in
theorem diff_lt_lem (a : Option τ × κ → ℂ) : core_arithmetic_prop_of_inj_lem_8 a (fun i => a (none, i)) = a := by
  funext ⟨o, i⟩; cases o <;> rfl
theorem mvpoly_poly_diff_exists_lem [Fintype τ] (a : Option τ × κ → ℂ) : Differentiable ℂ (core_arithmetic_prop_of_inj_lem_8 a) := by
  refine differentiable_pi.2 fun ⟨o, i⟩ => ?_
  cases o
  exacts [differentiable_apply i, differentiable_const _]
theorem polynomial_rings_prop_of_mvpoly_poly_lem_138 [Fintype τ] [DecidableEq τ] [Nontrivial (PolynomialRingsNs1660 Y 1 z)] (ℓ : (Option τ × κ → ℂ) → ℂ) (c : Continuous ℓ) (h : ∀ a, ℓ a ≠ 0 →
    ∃ F : MvPolynomial _ ℂ, F.IsHomogeneous d ∧ eval (Pi.single none 1) F ≠ 0 ∧ PolynomialRingsNs756 Y z a F) (a) (ha : ℓ a ≠ 0) : PolynomialRingsNs1822 Y z a := by
  classical
  intro T hT hs
  have h1 : ∀ b, ℓ (core_arithmetic_prop_of_inj_lem_8 a b) ≠ 0 → ConvexMeasureNs736 Y 1 z (L (core_arithmetic_prop_of_inj_lem_8 a b) none) ∈ T := fun b hb => by
    obtain ⟨F, f1, f2, linear_recurrence_eq_lem_228⟩ := h _ hb
    refine mvpoly_poly_eq_lem f1 _ f2 T hT (fun o => o.elim 0 (schemesCurvesDef_666 Y z a)) (fun o => by cases o; exacts [T.zero_mem, hs _]) _ ?_
    refine Eq.trans ?_ ((comp_aeval_apply _ _ F).symm.trans (mvpoly_poly_eq_of_lin_indep_lem_2.2 linear_recurrence_eq_lem_228))
    refine congrArg (aeval · F) (funext fun o => ?_)
    cases o
    · simp
    · simp; rfl
  refine gen T fun i => ?_
  let b : κ → ℂ := fun i => a (none, i)
  have hb : ℓ (core_arithmetic_prop_of_inj_lem_8 a b) ≠ 0 := by rwa [diff_lt_lem]
  have h2 : Continuous fun t : ℂ => ℓ (core_arithmetic_prop_of_inj_lem_8 a (b + t • Pi.single i 1)) := c.comp ((mvpoly_poly_diff_exists_lem a).continuous.comp (by fun_prop))
  obtain ⟨t, t1, t0⟩ := (((h2.continuousAt (x := 0)).eventually_ne (y := 0) (by simpa using hb)).filter_mono
    (nhdsWithin_le_nhds (s := {0}ᶜ))).and self_mem_nhdsWithin |>.exists
  refine mvpoly_poly_ne_zero_lem_300 T t0 ?_
  convert T.sub_mem (h1 _ t1) (h1 _ hb) using 1
  rw [← map_sub, ← map_smul]
  congr 1
  simp [L, core_arithmetic_prop_of_inj_lem_8, add_mul, Finset.sum_add_distrib, Pi.single_apply, apply_ite C, smul_eq_C_mul]

variable (Y z) in
def Loc (x₀ : κ → ℂ) (a : Option τ × κ → ℂ) : Prop := map (idealSumDef a · ∘ some) (𝓝[MatrixLinearNs332 Y 1 z] x₀) = 𝓝 (idealSumDef a x₀ ∘ some) ∧
  ∃ Ψ : (τ → ℂ) → κ → ℂ, ∀ᶠ x in 𝓝[MatrixLinearNs332 Y 1 z] x₀, Ψ (idealSumDef a x ∘ some) = x
theorem core_arithmetic_eq_lem_236 [Fintype τ] {Φ : (τ → ℂ) → κ → ℂ} (h1 : AnalyticAt ℂ Φ 0) (h2 : Function.Injective (fderiv ℂ Φ 0))
    (h3 : map Φ (𝓝 0) = 𝓝[MatrixLinearNs332 Y 1 z] (Φ 0)) {p : (Option τ × κ → ℂ) → ℂ} (hp : CombinatoricsGraphNs812 d p) {a} (ha : p a ≠ 0) :
    ∃ a, p a ≠ 0 ∧ Loc Y z (Φ 0) a := by
  classical
  have hs := h1.hasStrictFDerivAt
  generalize fderiv ℂ Φ 0 = D at h2 hs
  obtain ⟨g, hg⟩ := D.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 h2)
  let M : (Option τ × κ → ℂ) → Matrix τ κ ℂ := fun a => of fun j i => a (some j, i)
  have matrixDef_390 : Continuous M := continuous_matrix fun j i => continuous_apply _
  obtain ⟨a, a1, a2⟩ := hp.both (y := fun q => q.1.elim 0 fun j => LinearMap.toMatrix' g j q.2) ha
    (matrixDef_390.matrix_mul (continuous_const (y := LinearMap.toMatrix' D.toLinearMap))).matrix_det (by
      show (LinearMap.toMatrix' g * LinearMap.toMatrix' D.toLinearMap).det ≠ 0
      rw [← LinearMap.toMatrix'_comp, hg]
      simp)
  let S := LinearMap.toContinuousLinearMap (M a).mulVecLin
  let e := (LinearEquiv.ofInjectiveEndo (S.comp D).toLinearMap ((injective_iff_map_eq_zero _).2 fun t ht =>
    Matrix.eq_zero_of_mulVec_eq_zero a2 (by rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec]; exact ht))).toContinuousLinearEquiv
  have h4 : HasStrictFDerivAt (fun t => S (Φ t)) (e : (τ → ℂ) →L[ℂ] τ → ℂ) 0 := S.hasStrictFDerivAt.comp 0 hs
  refine ⟨a, a1, ?_, Φ ∘ h4.localInverse _ _ _, ?_⟩
  · rw [← h3]
    exact h4.map_nhds_eq_of_equiv
  · rw [← h3, eventually_map]
    exact h4.eventually_left_inverse.mono fun t ht => congrArg Φ ht
theorem Loc.polynomial_rings_frequently_of_mvpoly_poly_lem [Fintype τ] {x₀ : κ → ℂ} {a : Option τ × κ → ℂ} (h : Loc Y z x₀ a) (F : MvPolynomial τ ℂ) (artinGaloisDef_144 : F ≠ 0) :
    ∃ᶠ x in 𝓝[MatrixLinearNs332 Y 1 z] x₀, eval (idealSumDef a x ∘ some) F ≠ 0 := by
  obtain ⟨h1, c, hc⟩ := mvpoly_poly_card_exists_lem_24 F artinGaloisDef_144
  have := h1.sumDef_184 hc (idealSumDef a x₀ ∘ some)
  rw [← h.1] at this
  exact this
theorem Loc.propIndicator [Fintype τ] {x₀ : κ → ℂ} {a : Option τ × κ → ℂ} (h : Loc Y z x₀ a) : AlgebraicIndependent ℂ (schemesCurvesDef_666 Y z a) := by
  refine algebraicIndependent_iff.2 fun F hF => by_contra fun artinGaloisDef_144 => ?_
  obtain ⟨x, x1, hx⟩ := ((h.polynomial_rings_frequently_of_mvpoly_poly_lem F artinGaloisDef_144).and_eventually self_mem_nhdsWithin).exists
  obtain ⟨χ, hχ⟩ := IsConvexMeasureExistsPred2 hx
  exact x1 (by rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1110 hχ, hF, map_zero])

theorem mvpoly_poly_deriv_exists_lem_26 : (core_arithmetic_eq_lem_20546 1 : Option τ → ℕ) = 1 := by
  funext o; cases o <;> rfl
theorem poly_deriv_ne_zero_lem {e Δ : ℕ} [IsDomain (PolynomialRingsNs1660 Y 1 z)] (hd : PolynomialRingsLemmasNs Y 1 z e Δ) {x₀ : κ → ℂ} {a : Option (Fin (e + 1)) × κ → ℂ}
    (nn : PolynomialRingsNs1822 Y z a) (h : Loc Y z x₀ a) (hu : ∀ x ∈ MatrixLinearNs332 Y 1 z, idealSumDef a x = idealSumDef a x₀ → x = x₀) : ∃ n ≤ Δ * (e + 1) ^ e,
      ∃ H : MvPolynomial _ ℂ, H.IsHomogeneous n ∧ PolynomialRingsNs756 Y z a H ∧ eval (idealSumDef a x₀) (pderiv none H) ≠ 0 := by
  obtain ⟨-, n, n1, H, mvpolyPolyDef_182, val_iff_lem_160⟩ := witt_subspace_eq_lem_6 hd _ h.propIndicator 1 (L a) (fun o => by rw [mvpoly_poly_deriv_exists_lem_26]; exact polynomial_rings_eq_lem_7448 a o) nn
  have matrix_linear_iff_lem_120 := mvpoly_poly_eq_of_lin_indep_lem_2.1 ((val_iff_lem_160 H).2 dvd_rfl)
  refine ⟨n, n1, H, by simpa only [mvpoly_poly_deriv_exists_lem_26, mul_one, IsHomogeneous] using mvpolyPolyDef_182.hom, matrix_linear_iff_lem_120, fun h0 => ?_⟩
  have polynomial_rings_lt_lem_158 : ConvexMeasureNs736 Y 1 z (aeval (L a) (pderiv none H)) ≠ 0 := fun e0 => by
    have h1 := map_dvd (optionEquivLeft ℂ _) ((val_iff_lem_160 _).1 e0)
    have h2 := (mvpolyPolyDef_182.deg ▸ mvpolyPolyDef_182.pos).ne'
    rw [deriv_eq_of_mvpoly_poly_lem_218] at h1
    exact h2 (Polynomial.derivative_eq_zero.1
      (Polynomial.eq_zero_of_dvd_of_natDegree_lt h1 (Polynomial.natDegree_derivative_lt h2)))
  obtain ⟨F, artinGaloisDef_144, b, hb⟩ : ∃ F ≠ 0, ConvexMeasureNs736 Y 1 z (aeval (L a) (pderiv none H)) ∣ aeval (schemesCurvesDef_666 Y z a) F := by
    let _ := (aeval (schemesCurvesDef_666 Y z a) : MvPolynomial _ ℂ →ₐ[ℂ] _).toRingHom.toAlgebra
    exact (IsIntegral.isAlgebraic (nn.int _)).exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero polynomial_rings_lt_lem_158)
  obtain ⟨Ψ, hΨ⟩ := h.2
  obtain ⟨η, n0, hη⟩ := sum_exists_lem_6 closed_exists_lem matrix_eq_lem_2082 (idealSumDef a) (mvpoly_poly_cont_eq_zero_lem a) (cont_eq_lem_190 a) nn.mvpoly_poly_eq_lem_20 hu hΨ
  have c1 : ∀ᶠ x in 𝓝 x₀, dist (idealSumDef a x) (idealSumDef a x₀) < η / 2 := Metric.tendsto_nhds.1 (mvpoly_poly_cont_eq_zero_lem a).continuousAt _ (half_pos n0)
  have c2 : ∀ᶠ x in 𝓝 x₀, dist (eval (idealSumDef a x) (pderiv none H)) (eval (idealSumDef a x₀) (pderiv none H)) < (η / 2) ^ (n - 1) :=
    Metric.tendsto_nhds.1 ((continuous_eval _).comp (mvpoly_poly_cont_eq_zero_lem a)).continuousAt _ (by positivity)
  obtain ⟨x, x1, hx, core_arithmetic_le_lem_5742, core_arithmetic_le_lem_5916⟩ := ((h.polynomial_rings_frequently_of_mvpoly_poly_lem F artinGaloisDef_144).and_eventually (Eventually.and self_mem_nhdsWithin
    ((c1.and c2).filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨χ, hχ⟩ := IsConvexMeasureExistsPred2 hx
  rw [← polynomial_rings_eq_of_mvpoly_poly_lem_1110 hχ, hb, map_mul, hχ, mvpoly_poly_eq_lem_320, ← mvpoly_poly_nat_deg_le_lem_56, poly_deriv_ne_zero_of_mvpoly_lem_4] at x1
  rw [h0, dist_zero_right, ← mvpoly_poly_nat_deg_le_lem_56, poly_deriv_ne_zero_of_mvpoly_lem_4] at core_arithmetic_le_lem_5916
  refine absurd (deriv_sum_eq_of_coeff_lem _ (mvpolyPolyDef_182.mon.map _) _ ((mvpoly_poly_nat_deg_le_lem_56 H _).trans (matrix_linear_iff_lem_120 x hx)) (left_ne_zero_of_mul x1) (η / 2) (half_pos n0).le
    fun r r1 r2 => not_lt.1 fun matrix_linear_le_lem_238 => r2 ?_) (by rw [mvpolyPolyDef_182.mon.natDegree_map, mvpolyPolyDef_182.deg]; exact core_arithmetic_le_lem_5916.not_ge)
  obtain ⟨v, core_arithmetic_eq_lem_15176, v1⟩ := up (L a) (fun T hT hs => nn T hT fun j => hs _) (fun o => o.elim r (idealSumDef a x ∘ some)) fun F hF => by
    obtain ⟨c, rfl⟩ := (val_iff_lem_160 F).1 hF
    rw [map_mul, ← mvpoly_poly_nat_deg_le_lem_56]
    exact mul_eq_zero_of_left r1 _
  simp only [mvpoly_poly_eq_lem_1494] at v1
  have v2 : dist (idealSumDef a v) (idealSumDef a x) < η / 2 := (dist_pi_lt_iff (half_pos n0)).2 fun o => by
    rw [v1]
    cases o
    · rw [dist_comm, dist_eq_norm]; exact matrix_linear_le_lem_238
    · simpa using n0
  have v3 : Ψ (idealSumDef a v ∘ some) = v := hη v core_arithmetic_eq_lem_15176 (by linarith [dist_triangle (idealSumDef a v) (idealSumDef a x) (idealSumDef a x₀)])
  have matrix_linear_le_lem_1238 : Ψ (idealSumDef a x ∘ some) = x := hη x hx (by linarith)
  rw [show idealSumDef a v ∘ some = idealSumDef a x ∘ some from funext fun j => v1 (some j), matrix_linear_le_lem_1238] at v3
  rw [v3]
  exact (v1 none).symm

end PureShimura.CoreArithmeticNs3740.PolynomialRingsNs1004
