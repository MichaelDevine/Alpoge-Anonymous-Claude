import Proofs.PolynomialRings.JPolynomialRingsNs1180

set_option autoImplicit false
noncomputable section
namespace PureShimura.CoreArithmeticNs3740.J
open Matrix Complex Filter Topology Metric MatrixLinearNs642.B PureShimura.CombinatoricsGraphNs1064 PureShimura.CombinatoricsGraphNs1064.P PureShimura.MatrixLinearNs806.Ab PureShimura.ArtinGaloisNs2080.P
open PureShimura.W (matrix_eq_lem_36 deriv_eq_zero_lem Int CoreArithmeticNs146 IsPolynomialRingsNeZeroPred IsMatrixPrimeNormExistsPred4 IsMvpolyPolyExistsPred54 ComplexAnalyticNs18 CoreArithmeticNs40 norm_integral_eq_of_measurable_lem MatrixLinearReductionNs ConvexMeasureGenNs SchemesCurvesNs450 IsMvpolyPolyIdealMemPred8 WittSubspaceNs386 coreArithmeticDef_224 artin_galois_iff_lem_86 IsMatrixMatrixExistsPred24)
open PureShimura.ComplexAnalyticNs6 (ComplexAnalyticNs30)
open PureShimura.MatrixLinearNs806.ComplexAnalyticNs158 (idealSubmoduleDef matrix_linear_mem_of_coeff_lem)
open PureShimura.N.CoreArithmeticNs322 (coreArithmeticDef_1116)
open MvPolynomial (eval aeval IsHomogeneous)

theorem matrix_eq_lem_1402 {κ : Type} {P : Polynomial (MvPolynomial κ ℂ)} {k : ℕ} (h : ∀ m, (P.coeff m).IsHomogeneous ((P.natDegree - m) * k))
    (t a : ℂ) (x : κ → ℂ) : P.eval₂ (eval (t • x)) (t ^ k * a) = t ^ (P.natDegree * k) * P.eval₂ (eval x) a := by
  rw [Polynomial.eval₂_eq_sum_range, Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m q => ?_
  obtain ⟨d, e⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 q))
  rw [MatrixLinearNs1232.artin_galois_eq_zero_of_mvpoly_poly_lem_26 (h m), e, Nat.add_sub_cancel_left]
  ring

section
variable {N m : ℕ} (l : Fin m → (Fin N → ℂ) → ℂ)
def CoreArithmeticNs90 : Ideal (coreArithmeticDef_1116 (0 : Fin N → ℂ)) where
  carrier := {h | ∃ b : Fin m → (Fin N → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧ ∀ᶠ z in 𝓝 0, h.1 z = ∑ i, b i z * l i z}
  zero_mem' := ⟨0, fun _ => analyticAt_const, .of_forall fun _ => by simp⟩
  add_mem' := fun ⟨b, p, q⟩ ⟨b', p', q'⟩ => ⟨b + b', fun i => (p i).add (p' i), (q.and q').mono fun z e =>
    (congrArg₂ (· + ·) e.1 e.2).trans (by simp [add_mul, Finset.sum_add_distrib])⟩
  smul_mem' := fun a _ ⟨b, p, q⟩ => ⟨fun i => a.1 * b i, fun i => AnalyticAt.mul a.2 (p i), q.mono fun z e =>
    (congrArg (a.1 z * ·) e).trans (by simp [Finset.mul_sum, mul_assoc])⟩
theorem ideal_eq_lem_78 {f g : coreArithmeticDef_1116 (0 : Fin N → ℂ)} (h : ∀ᶠ z in 𝓝 0, f.1 z = g.1 z) :
    Ideal.Quotient.mkₐ ℂ (CoreArithmeticNs90 l) f = Ideal.Quotient.mkₐ ℂ (CoreArithmeticNs90 l) g :=
  Ideal.Quotient.eq.2 ⟨0, fun _ => analyticAt_const, h.mono fun z e => (sub_eq_zero.2 e).trans (by simp)⟩
theorem ideal_eq_lem_464 {f : coreArithmeticDef_1116 (0 : Fin N → ℂ)} (h : f.1 0 ≠ 0) : IsUnit (Ideal.Quotient.mkₐ ℂ (CoreArithmeticNs90 l) f) :=
  .of_mul_eq_one (Ideal.Quotient.mkₐ ℂ (CoreArithmeticNs90 l) ⟨f.1⁻¹, AnalyticAt.inv f.2 h⟩) ((map_mul _ _ _).symm.trans ((ideal_eq_lem_78 l (g := 1)
    (((AnalyticAt.continuousAt f.2).eventually_ne h).mono fun _ => mul_inv_cancel₀)).trans (map_one _)))
def absDef_32 (z : Fin N → ℂ) : coreArithmeticDef_1116 (0 : Fin N → ℂ) →ₐ[ℂ] ℂ := (Pi.evalAlgHom ℂ _ z).comp (coreArithmeticDef_1116 0).val
theorem ideal_prop_of_mvpoly_poly_lem_16 {κ : Type} {P : Polynomial (MvPolynomial κ ℂ)} (p : P.Monic) {u : κ → coreArithmeticDef_1116 (0 : Fin N → ℂ)} {T : coreArithmeticDef_1116 (0 : Fin N → ℂ)}
    {s : κ → ℂ} (hu : ∀ i, u i - algebraMap ℂ _ (s i) ∈ CoreArithmeticNs90 l) (t : T.1 0 = 0)
    (h : ∀ᶠ z in 𝓝 0, P.eval₂ (eval fun i => (u i).1 z) (T.1 z) = 0) : IsNilpotent (Ideal.Quotient.mkₐ ℂ (CoreArithmeticNs90 l) T) := by
  obtain ⟨r, r1, r2⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd _ (p.map (eval s)).ne_zero 0
  rw [Polynomial.C_0, sub_zero] at r1 r2
  have e := ideal_eq_lem_78 l (f := P.eval₂ (aeval u).toRingHom T) (g := 0) (h.mono fun z q => (Polynomial.hom_eval₂ _ _ (absDef_32 z).toRingHom _).trans
    ((congrArg (P.eval₂ · _) (RingHom.ext (abelian_heights_eq_of_mvpoly_poly_lem_10 (absDef_32 z) u))).trans q))
  have e' := (Polynomial.hom_eval₂ P _ (Ideal.Quotient.mkₐ ℂ (CoreArithmeticNs90 l)).toRingHom T).symm.trans (e.trans (map_zero _))
  rw [show (Ideal.Quotient.mkₐ ℂ (CoreArithmeticNs90 l)).toRingHom.comp (aeval u).toRingHom = (algebraMap ℂ _).comp (eval s) from
    RingHom.ext fun Q => (abelian_heights_eq_of_mvpoly_poly_lem_10 (Ideal.Quotient.mkₐ ℂ (CoreArithmeticNs90 l)) u Q).trans ((congrArg (aeval · Q) (funext fun i =>
      Ideal.Quotient.eq.2 (hu i))).trans (abelian_heights_eq_of_mvpoly_poly_lem_10 (Algebra.ofId ℂ _) s Q).symm), ← Polynomial.eval₂_map, ← Polynomial.aeval_def, r1,
    map_mul, Polynomial.aeval_X_pow] at e'
  refine ⟨_, (IsUnit.mul_left_eq_zero ?_).1 e'⟩
  refine (Polynomial.aeval_algHom_apply (Ideal.Quotient.mkₐ ℂ (CoreArithmeticNs90 l)) T r).symm ▸ ideal_eq_lem_464 l fun q => r2 (Polynomial.X_dvd_iff.2 ?_)
  rw [Polynomial.coeff_zero_eq_aeval_zero]
  exact (congrArg (Polynomial.aeval · r) t.symm).trans ((Polynomial.aeval_algHom_apply (absDef_32 0) T r).trans q)
theorem sum_eventually_of_ideal_matrix_lem {F : Fin N → coreArithmeticDef_1116 (0 : Fin N → ℂ)} {g : Matrix (Fin N) (Fin N) (coreArithmeticDef_1116 (0 : Fin N → ℂ))}
    (n : ∀ j, IsNilpotent (Ideal.Quotient.mkₐ ℂ (CoreArithmeticNs90 l) (F j))) (h : ∀ j, ∀ᶠ z in 𝓝 0, (F j).1 z = ∑ i, z i * (g j i).1 z)
    (d : ∀ j i, fderiv ℂ (F j).1 0 (Pi.single i 1) = (1 : CoreArithmeticNs1920 N ℂ) j i) : ∃ μ, ∀ j, ∃ b : Fin m → (Fin N → ℂ) → ℂ,
      (∀ i, AnalyticAt ℂ (b i) 0) ∧ ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * l i z := by
  let x : Fin N → coreArithmeticDef_1116 (0 : Fin N → ℂ) := fun j => ⟨fun z => z j, (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ => ℂ) j).analyticAt 0⟩
  have matrixLinearDef_936 : (absDef_32 0).mapMatrix g = 1 := Matrix.ext fun j i => by
    rw [← d, (EventuallyEq.fderiv_eq (h j)).trans (HasFDerivAt.fun_sum fun i _ => (hasFDerivAt_apply i 0).fun_mul
      (AnalyticAt.differentiableAt (g j i).2).hasFDerivAt).fderiv]
    simp [Pi.single_apply, absDef_32]
  have u := ideal_eq_lem_464 l (f := g.det) (((absDef_32 0).map_det g).trans_ne (by rw [matrixLinearDef_936, det_one]; exact one_ne_zero))
  have : ∀ j, IsNilpotent (Ideal.Quotient.mkₐ ℂ (CoreArithmeticNs90 l) (x j)) := fun j => by
    refine (u.isNilpotent_unit_mul_of_commute_iff (.all _ _)).1 ?_
    rw [← map_mul, show g.det * x j = ∑ i, g.adjugate j i * (g *ᵥ x) i from
      congrFun ((smul_mulVec _ _ _).trans (congrArg _ (one_mulVec x))).symm j |>.trans
        (congrFun ((congrArg (· *ᵥ x) (adjugate_mul g).symm).trans (mulVec_mulVec _ _ _).symm) j), map_sum]
    refine isNilpotent_sum fun i _ => ?_
    rw [map_mul, ← ideal_eq_lem_78 l (f := F i) (g := (g *ᵥ x) i) ((h i).mono fun z e => e.trans
      ((Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans (map_sum (absDef_32 z) (fun p => g i p * x p) _).symm))]
    exact (Commute.all _ _).isNilpotent_mul_left (n i)
  choose μ hμ using this
  obtain ⟨ν, hν⟩ := Finite.exists_le μ
  exact ⟨ν, fun j => Ideal.Quotient.eq_zero_iff_mem.1 ((map_pow (Ideal.Quotient.mkₐ ℂ (CoreArithmeticNs90 l)) (x j) ν).trans
    (pow_eq_zero_of_le (hν j) (hμ j)))⟩
end

variable {D : PolynomialRingsNs280} {M w : ℕ} {y : IsPolynomialRingsEqPred490 D.n ℝ} (c : ComplexAnalyticNs30 D)
theorem artin_galois_ne_zero_lem_200 (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) {κ : Type} {s : IsPolynomialRingsEqPred490 D.n ℝ → κ → ℂ} (p : 0 < M) (d : 3 ∣ M) (h : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → Int D.X Set.univ k f s)
    (hy : y ∈ D.X) : s y ≠ 0 := fun z => by
  obtain ⟨r, θ, 𝒯, b⟩ := poly_prop_of_coeff_lem_4 D M p d
  obtain ⟨k, wt⟩ : ∃ k, AbelianHeightsNs16.ConvexMeasureNs1494 D M θ k := b.full
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (b.model.ne y hy)
  obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h k _ (polynomial_rings_eq_lem_1772 (mvpoly_poly_eq_lem_2286 wt i) w)
  refine (p1.map (eval 0)).ne_zero (Polynomial.funext fun a => ?_)
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (a / θ y i ^ w) wt.1
  have := matrix_eq_lem_1402 (fun m => (p2 m).1) t (θ y i ^ w) (s y)
  rw [show P.eval₂ (eval (s y)) (θ y i ^ w) = 0 from core_arithmetic_ne_zero_lem_70 y hy, mul_zero, ht, z, smul_zero,
    div_mul_cancel₀ _ (pow_ne_zero w (show θ y i ≠ 0 from hi))] at this
  rw [Polynomial.eval_zero, Polynomial.eval_map]
  exact this
theorem combinatorics_graph_le_lem_2872 (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (mvpolyPolyDef_182 : ComplexAnalyticNs6.ArtinGaloisStruct8) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (wz : MatrixLinearNs806.IsMatrixLinearExistsPred20) (he : IsConvexSumExistsPred) {m : ℕ} {s : IsPolynomialRingsEqPred490 D.n ℝ → Fin m → ℂ}
    (p : 0 < M) (d : 3 ∣ M) (polynomial_rings_lt_lem_158 : 0 < w) (o : ∀ i, D.ComplexAnalyticNs154 (s · i)) (h : ∀ k f, D.ArtinGaloisNs1316 M (w * k) f → Int D.X Set.univ k f s) (hy : y ∈ D.X)
    {i₀ : Fin m} (n : s y i₀ ≠ 0) : ∃ μ, ∀ j, ∃ b : Fin m → (Fin c.N → ℂ) → ℂ, (∀ i, AnalyticAt ℂ (b i) 0) ∧
      ∀ᶠ z in 𝓝 0, z j ^ μ = ∑ i, b i z * mvpoly_poly_le_of_submodule_lem y c (fun x => s y i₀ * s x i - s y i * s x i₀) z := by
  obtain ⟨r, θ, 𝒯, b⟩ := poly_prop_of_coeff_lem_4 D M p d
  obtain ⟨k, wt⟩ : ∃ k, AbelianHeightsNs16.ConvexMeasureNs1494 D M θ k := b.full
  obtain ⟨I, hI⟩ := (wz D M _ θ 𝒯 p d b c y hy).2
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩ := convex_mem_lem_2 c hy
  have matrix_linear_eq_lem_6810 := fun f (a : D.ComplexAnalyticNs154 f) => val_iff_lem_414 c mvpolyPolyDef_182 hy (diff_on_diff_eq_lem_40 c a)
  have convexMeasureDef_642 : ∀ f, mvpoly_poly_le_of_submodule_lem y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (polynomial_rings_mem_lem_408 c hy).2
  obtain ⟨A, hA⟩ : ∃ A, A * (of fun i => idealSubmoduleDef c (fun x => θ x (I i)) y) = 1 := ⟨_, nonsing_inv_mul _ hI.isUnit⟩
  have IsArtinGaloisExistsPred252 := fun j => polynomial_rings_eq_of_matrix_lem_72 (θ := fun x i => θ x (I i)) (fun i => mvpoly_poly_eq_lem_2286 wt (I i)) A j
  have artinGaloisDef_144 : ∀ j : Fin c.N, (A *ᵥ fun i => θ y (I i)) j.succ = 0 := fun j =>
    (congrFun₂ hA j.succ 0).trans (one_apply_ne j.succ_ne_zero)
  have : ∀ j : Fin c.N, ∃ g : Fin c.N → coreArithmeticDef_1116 (0 : Fin c.N → ℂ), ∀ᶠ z in 𝓝 0,
      mvpoly_poly_le_of_submodule_lem y c (fun x => (A *ᵥ fun i => θ x (I i)) j.succ) z = ∑ i, z i * (g i).1 z := fun j => by
    obtain ⟨a, C, e, q⟩ := (IsArtinGaloisExistsPred252 j.succ).1
    obtain ⟨g, g1, g2⟩ := he _ _ (e + 1) _ matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 core_arithmetic_le_lem_2942 e.succ_pos (polynomial_rings_eq_of_norm_lem_10 c hc ce hy a (C := |C|) fun x m => (q x m).trans
      (mul_le_mul (le_abs_self C) (pow_le_pow_right₀ (matrix_linear_le_lem_14 x) e.le_succ) (by positivity) (abs_nonneg C)))
    exact ⟨fun i => ⟨g i, val_iff_lem_414 c mvpolyPolyDef_182 hy (g1 i).1⟩, (matrix_linear_le_lem_2040.eventually_mem core_arithmetic_le_lem_2942).mono fun z m => by rw [g2 z m, convexMeasureDef_642, artinGaloisDef_144, zero_add]⟩
  choose g hg using this
  have s0 : ∀ᶠ z in 𝓝 0, mvpoly_poly_le_of_submodule_lem y c (s · i₀) z ≠ 0 := (matrix_linear_eq_lem_6810 _ (o i₀)).continuousAt.eventually_ne ((convexMeasureDef_642 _).trans_ne n)
  have polynomial_rings_eq_lem_3548 := (matrix_linear_eq_lem_6810 _ (o i₀)).inv ((convexMeasureDef_642 _).trans_ne n)
  let t : coreArithmeticDef_1116 (0 : Fin c.N → ℂ) := s y i₀ • ⟨_, polynomial_rings_eq_lem_3548⟩
  refine sum_eventually_of_ideal_matrix_lem _ (F := fun j => ⟨_, matrix_linear_eq_lem_6810 _ (IsArtinGaloisExistsPred252 j.succ).1.1⟩) (g := of g) (fun j => ?_) hg fun j i => ?_
  · obtain ⟨P, p1, p2, core_arithmetic_ne_zero_lem_70⟩ := h k _ (polynomial_rings_eq_lem_1772 (IsArtinGaloisExistsPred252 j.succ) w)
    have := ideal_prop_of_mvpoly_poly_lem_16 (fun i => mvpoly_poly_le_of_submodule_lem y c fun x => s y i₀ * s x i - s y i * s x i₀) p1 (u := fun i => t * ⟨_, matrix_linear_eq_lem_6810 _ (o i)⟩)
      (T := t ^ k * ⟨_, matrix_linear_eq_lem_6810 _ (IsArtinGaloisExistsPred252 j.succ).1.1⟩ ^ w) (s := s y) (fun i => ⟨Pi.single i (mvpoly_poly_le_of_submodule_lem y c (s · i₀))⁻¹, fun i' => by
        rcases eq_or_ne i' i with rfl | q
        · rwa [Pi.single_eq_same]
        · rw [Pi.single_eq_of_ne q]; exact analyticAt_const, s0.mono fun z q => by
        rw [Finset.sum_eq_single i (fun _ _ q => by rw [Pi.single_eq_of_ne q]; exact zero_mul _) (by simp), Pi.single_eq_same]
        change s y i₀ * (mvpoly_poly_le_of_submodule_lem y c (s · i₀) z)⁻¹ * mvpoly_poly_le_of_submodule_lem y c (s · i) z - s y i =
          (mvpoly_poly_le_of_submodule_lem y c (s · i₀) z)⁻¹ * (s y i₀ * mvpoly_poly_le_of_submodule_lem y c (s · i) z - s y i * mvpoly_poly_le_of_submodule_lem y c (s · i₀) z)
        field_simp⟩) (mul_eq_zero_of_right _ ((pow_eq_zero_iff polynomial_rings_lt_lem_158.ne').2
          ((convexMeasureDef_642 fun x => (A *ᵥ fun i => θ x (I i)) j.succ).trans (artinGaloisDef_144 j))))
      ((matrix_linear_le_lem_2040.eventually_mem core_arithmetic_le_lem_2942).mono fun z m => (matrix_eq_lem_1402 (fun m => (p2 m).1) (t.1 z)
        (mvpoly_poly_le_of_submodule_lem y c (fun x => (A *ᵥ fun i => θ x (I i)) j.succ) z ^ w) (s (c.pt (c.cd y + z)))).trans
        (mul_eq_zero_of_right _ (core_arithmetic_ne_zero_lem_70 _ (c.bij.1 _ m).1)))
    rw [map_mul, map_pow, map_pow] at this
    exact ((((ideal_eq_lem_464 _ (f := t) (mul_ne_zero n (inv_ne_zero ((convexMeasureDef_642 (s · i₀)).trans_ne n)))).pow k).isNilpotent_unit_mul_of_commute_iff
      (.all _ _)).1 this).of_pow
  · refine Eq.trans ?_ ((congrFun₂ hA j.succ i.succ).trans (by simp [one_apply]))
    have polynomial_rings_eq_lem_3844 := HasFDerivAt.fun_sum (u := Finset.univ) fun p _ =>
      (matrix_linear_eq_lem_6810 _ (b.artin_galois_prop_lem_1672 (I p)).1).differentiableAt.hasFDerivAt.const_mul (A j.succ p)
    refine (congrArg (fun l : _ →L[ℂ] ℂ => l (Pi.single i 1)) polynomial_rings_eq_lem_3844.fderiv).trans ((ContinuousLinearMap.sum_apply _ _ _).trans ?_)
    exact Finset.sum_congr rfl fun p _ => congrArg (fun l : _ →L[ℂ] ℂ => A j.succ p * l (Pi.single i 1)) (artin_galois_eq_lem_1962 c fun x => θ x (I p))

omit c in
theorem mvpoly_poly_ideal_eq_zero_lem_10 (ch : N.PolynomialRingsMapsNs) (artinGaloisDef_260 : N.IsArtinGaloisExistsPred448) (hc : Lie.IsFinrankClosedConvexExistsPred) (ce : Lie.CoreArithmeticNs1244) (fr : Lie.MvpolyPolyCoeffStruct60) (lv : F.CanonicalHeights) (cn : IsDiffAbsExistsPred) (matrix_linear_le_lem_368 : ComplexAnalyticNs6.IsDiffExistsPred10) (mvpolyPolyDef_182 : ComplexAnalyticNs6.ArtinGaloisStruct8)
    (coreArithmeticDef_1672 : IsAnalyticCompactExpExistsPred) (IsNormLePred22 : FinitelyGeneratedOfDegree.IsCoreArithmeticExistsPred302) (IsMatrixSumEqPred2 : IsCoreArithmeticLtPred76) (wz : MatrixLinearNs806.IsMatrixLinearExistsPred20) (he : IsConvexSumExistsPred) (poly_prop_of_coeff_lem_4 : IsConvexMeasureEqPred2) (dg : IsConvexSumEventuallyPred) (polynomial_rings_eq_lem_2330 : IsHasSumNormLePred2) : IsMvpolyPolyAbsExistsPred4 := fun n => by
  obtain ⟨c₁, -, H⟩ := polynomial_rings_eq_lem_2330 n
  refine ⟨c₁ * (2 * ((n + 1) * (4 * n + 1)) + 1), fun D _ hn _ _ M w s p d polynomial_rings_lt_lem_158 fs h k hk y hy g matrix_linear_mem_lem_2394 => ?_⟩
  obtain ⟨c, -⟩ := matrix_linear_le_lem_368 D
  obtain ⟨i₀, n0⟩ := Function.ne_iff.1 (artin_galois_ne_zero_lem_200 poly_prop_of_coeff_lem_4 p d h hy)
  obtain ⟨μ, hμ⟩ := combinatorics_graph_le_lem_2872 c hc ce mvpolyPolyDef_182 poly_prop_of_coeff_lem_4 wz he p d polynomial_rings_lt_lem_158 (fun i => (fs i).1.1) h hy n0
  obtain ⟨matrix_linear_le_lem_2040, polynomial_rings_le_lem_1078, core_arithmetic_le_lem_1400, core_arithmetic_le_lem_2942⟩ := convex_mem_lem_2 c hy
  obtain ⟨G, g1, g2, coreArithmeticDef_2204⟩ := dg _ _ ((4 * n + 1) * w) _ μ _ matrix_linear_le_lem_2040 polynomial_rings_le_lem_1078 core_arithmetic_le_lem_1400 core_arithmetic_le_lem_2942 (by positivity) (fun i => by
    have f : D.ArtinGaloisNs1316 M w fun x => s y i₀ * s x i - s y i * s x i₀ := ⟨(CoreArithmeticNs3660 D).sub_mem ((CoreArithmeticNs3660 D).smul_mem (fs i).1 _)
      ((CoreArithmeticNs3660 D).smul_mem (fs i₀).1 _), fun γ a x b => by simp only [(fs _).2 γ a x b]; ring⟩
    obtain ⟨C, q⟩ := submodule_mem_lem_284 ch artinGaloisDef_260 cn coreArithmeticDef_1672 IsNormLePred22 IsMatrixSumEqPred2 p d f
    exact polynomial_rings_eq_of_norm_lem_10 c hc ce hy f.1.1 (C := |C|) fun x m => (q x m).trans (mul_le_mul (le_abs_self C)
      (pow_le_pow_right₀ (matrix_linear_le_lem_14 x) (Nat.mul_le_mul_right _ (by omega))) (by positivity) (abs_nonneg C))) hμ
  obtain ⟨C, hC⟩ := matrix_abs_exists_lem_12 c hy (ComplexAnalyticNs6.MatrixLinearNs984.sum_mem_of_ideal_lem_10 c hc ce fr) g1
  have mG : convexMeasureDef_662 y c G ∈ CoreArithmeticNs3660 D := ⟨polynomial_rings_eq_of_diff_on_diff_lem c g1.1, C, _, hC⟩
  have derivSumDef_2 := (val_iff_lem_414 c mvpolyPolyDef_182 hy g1.1).differentiableAt
  have h_eq_hyp_6418 := ((val_iff_lem_414 c mvpolyPolyDef_182 hy (diff_on_diff_eq_lem_40 c matrix_linear_mem_lem_2394)).differentiableAt.fun_mul ((derivSumDef_2.fun_pow 2).fun_inv (pow_ne_zero 2 g2))).hasFDerivAt
  generalize fderiv ℂ (fun z => mvpoly_poly_le_of_submodule_lem y c g z * (G z ^ 2)⁻¹) 0 = a at h_eq_hyp_6418
  have dA : Differentiable ℂ fun z => mvpoly_poly_le_of_submodule_lem y c g 0 * (G 0 ^ 2)⁻¹ + a z := by fun_prop
  obtain ⟨C', hC'⟩ := core_arithmetic_le_lem_1400.isCompact_closure.exists_bound_of_continuousOn dA.continuous.continuousOn
  replace hC' := fun x m => hC' _ (subset_closure (polynomial_rings_mem_lem_408 c (x := x) (f := 0) m).1)
  have polynomial_rings_le_lem_1280 : convexMeasureDef_662 y c (fun z => mvpoly_poly_le_of_submodule_lem y c g 0 * (G 0 ^ 2)⁻¹ + a z) ∈ CoreArithmeticNs3660 D :=
    ⟨polynomial_rings_eq_of_diff_on_diff_lem c dA.differentiableOn, C', 0, fun x m => (hC' x m).trans_eq (by simp)⟩
  have hA := fun z m => deriv_eq_lem_272 c (y := y) (G := fun z => mvpoly_poly_le_of_submodule_lem y c g 0 * (G 0 ^ 2)⁻¹ + a z) (z := z) m
  change ∀ x ∈ D.X, ‖convexMeasureDef_662 y c (fun z => mvpoly_poly_le_of_submodule_lem y c g 0 * (G 0 ^ 2)⁻¹ + a z) x‖ ≤ C' at hC'
  generalize convexMeasureDef_662 y c (fun z => mvpoly_poly_le_of_submodule_lem y c g 0 * (G 0 ^ 2)⁻¹ + a z) = A at polynomial_rings_le_lem_1280 hA hC'
  have log_height_discr_finrank_exists_lem := mul_mem (_root_.pow_mem mG 2) polynomial_rings_le_lem_1280
  obtain ⟨f1, f2, linear_recurrence_eq_lem_228⟩ := H D hn M ((deriv_eq_zero_lem D + 1) * ((4 * n + 1) * w) * 2) k _ (C ^ 2 * C') p d log_height_discr_finrank_exists_lem.1 (fun x m => by
    rw [Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow, pow_mul, mul_right_comm, ← mul_pow]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hC x m) 2) (hC' x m) (norm_nonneg _) (sq_nonneg _)) (le_trans (by
      have : deriv_eq_zero_lem D ≤ n := (Nat.div_le_self _ _).trans ((rank_le_height _).trans hn)
      rw [mul_assoc c₁]
      exact Nat.mul_le_mul_left _ (by nlinarith [Nat.mul_le_mul_right ((4 * n + 1) * w) this])) hk)
  have z0 : ∀ x ∈ D.X, MatrixLinearNs2372.ConvexMeasureNs1122 (s x) (s y) → ∀ γ ∈ D.core_arithmetic_eq_of_matrix_lem_476 M, arithmeticAction γ x ≠ y → convexMeasureDef_662 y c G (arithmeticAction γ x) = 0 := fun x m ⟨t, _, e⟩ γ i q => by
    have m' := polynomial_rings_mem_lem_578 (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 i) m
    refine coreArithmeticDef_2204 _ (polynomial_rings_mem_lem_408 c (f := 0) m').1 (fun z => q ?_) fun j => ?_
    · rw [← (c.bij.2 _ m').2.1, sub_eq_zero.1 z, (c.bij.2 y hy).2.1]
    · rw [(polynomial_rings_mem_lem_408 c m').2, show s (arithmeticAction γ x) j = _ from (fs j).2 γ i x m, show s (arithmeticAction γ x) i₀ = _ from (fs i₀).2 γ i x m, e]
      simp only [Pi.smul_apply, smul_eq_mul]; ring
  have matrix_linear_mem_lem_1776 : ∀ γ : D.core_arithmetic_eq_of_matrix_lem_476 M, γ ≠ 1 → convexMeasureDef_662 y c G (arithmeticAction γ y) = 0 := fun γ q =>
    z0 y hy ⟨1, one_ne_zero, (one_smul _ _).symm⟩ γ γ.2 fun e => q (ncard_supp_eq_zero_of_lin_indep_lem lv d hy γ e)
  have s1 : ∀ f, ∀ x ∈ D.X, CombinatoricsGraphNs1064.idealIdealDef D 1 k f x = f x := fun f x m => by
    rw [CombinatoricsGraphNs1064.idealIdealDef, core_arithmetic_eq_lem_248, show IsAbsPropPred2 D 1 = 1 from matrix_eq_lem_1670, core_arithmetic_eq_lem_21562 cn m, one_pow, div_one]
  have convexMeasureDef_642 : ∀ f, mvpoly_poly_le_of_submodule_lem y c f 0 = f y := fun f => sub_self (c.cd y) ▸ (polynomial_rings_mem_lem_408 c hy).2
  refine ⟨_, f1, f2, ?_, fun v e => ?_, fun x m q => or_iff_not_imp_right.2 fun r => ?_⟩
  · refine ((tsum_eq_single 1 fun γ q => by simp [matrix_linear_mem_lem_1776 γ q]).trans (s1 _ y hy)).trans ?_
    rw [Pi.mul_apply, Pi.pow_apply, ← convexMeasureDef_642 A, hA _ core_arithmetic_le_lem_2942, convexMeasureDef_662, sub_self, map_zero, add_zero, convexMeasureDef_642]
    field_simp
  · obtain ⟨u, rfl⟩ : ∃ u, c.B *ᵥ u = v := e ▸ ComplexAnalyticNs6.ComplexAnalyticNs104.submodule_abs_le_of_matrix_lem c hc ce v
    have matrix_linear_le_lem_2338 := fun γ : D.core_arithmetic_eq_of_matrix_lem_476 M => fun f m => ((core_arithmetic_eq_lem_1398 cn matrix_linear_le_lem_368 lv D).2.2 γ k f (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 γ.2)).1 m
    have fd : ∀ f, D.ComplexAnalyticNs154 f → matrix_eq_lem_36 D (c.B *ᵥ u) f y = fderiv ℂ (mvpoly_poly_le_of_submodule_lem y c f) 0 u := fun f o => by rw [deriv_eq_lem_210 c o hy, artin_galois_eq_lem_1962]
    have polynomial_rings_prop_lem_664 := fun f (o : D.ComplexAnalyticNs154 f) => (val_iff_lem_414 c mvpolyPolyDef_182 hy (diff_on_diff_eq_lem_40 c o)).differentiableAt.hasFDerivAt
    refine ((linear_recurrence_eq_lem_228 y hy _ e).unique (hasSum_single 1 fun γ q => ?_)).trans ?_
    · rw [fd _ (matrix_linear_le_lem_2338 γ _ log_height_discr_finrank_exists_lem).1, (((polynomial_rings_prop_lem_664 _ (core_arithmetic_mem_lem_998 c (ComplexAnalyticNs6.WittSubspaceNs1056.combinatorics_graph_le_lem_676 γ.2) mG).1).pow 2).fun_mul (polynomial_rings_prop_lem_664 _ (matrix_linear_le_lem_2338 γ _ polynomial_rings_le_lem_1280).1)
        |>.congr_of_eventuallyEq (.of_forall fun z => mul_div_assoc _ _ _) : HasFDerivAt (mvpoly_poly_le_of_submodule_lem y c (CombinatoricsGraphNs1064.idealIdealDef D γ k (convexMeasureDef_662 y c G ^ 2 * A))) _ 0).fderiv,
        convexMeasureDef_642, matrix_linear_mem_lem_1776 γ q]
      simp
    rw [fd _ (matrix_linear_le_lem_2338 1 _ log_height_discr_finrank_exists_lem).1, fd _ matrix_linear_mem_lem_2394, ((derivSumDef_2.hasFDerivAt.pow 2).fun_mul h_eq_hyp_6418 |>.congr_of_eventuallyEq
      ((derivSumDef_2.continuousAt.eventually_ne g2).mono fun z q => by field_simp) : HasFDerivAt (mvpoly_poly_le_of_submodule_lem y c g) _ 0).fderiv,
      ((derivSumDef_2.hasFDerivAt.pow 2).fun_mul (a.hasFDerivAt.const_add (mvpoly_poly_le_of_submodule_lem y c g 0 * (G 0 ^ 2)⁻¹)) |>.congr_of_eventuallyEq
        ((matrix_linear_le_lem_2040.eventually_mem core_arithmetic_le_lem_2942).mono fun z m => (s1 _ _ (c.bij.1 _ m).1).trans (congrArg₂ (· ^ 2 * ·) (deriv_eq_lem_272 c m) (hA z m))) :
          HasFDerivAt (mvpoly_poly_le_of_submodule_lem y c (CombinatoricsGraphNs1064.idealIdealDef D (1 : D.core_arithmetic_eq_of_matrix_lem_476 M) k (convexMeasureDef_662 y c G ^ 2 * A))) _ 0).fderiv, map_zero, add_zero]
  · refine (tsum_congr fun γ => ?_).trans tsum_zero
    simp [z0 x m q γ γ.2 fun e => r ⟨γ⁻¹, inv_mem γ.2, by rw [← e, ← core_arithmetic_eq_lem_24950, inv_mul_cancel, core_arithmetic_eq_lem_248]⟩]

end PureShimura.CoreArithmeticNs3740.J
