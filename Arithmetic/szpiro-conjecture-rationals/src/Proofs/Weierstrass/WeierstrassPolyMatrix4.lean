module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries6

public section

namespace AuxNs3019

open Polynomial WeierstrassCurve

open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private noncomputable def ringHomAlgHomZmodDef {A B : Type*} [Ring A] [Ring B] [Algebra (ZMod p) A]
    [Algebra (ZMod p) B] (f : A →+* B) : A →ₐ[ZMod p] B where
  __ := f
  commutes' c := RingHom.congr_fun
    (RingHom.ext_zmod (f.comp (algebraMap (ZMod p) A)) (algebraMap (ZMod p) B)) c

private noncomputable def algHomZmodDef_8 (F : Type*) [Field F] [Algebra (ZMod p) F] :
    F →ₐ[ZMod p] F :=
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  ringHomAlgHomZmodDef (frobenius F p)

private lemma eq_of_zmod_lem_272 (F : Type*) [Field F] [Algebra (ZMod p) F] (z : F) :
    algHomZmodDef_8 (p := p) F z = z ^ p := rfl

private lemma eq_of_alg_hom_zmod_lem_7 {F K : Type*} [Field F] [Field K] [Algebra (ZMod p) F]
    [Algebra (ZMod p) K] (g : F →ₐ[ZMod p] K) (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p) :
    g.comp (algHomZmodDef_8 F) = φ.comp g :=
  AlgHom.ext fun z => by simp [eq_of_zmod_lem_272, hφ]

private lemma of_weierstrass_alg_hom_lem_4 {K L : Type} [Field K] [Field L] [Algebra (ZMod p) K]
    [Algebra (ZMod p) L] (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K)
    (ψ : L →ₐ[ZMod p] L) (g : K →ₐ[ZMod p] L) (hg : g.comp φ = ψ.comp g) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := W) g (weierstrassAlgHomZmodDef_9 W φ i j l P) =
      weierstrassAlgHomZmodDef_9 W ψ i j l (Affine.Point.map (W' := W) g P) := by
  have h : ∀ Q, Affine.Point.map (W' := W) g (Affine.Point.map (W' := W) φ Q) =
      Affine.Point.map (W' := W) ψ (Affine.Point.map (W' := W) g Q) := fun Q => by
    rw [Affine.Point.map_map, Affine.Point.map_map, hg]
  simp only [weierstrassAlgHomZmodDef_9, map_add, map_zsmul, h]

private lemma eq_of_weierstrass_alg_hom_lem_11 {K : Type} [Field K] [Algebra (ZMod p) K]
    (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) :
    weierstrassAlgHomZmodDef_9 W φ i j l (-P) = -weierstrassAlgHomZmodDef_9 W φ i j l P := by
  simp only [weierstrassAlgHomZmodDef_9, map_neg, smul_neg, neg_add]

private lemma aux_lem_9771 {K L : Type} [Field K] [Field L] [Algebra (ZMod p) K]
    [Algebra (ZMod p) L] (W : WeierstrassCurve (ZMod p)) (g : K →ₐ[ZMod p] L)
    (Q : (W.baseChange K).toAffine.Point) (n : Fin 2) :
    (Affine.Point.map (W' := W) g Q).xRep n = g (Q.xRep n) := by
  rcases Q with _ | ⟨x, y, h⟩
  · show (Affine.Point.map (W' := W) g 0).xRep n = g ((0 : (W.baseChange K).toAffine.Point).xRep n)
    rw [map_zero, Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    fin_cases n <;> simp
  · fin_cases n <;> simp [Affine.Point.xRep, Affine.Point.map_some]

private noncomputable def weierstrassAlgHomZmodDef_8 (W : WeierstrassCurve (ZMod p)) : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ X)

private noncomputable def weierstrassAlgHomZmodDef_2 (W : WeierstrassCurve (ZMod p)) : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.root _)

private lemma of_weierstrass_zmod_lem_2 (W : WeierstrassCurve (ZMod p)) :
    (W.baseChange W.toAffine.FunctionField).toAffine.Equation (weierstrassAlgHomZmodDef_8 W) (weierstrassAlgHomZmodDef_2 W) := by
  have h0 : AdjoinRoot.mk W.toAffine.polynomial (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X -
      C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0 := AdjoinRoot.mk_self
  have h := congrArg (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) h0
  rw [Affine.equation_iff']
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  simp only [weierstrassAlgHomZmodDef_8, weierstrassAlgHomZmodDef_2, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, IsScalarTower.algebraMap_apply (ZMod p) W.toAffine.CoordinateRing
      W.toAffine.FunctionField, AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    Polynomial.algebraMap_eq]
  linear_combination h

private noncomputable def aux_sym_174 (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0) :
    (W.baseChange W.toAffine.FunctionField).toAffine.Point :=
  .some (weierstrassAlgHomZmodDef_8 W) (weierstrassAlgHomZmodDef_2 W) ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (by
    simpa [WeierstrassCurve.baseChange] using hΔ)).mp (of_weierstrass_zmod_lem_2 W))

private noncomputable def weierstrassAlgHomZmodDef_5 (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y) :
    W.toAffine.CoordinateRing →ₐ[ZMod p] K :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (aeval x) y (by
    rw [Affine.equation_iff'] at h
    simp only [Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h
    simp only [AlgHom.coe_toRingHom, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination h)

private lemma injective_of_weierstrass_zmod_lem (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) : Function.Injective (weierstrassAlgHomZmodDef_5 W h) := by
  have : Module.Finite (ZMod p)[X] W.toAffine.CoordinateRing :=
    Module.Finite.of_basis (Affine.CoordinateRing.basis W.toAffine)
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨a, b, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq f
  rw [← Algebra.norm_eq_zero_iff (R := (ZMod p)[X])]
  by_contra aux_sym_8036
  apply hx
  refine ⟨_, aux_sym_8036, ?_⟩
  have hf' : aeval x a + aeval x b * y = 0 := by
    rw [← hf]
    simp [weierstrassAlgHomZmodDef_5, Affine.CoordinateRing.smul]
  rw [Affine.equation_iff'] at h
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h
  rw [Affine.CoordinateRing.norm_smul_basis]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  linear_combination (aeval x a - aeval x b * (y + algebraMap (ZMod p) K W.a₁ * x +
    algebraMap (ZMod p) K W.a₃)) * hf' + aeval x b ^ 2 * h

private noncomputable def weierstrassAlgHomZmodDef (W : WeierstrassCurve (ZMod p)) :
    W.toAffine.CoordinateRing →ₐ[(ZMod p)[X]] W.toAffine.CoordinateRing :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (Algebra.ofId _ _)
    (-AdjoinRoot.root _ - AdjoinRoot.of _ (C W.a₁ * X + C W.a₃)) (by
      have h0 : AdjoinRoot.mk W.toAffine.polynomial (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X -
          C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0 := AdjoinRoot.mk_self
      simp only [map_add, map_sub, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h0
      change eval₂ _ _ (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X -
          C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0
      simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X,
        AlgHom.coe_toRingHom, Algebra.ofId_apply, AdjoinRoot.algebraMap_eq, map_add, map_mul,
        map_pow]
      linear_combination h0)

private lemma eq_of_weierstrass_zmod_lem_5 (W : WeierstrassCurve (ZMod p))
    (f : W.toAffine.CoordinateRing) : weierstrassAlgHomZmodDef W (weierstrassAlgHomZmodDef W f) = f := by
  have : (weierstrassAlgHomZmodDef W).comp (weierstrassAlgHomZmodDef W) = AlgHom.id _ _ := by
    apply AdjoinRoot.algHom_ext
    simp only [weierstrassAlgHomZmodDef, AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, map_sub, map_neg,
      AdjoinRoot.liftAlgHom_of, Algebra.ofId_apply, AdjoinRoot.algebraMap_eq, AlgHom.id_apply]
    ring
  exact AlgHom.congr_fun this f

private lemma zmod_eq_of_weierstrass_lem_2 (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    (u : W.toAffine.CoordinateRing) (hu : weierstrassAlgHomZmodDef W u = u) :
    ∃ e : (ZMod p)[X], u = AdjoinRoot.of _ e := by
  obtain ⟨a, b, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq u
  refine ⟨a, ?_⟩
  have hb : b = 0 := by
    by_contra hb
    have hz : (b * (C W.a₁ * X + C W.a₃)) • (1 : W.toAffine.CoordinateRing) +
        (2 * b) • AdjoinRoot.mk W.toAffine.polynomial X = 0 := by
      simp only [map_add, map_smul, map_one, AdjoinRoot.mk_X, weierstrassAlgHomZmodDef,
        AdjoinRoot.liftAlgHom_root] at hu
      simp only [Affine.CoordinateRing.smul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_mul,
        map_add, map_ofNat] at hu ⊢
      linear_combination -1 * hu
    obtain ⟨h1, h2⟩ := Affine.CoordinateRing.smul_basis_eq_zero hz
    have hc : C W.a₁ * X + C W.a₃ = 0 := (mul_eq_zero.mp h1).resolve_left hb
    have h2' : (2 : (ZMod p)[X]) = 0 := (mul_eq_zero.mp h2).resolve_right hb
    have aux_sym_4153 : W.a₁ = 0 := by simpa using congrArg (coeff · 1) hc
    have aux_sym_8664 : W.a₃ = 0 := by simpa using congrArg (coeff · 0) hc
    have h_step_10441 : (2 : ZMod p) = 0 := by simpa using congrArg (coeff · 0) h2'
    apply hΔ
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, aux_sym_4153, aux_sym_8664]
    linear_combination (-8 * W.a₂ ^ 2 * (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) - 32 * W.a₄ ^ 3 -
      216 * W.a₆ ^ 2 + 144 * W.a₂ * W.a₄ * W.a₆) * h_step_10441
  subst hb
  simp [Affine.CoordinateRing.smul]

omit [Fact p.Prime] in
private lemma aux_lem_388 (W : WeierstrassCurve (ZMod p)) :
    Function.Injective (AdjoinRoot.of W.toAffine.polynomial) := by
  rw [← AdjoinRoot.algebraMap_eq]
  exact FaithfulSMul.algebraMap_injective _ _

private noncomputable def weierstrassAlgHomZmodDef_4 (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) : W.toAffine.FunctionField →ₐ[ZMod p] K :=
  IsFractionRing.liftAlgHom (injective_of_weierstrass_zmod_lem W h hx)

private lemma alg_hom_eq_of_weierstrass_zmod_lem_2 (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) (f : W.toAffine.CoordinateRing) :
    weierstrassAlgHomZmodDef_4 W h hx (algebraMap _ _ f) = weierstrassAlgHomZmodDef_5 W h f := by
  simp [weierstrassAlgHomZmodDef_4, IsFractionRing.lift_algebraMap]

private lemma alg_hom_aeval_eq_of_weierstrass_lem (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) (q : (ZMod p)[X]) :
    weierstrassAlgHomZmodDef_4 W h hx (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (AdjoinRoot.of W.toAffine.polynomial q)) = aeval x q := by
  rw [alg_hom_eq_of_weierstrass_zmod_lem_2]
  simp [weierstrassAlgHomZmodDef_5]

private lemma eq_of_weierstrass_zmod_lem_8 (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    {K : Type} [Field K] [Algebra (ZMod p) K] {x y : K}
    (h : (W.baseChange K).toAffine.Nonsingular x y) (hx : Transcendental (ZMod p) x) :
    Affine.Point.map (W' := W) (weierstrassAlgHomZmodDef_4 W h.1 hx) (aux_sym_174 W hΔ) = .some x y h := by
  rw [aux_sym_174, Affine.Point.map_some]
  simp only [Affine.Point.some.injEq, weierstrassAlgHomZmodDef_8, weierstrassAlgHomZmodDef_2, alg_hom_eq_of_weierstrass_zmod_lem_2]
  simp [weierstrassAlgHomZmodDef_5]

private lemma zmod_injective_of_weierstrass_lem (W : WeierstrassCurve (ZMod p)) :
    Function.Injective ((IsScalarTower.toAlgHom (ZMod p) W.toAffine.CoordinateRing
      W.toAffine.FunctionField).comp ((weierstrassAlgHomZmodDef W).restrictScalars (ZMod p))) :=
  (IsFractionRing.injective _ _).comp
    (Function.LeftInverse.injective (eq_of_weierstrass_zmod_lem_5 W))

private noncomputable def weierstrassAlgHomZmodDef_3 (W : WeierstrassCurve (ZMod p)) :
    W.toAffine.FunctionField →ₐ[ZMod p] W.toAffine.FunctionField :=
  IsFractionRing.liftAlgHom (zmod_injective_of_weierstrass_lem W)

private lemma alg_hom_eq_of_weierstrass_zmod_lem (W : WeierstrassCurve (ZMod p)) (f : W.toAffine.CoordinateRing) :
    weierstrassAlgHomZmodDef_3 W (algebraMap _ _ f) = algebraMap _ _ (weierstrassAlgHomZmodDef W f) := by
  rw [weierstrassAlgHomZmodDef_3, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  rfl

private lemma eq_of_weierstrass_zmod_lem_6 (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0) :
    Affine.Point.map (W' := W) (weierstrassAlgHomZmodDef_3 W) (aux_sym_174 W hΔ) = -aux_sym_174 W hΔ := by
  rw [aux_sym_174, Affine.Point.map_some, Affine.Point.neg_some]
  simp only [Affine.Point.some.injEq, weierstrassAlgHomZmodDef_8, weierstrassAlgHomZmodDef_2, alg_hom_eq_of_weierstrass_zmod_lem]
  constructor
  · simp [weierstrassAlgHomZmodDef]
  · simp only [weierstrassAlgHomZmodDef, AdjoinRoot.liftAlgHom_root,
      Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₃, IsScalarTower.algebraMap_apply (ZMod p)
        W.toAffine.CoordinateRing W.toAffine.FunctionField, AdjoinRoot.algebraMap_eq',
      RingHom.comp_apply, Polynomial.algebraMap_eq, map_sub, map_neg, map_add, map_mul]
    ring

private lemma alg_hom_zmod_exists_of_weierstrass_lem (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    (Q : (W.baseChange W.toAffine.FunctionField).toAffine.Point)
    (hQ : Affine.Point.map (W' := W) (weierstrassAlgHomZmodDef_3 W) Q = -Q) :
    ∃ N D : (ZMod p)[X], IsCoprime N D ∧
      Q.xRep 0 * algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ D) =
        Q.xRep 1 * algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ N) := by
  rcases Q with _ | ⟨x₁, y₁, h₁⟩
  · exact ⟨1, 0, isCoprime_one_left, by simp [Affine.Point.xRep]⟩
  rw [Affine.Point.map_some, Affine.Point.neg_some] at hQ
  have hx₁ : weierstrassAlgHomZmodDef_3 W x₁ = x₁ := (Affine.Point.some.inj hQ).1
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) x₁
  have hinj : Function.Injective
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) :=
    IsFractionRing.injective _ _
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have h_step_34997 : weierstrassAlgHomZmodDef W g ≠ 0 := fun h0 => hg0 (by
    rw [← eq_of_weierstrass_zmod_lem_5 W g, h0, map_zero])
  have h_step_30175 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField g ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hg0
  have h_step_45146 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (weierstrassAlgHomZmodDef W g) ≠ 0 := (map_ne_zero_iff _ hinj).mpr h_step_34997
  have hrel : weierstrassAlgHomZmodDef W f * g = f * weierstrassAlgHomZmodDef W g := by
    apply hinj
    rw [map_div₀, alg_hom_eq_of_weierstrass_zmod_lem, alg_hom_eq_of_weierstrass_zmod_lem, div_eq_div_iff h_step_45146 h_step_30175] at hx₁
    rw [map_mul, map_mul, hx₁]
  obtain ⟨e, he⟩ := zmod_eq_of_weierstrass_lem_2 W hΔ (f * weierstrassAlgHomZmodDef W g) (by
    rw [map_mul, eq_of_weierstrass_zmod_lem_5, hrel])
  obtain ⟨n, hn⟩ := zmod_eq_of_weierstrass_lem_2 W hΔ (g * weierstrassAlgHomZmodDef W g) (by
    rw [map_mul, eq_of_weierstrass_zmod_lem_5, mul_comm])
  have aux_sym_1930 : n ≠ 0 := by
    rintro rfl
    rw [map_zero] at hn
    exact mul_ne_zero hg0 h_step_34997 hn
  have key : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField f /
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField g *
        algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ n) =
      algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ e) := by
    rw [← hn, ← he, map_mul, map_mul]
    field_simp
  have aux_sym_8282 := isCoprime_div_gcd_div_gcd (p := e) aux_sym_1930
  have aux_sym_6653 : GCDMonoid.gcd e n ≠ 0 := gcd_ne_zero_of_right aux_sym_1930
  have aux_sym_7719 := (EuclideanDomain.mul_div_cancel' aux_sym_6653 (gcd_dvd_left e n)).symm
  have hn' := (EuclideanDomain.mul_div_cancel' aux_sym_6653 (gcd_dvd_right e n)).symm
  generalize GCDMonoid.gcd e n = d at aux_sym_8282 aux_sym_6653 aux_sym_7719 hn'
  refine ⟨e / d, n / d, aux_sym_8282, ?_⟩
  have h_step_36169 : Function.Injective fun q : (ZMod p)[X] =>
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (AdjoinRoot.of W.toAffine.polynomial q) := hinj.comp (aux_lem_388 W)
  have aux_sym_5150 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (AdjoinRoot.of _ d) ≠ 0 := fun h0 => aux_sym_6653 (h_step_36169 (h0.trans (by simp)))
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  apply mul_left_cancel₀ aux_sym_5150
  rw [aux_sym_7719, hn', map_mul, map_mul, map_mul, map_mul] at key
  linear_combination key

theorem aux_lem_11464 : weierstrassPolyAlgHomDef := by
  intro p _ W hΔ i j l
  obtain ⟨N, D, hcop, h_step_22190⟩ := alg_hom_zmod_exists_of_weierstrass_lem W hΔ
    (weierstrassAlgHomZmodDef_9 W (algHomZmodDef_8 W.toAffine.FunctionField) i j l (aux_sym_174 W hΔ))
    (((of_weierstrass_alg_hom_lem_4 W (algHomZmodDef_8 _) (algHomZmodDef_8 _) (weierstrassAlgHomZmodDef_3 W)
      (eq_of_alg_hom_zmod_lem_7 _ _ (eq_of_zmod_lem_272 _)) i j l (aux_sym_174 W hΔ)).trans
        (congrArg (weierstrassAlgHomZmodDef_9 W (algHomZmodDef_8 _) i j l)
          (eq_of_weierstrass_zmod_lem_6 W hΔ))).trans (eq_of_weierstrass_alg_hom_lem_11 _ _ _ _ _ _))
  refine ⟨N, D, fun K _ _ φ hφ x y h hx => ⟨hcop, ?_⟩⟩
  have h_step_50466 := (of_weierstrass_alg_hom_lem_4 W (algHomZmodDef_8 _) φ (weierstrassAlgHomZmodDef_4 W h.1 hx)
    (eq_of_alg_hom_zmod_lem_7 _ φ hφ) i j l (aux_sym_174 W hΔ)).trans
      (congrArg (weierstrassAlgHomZmodDef_9 W φ i j l) (eq_of_weierstrass_zmod_lem_8 W hΔ h hx))
  rw [← h_step_50466, aux_lem_9771, aux_lem_9771, ← alg_hom_aeval_eq_of_weierstrass_lem W h.1 hx, ← alg_hom_aeval_eq_of_weierstrass_lem W h.1 hx, ← map_mul,
    ← map_mul, h_step_22190]

end AuxNs3019
