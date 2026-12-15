module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart81

public section

namespace Corollaries

open Polynomial WeierstrassCurve

open scoped Classical

variable {p : ℕ} [Fact p.Prime]

private noncomputable def zmodZmodDef_130 {A B : Type*} [Ring A] [Ring B] [Algebra (ZMod p) A]
    [Algebra (ZMod p) B] (f : A →+* B) : A →ₐ[ZMod p] B where
  __ := f
  commutes' c := RingHom.congr_fun
    (RingHom.ext_zmod (f.comp (algebraMap (ZMod p) A)) (algebraMap (ZMod p) B)) c

private noncomputable def zmodZmodDef_276 (F : Type*) [Field F] [Algebra (ZMod p) F] :
    F →ₐ[ZMod p] F :=
  haveI : CharP F p := charP_of_injective_algebraMap (algebraMap (ZMod p) F).injective p
  zmodZmodDef_130 (frobenius F p)

private lemma abelian_heights_prop_of_zmod_lem_20 (F : Type*) [Field F] [Algebra (ZMod p) F] (z : F) :
    zmodZmodDef_276 (p := p) F z = z ^ p := rfl

private lemma abelian_heights_eq_of_zmod_lem_36 {F K : Type*} [Field F] [Field K] [Algebra (ZMod p) F]
    [Algebra (ZMod p) K] (g : F →ₐ[ZMod p] K) (φ : K →ₐ[ZMod p] K) (hφ : ∀ z, φ z = z ^ p) :
    g.comp (zmodZmodDef_276 F) = φ.comp g :=
  AlgHom.ext fun z => by simp [abelian_heights_prop_of_zmod_lem_20, hφ]

private lemma abelian_heights_prop_of_zmod_lem_12 {K L : Type} [Field K] [Field L] [Algebra (ZMod p) K]
    [Algebra (ZMod p) L] (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K)
    (ψ : L →ₐ[ZMod p] L) (g : K →ₐ[ZMod p] L) (hg : g.comp φ = ψ.comp g) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) :
    Affine.Point.map (W' := W) g (primeZmodDef_34 W φ i j l P) =
      primeZmodDef_34 W ψ i j l (Affine.Point.map (W' := W) g P) := by
  have h : ∀ Q, Affine.Point.map (W' := W) g (Affine.Point.map (W' := W) φ Q) =
      Affine.Point.map (W' := W) ψ (Affine.Point.map (W' := W) g Q) := fun Q => by
    rw [Affine.Point.map_map, Affine.Point.map_map, hg]
  simp only [primeZmodDef_34, map_add, map_zsmul, h]

private lemma abelian_heights_eq_of_zmod_lem_30 {K : Type} [Field K] [Algebra (ZMod p) K]
    (W : WeierstrassCurve (ZMod p)) (φ : K →ₐ[ZMod p] K) (i j l : ℤ)
    (P : (W.baseChange K).toAffine.Point) :
    primeZmodDef_34 W φ i j l (-P) = -primeZmodDef_34 W φ i j l P := by
  simp only [primeZmodDef_34, map_neg, smul_neg, neg_add]

private lemma abelian_heights_prop_lem_212 {K L : Type} [Field K] [Field L] [Algebra (ZMod p) K]
    [Algebra (ZMod p) L] (W : WeierstrassCurve (ZMod p)) (g : K →ₐ[ZMod p] L)
    (Q : (W.baseChange K).toAffine.Point) (n : Fin 2) :
    (Affine.Point.map (W' := W) g Q).xRep n = g (Q.xRep n) := by
  rcases Q with _ | ⟨x, y, h⟩
  · show (Affine.Point.map (W' := W) g 0).xRep n = g ((0 : (W.baseChange K).toAffine.Point).xRep n)
    rw [map_zero, Affine.Point.xRep_zero, Affine.Point.xRep_zero]
    fin_cases n <;> simp
  · fin_cases n <;> simp [Affine.Point.xRep, Affine.Point.map_some]

private noncomputable def zmodZmodDef_126 (W : WeierstrassCurve (ZMod p)) : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ X)

private noncomputable def zmodZmodDef_32 (W : WeierstrassCurve (ZMod p)) : W.toAffine.FunctionField :=
  algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.root _)

private lemma abelian_heights_prop_of_zmod_lem_4 (W : WeierstrassCurve (ZMod p)) :
    (W.baseChange W.toAffine.FunctionField).toAffine.Equation (zmodZmodDef_126 W) (zmodZmodDef_32 W) := by
  have h0 : AdjoinRoot.mk W.toAffine.polynomial (X ^ 2 + C (C W.a₁ * X + C W.a₃) * X -
      C (X ^ 3 + C W.a₂ * X ^ 2 + C W.a₄ * X + C W.a₆)) = 0 := AdjoinRoot.mk_self
  have h := congrArg (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) h0
  rw [Affine.equation_iff']
  simp only [map_add, map_sub, map_mul, map_pow, map_zero, AdjoinRoot.mk_X, AdjoinRoot.mk_C] at h
  simp only [zmodZmodDef_126, zmodZmodDef_32, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₂, WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄,
    WeierstrassCurve.map_a₆, IsScalarTower.algebraMap_apply (ZMod p) W.toAffine.CoordinateRing
      W.toAffine.FunctionField, AdjoinRoot.algebraMap_eq', RingHom.comp_apply,
    Polynomial.algebraMap_eq]
  linear_combination h

private noncomputable def mvpolyPolyDef_30 (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0) :
    (W.baseChange W.toAffine.FunctionField).toAffine.Point :=
  .some (zmodZmodDef_126 W) (zmodZmodDef_32 W) ((Affine.equation_iff_nonsingular_of_Δ_ne_zero (by
    simpa [WeierstrassCurve.baseChange] using hΔ)).mp (abelian_heights_prop_of_zmod_lem_4 W))

private noncomputable def zmodZmodDef_88 (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y) :
    W.toAffine.CoordinateRing →ₐ[ZMod p] K :=
  AdjoinRoot.liftAlgHom W.toAffine.polynomial (aeval x) y (by
    rw [Affine.equation_iff'] at h
    simp only [Affine.polynomial, eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_C, eval₂_X]
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
      WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h
    simp only [AlgHom.coe_toRingHom, map_add, map_mul, map_pow, aeval_X, aeval_C]
    linear_combination h)

private lemma inj_prop_of_zmod_lem (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) : Function.Injective (zmodZmodDef_88 W h) := by
  have : Module.Finite (ZMod p)[X] W.toAffine.CoordinateRing :=
    Module.Finite.of_basis (Affine.CoordinateRing.basis W.toAffine)
  rw [injective_iff_map_eq_zero]
  intro f hf
  obtain ⟨a, b, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq f
  rw [← Algebra.norm_eq_zero_iff (R := (ZMod p)[X])]
  by_contra coeff_ne_zero_of_val_lem
  apply hx
  refine ⟨_, coeff_ne_zero_of_val_lem, ?_⟩
  have hf' : aeval x a + aeval x b * y = 0 := by
    rw [← hf]
    simp [zmodZmodDef_88, Affine.CoordinateRing.smul]
  rw [Affine.equation_iff'] at h
  simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁, WeierstrassCurve.map_a₂,
    WeierstrassCurve.map_a₃, WeierstrassCurve.map_a₄, WeierstrassCurve.map_a₆] at h
  rw [Affine.CoordinateRing.norm_smul_basis]
  simp only [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C]
  linear_combination (aeval x a - aeval x b * (y + algebraMap (ZMod p) K W.a₁ * x +
    algebraMap (ZMod p) K W.a₃)) * hf' + aeval x b ^ 2 * h

private noncomputable def zmodZmodDef_20 (W : WeierstrassCurve (ZMod p)) :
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

private lemma abelian_heights_eq_of_zmod_lem_16 (W : WeierstrassCurve (ZMod p))
    (f : W.toAffine.CoordinateRing) : zmodZmodDef_20 W (zmodZmodDef_20 W f) = f := by
  have : (zmodZmodDef_20 W).comp (zmodZmodDef_20 W) = AlgHom.id _ _ := by
    apply AdjoinRoot.algHom_ext
    simp only [zmodZmodDef_20, AlgHom.comp_apply, AdjoinRoot.liftAlgHom_root, map_sub, map_neg,
      AdjoinRoot.liftAlgHom_of, Algebra.ofId_apply, AdjoinRoot.algebraMap_eq, AlgHom.id_apply]
    ring
  exact AlgHom.congr_fun this f

private lemma zmod_eq_lem_978 (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    (u : W.toAffine.CoordinateRing) (hu : zmodZmodDef_20 W u = u) :
    ∃ e : (ZMod p)[X], u = AdjoinRoot.of _ e := by
  obtain ⟨a, b, rfl⟩ := Affine.CoordinateRing.exists_smul_basis_eq u
  refine ⟨a, ?_⟩
  have hb : b = 0 := by
    by_contra hb
    have hz : (b * (C W.a₁ * X + C W.a₃)) • (1 : W.toAffine.CoordinateRing) +
        (2 * b) • AdjoinRoot.mk W.toAffine.polynomial X = 0 := by
      simp only [map_add, map_smul, map_one, AdjoinRoot.mk_X, zmodZmodDef_20,
        AdjoinRoot.liftAlgHom_root] at hu
      simp only [Affine.CoordinateRing.smul, AdjoinRoot.mk_X, AdjoinRoot.mk_C, map_mul,
        map_add, map_ofNat] at hu ⊢
      linear_combination -1 * hu
    obtain ⟨h1, h2⟩ := Affine.CoordinateRing.smul_basis_eq_zero hz
    have hc : C W.a₁ * X + C W.a₃ = 0 := (mul_eq_zero.mp h1).resolve_left hb
    have h2' : (2 : (ZMod p)[X]) = 0 := (mul_eq_zero.mp h2).resolve_right hb
    have polynomial_rings_lt_lem_106 : W.a₁ = 0 := by simpa using congrArg (coeff · 1) hc
    have polynomial_rings_eq_lem_5864 : W.a₃ = 0 := by simpa using congrArg (coeff · 0) hc
    have h_le_hyp_2840 : (2 : ZMod p) = 0 := by simpa using congrArg (coeff · 0) h2'
    apply hΔ
    simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈, polynomial_rings_lt_lem_106, polynomial_rings_eq_lem_5864]
    linear_combination (-8 * W.a₂ ^ 2 * (4 * W.a₂ * W.a₆ - W.a₄ ^ 2) - 32 * W.a₄ ^ 3 -
      216 * W.a₆ ^ 2 + 144 * W.a₂ * W.a₄ * W.a₆) * h_le_hyp_2840
  subst hb
  simp [Affine.CoordinateRing.smul]

omit [Fact p.Prime] in
private lemma polynomial_rings_eq_of_inj_lem (W : WeierstrassCurve (ZMod p)) :
    Function.Injective (AdjoinRoot.of W.toAffine.polynomial) := by
  rw [← AdjoinRoot.algebraMap_eq]
  exact FaithfulSMul.algebraMap_injective _ _

private noncomputable def zmodZmodDef_52 (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) : W.toAffine.FunctionField →ₐ[ZMod p] K :=
  IsFractionRing.liftAlgHom (inj_prop_of_zmod_lem W h hx)

private lemma abelian_heights_eq_of_zmod_lem_14 (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) (f : W.toAffine.CoordinateRing) :
    zmodZmodDef_52 W h hx (algebraMap _ _ f) = zmodZmodDef_88 W h f := by
  simp [zmodZmodDef_52, IsFractionRing.lift_algebraMap]

private lemma abelian_heights_eq_of_zmod_lem_54 (W : WeierstrassCurve (ZMod p)) {K : Type} [Field K]
    [Algebra (ZMod p) K] {x y : K} (h : (W.baseChange K).toAffine.Equation x y)
    (hx : Transcendental (ZMod p) x) (q : (ZMod p)[X]) :
    zmodZmodDef_52 W h hx (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (AdjoinRoot.of W.toAffine.polynomial q)) = aeval x q := by
  rw [abelian_heights_eq_of_zmod_lem_14]
  simp [zmodZmodDef_88]

private lemma abelian_heights_prop_of_zmod_lem_18 (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    {K : Type} [Field K] [Algebra (ZMod p) K] {x y : K}
    (h : (W.baseChange K).toAffine.Nonsingular x y) (hx : Transcendental (ZMod p) x) :
    Affine.Point.map (W' := W) (zmodZmodDef_52 W h.1 hx) (mvpolyPolyDef_30 W hΔ) = .some x y h := by
  rw [mvpolyPolyDef_30, Affine.Point.map_some]
  simp only [Affine.Point.some.injEq, zmodZmodDef_126, zmodZmodDef_32, abelian_heights_eq_of_zmod_lem_14]
  simp [zmodZmodDef_88]

private lemma inj_zmod_prop_lem_6 (W : WeierstrassCurve (ZMod p)) :
    Function.Injective ((IsScalarTower.toAlgHom (ZMod p) W.toAffine.CoordinateRing
      W.toAffine.FunctionField).comp ((zmodZmodDef_20 W).restrictScalars (ZMod p))) :=
  (IsFractionRing.injective _ _).comp
    (Function.LeftInverse.injective (abelian_heights_eq_of_zmod_lem_16 W))

private noncomputable def zmodZmodDef_42 (W : WeierstrassCurve (ZMod p)) :
    W.toAffine.FunctionField →ₐ[ZMod p] W.toAffine.FunctionField :=
  IsFractionRing.liftAlgHom (inj_zmod_prop_lem_6 W)

private lemma abelian_heights_eq_of_zmod_lem_4 (W : WeierstrassCurve (ZMod p)) (f : W.toAffine.CoordinateRing) :
    zmodZmodDef_42 W (algebraMap _ _ f) = algebraMap _ _ (zmodZmodDef_20 W f) := by
  rw [zmodZmodDef_42, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
  rfl

private lemma abelian_heights_prop_of_zmod_lem_10 (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0) :
    Affine.Point.map (W' := W) (zmodZmodDef_42 W) (mvpolyPolyDef_30 W hΔ) = -mvpolyPolyDef_30 W hΔ := by
  rw [mvpolyPolyDef_30, Affine.Point.map_some, Affine.Point.neg_some]
  simp only [Affine.Point.some.injEq, zmodZmodDef_126, zmodZmodDef_32, abelian_heights_eq_of_zmod_lem_4]
  constructor
  · simp [zmodZmodDef_20]
  · simp only [zmodZmodDef_20, AdjoinRoot.liftAlgHom_root,
      Affine.negY, WeierstrassCurve.baseChange, WeierstrassCurve.map_a₁,
      WeierstrassCurve.map_a₃, IsScalarTower.algebraMap_apply (ZMod p)
        W.toAffine.CoordinateRing W.toAffine.FunctionField, AdjoinRoot.algebraMap_eq',
      RingHom.comp_apply, Polynomial.algebraMap_eq, map_sub, map_neg, map_add, map_mul]
    ring

private lemma abelian_heights_prop_of_zmod_lem_2 (W : WeierstrassCurve (ZMod p)) (hΔ : W.Δ ≠ 0)
    (Q : (W.baseChange W.toAffine.FunctionField).toAffine.Point)
    (hQ : Affine.Point.map (W' := W) (zmodZmodDef_42 W) Q = -Q) :
    ∃ N D : (ZMod p)[X], IsCoprime N D ∧
      Q.xRep 0 * algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ D) =
        Q.xRep 1 * algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ N) := by
  rcases Q with _ | ⟨x₁, y₁, h₁⟩
  · exact ⟨1, 0, isCoprime_one_left, by simp [Affine.Point.xRep]⟩
  rw [Affine.Point.map_some, Affine.Point.neg_some] at hQ
  have hx₁ : zmodZmodDef_42 W x₁ = x₁ := (Affine.Point.some.inj hQ).1
  obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := W.toAffine.CoordinateRing) x₁
  have hinj : Function.Injective
      (algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField) :=
    IsFractionRing.injective _ _
  have hg0 : g ≠ 0 := nonZeroDivisors.ne_zero hg
  have h_ne_zero_hyp_1250 : zmodZmodDef_20 W g ≠ 0 := fun h0 => hg0 (by
    rw [← abelian_heights_eq_of_zmod_lem_16 W g, h0, map_zero])
  have h_le_hyp_8424 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField g ≠ 0 :=
    (map_ne_zero_iff _ hinj).mpr hg0
  have h_step_hyp_50984 : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (zmodZmodDef_20 W g) ≠ 0 := (map_ne_zero_iff _ hinj).mpr h_ne_zero_hyp_1250
  have hrel : zmodZmodDef_20 W f * g = f * zmodZmodDef_20 W g := by
    apply hinj
    rw [map_div₀, abelian_heights_eq_of_zmod_lem_4, abelian_heights_eq_of_zmod_lem_4, div_eq_div_iff h_step_hyp_50984 h_le_hyp_8424] at hx₁
    rw [map_mul, map_mul, hx₁]
  obtain ⟨e, he⟩ := zmod_eq_lem_978 W hΔ (f * zmodZmodDef_20 W g) (by
    rw [map_mul, abelian_heights_eq_of_zmod_lem_16, hrel])
  obtain ⟨n, hn⟩ := zmod_eq_lem_978 W hΔ (g * zmodZmodDef_20 W g) (by
    rw [map_mul, abelian_heights_eq_of_zmod_lem_16, mul_comm])
  have core_arithmetic_le_lem_1142 : n ≠ 0 := by
    rintro rfl
    rw [map_zero] at hn
    exact mul_ne_zero hg0 h_ne_zero_hyp_1250 hn
  have key : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField f /
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField g *
        algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ n) =
      algebraMap W.toAffine.CoordinateRing _ (AdjoinRoot.of _ e) := by
    rw [← hn, ← he, map_mul, map_mul]
    field_simp
  have matrix_linear_eq_lem_10524 := isCoprime_div_gcd_div_gcd (p := e) core_arithmetic_le_lem_1142
  have core_arithmetic_exists_lem_828 : GCDMonoid.gcd e n ≠ 0 := gcd_ne_zero_of_right core_arithmetic_le_lem_1142
  have matrix_linear_eq_zero_lem_1192 := (EuclideanDomain.mul_div_cancel' core_arithmetic_exists_lem_828 (gcd_dvd_left e n)).symm
  have hn' := (EuclideanDomain.mul_div_cancel' core_arithmetic_exists_lem_828 (gcd_dvd_right e n)).symm
  generalize GCDMonoid.gcd e n = d at matrix_linear_eq_lem_10524 core_arithmetic_exists_lem_828 matrix_linear_eq_zero_lem_1192 hn'
  refine ⟨e / d, n / d, matrix_linear_eq_lem_10524, ?_⟩
  have h_inj_hyp_214 : Function.Injective fun q : (ZMod p)[X] =>
      algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
        (AdjoinRoot.of W.toAffine.polynomial q) := hinj.comp (polynomial_rings_eq_of_inj_lem W)
  have matrix_det_le_of_cont_lem : algebraMap W.toAffine.CoordinateRing W.toAffine.FunctionField
      (AdjoinRoot.of _ d) ≠ 0 := fun h0 => core_arithmetic_exists_lem_828 (h_inj_hyp_214 (h0.trans (by simp)))
  simp only [Affine.Point.xRep_some, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
  apply mul_left_cancel₀ matrix_det_le_of_cont_lem
  rw [matrix_linear_eq_zero_lem_1192, hn', map_mul, map_mul, map_mul, map_mul] at key
  linear_combination key

theorem abelian_heights_eq_lem_1122 : IsPolyPrimeZmodExistsPred := by
  intro p _ W hΔ i j l
  obtain ⟨N, D, hcop, h_eq_hyp_3928⟩ := abelian_heights_prop_of_zmod_lem_2 W hΔ
    (primeZmodDef_34 W (zmodZmodDef_276 W.toAffine.FunctionField) i j l (mvpolyPolyDef_30 W hΔ))
    (((abelian_heights_prop_of_zmod_lem_12 W (zmodZmodDef_276 _) (zmodZmodDef_276 _) (zmodZmodDef_42 W)
      (abelian_heights_eq_of_zmod_lem_36 _ _ (abelian_heights_prop_of_zmod_lem_20 _)) i j l (mvpolyPolyDef_30 W hΔ)).trans
        (congrArg (primeZmodDef_34 W (zmodZmodDef_276 _) i j l)
          (abelian_heights_prop_of_zmod_lem_10 W hΔ))).trans (abelian_heights_eq_of_zmod_lem_30 _ _ _ _ _ _))
  refine ⟨N, D, fun K _ _ φ hφ x y h hx => ⟨hcop, ?_⟩⟩
  have h_step_hyp_57016 := (abelian_heights_prop_of_zmod_lem_12 W (zmodZmodDef_276 _) φ (zmodZmodDef_52 W h.1 hx)
    (abelian_heights_eq_of_zmod_lem_36 _ φ hφ) i j l (mvpolyPolyDef_30 W hΔ)).trans
      (congrArg (primeZmodDef_34 W φ i j l) (abelian_heights_prop_of_zmod_lem_18 W hΔ h hx))
  rw [← h_step_hyp_57016, abelian_heights_prop_lem_212, abelian_heights_prop_lem_212, ← abelian_heights_eq_of_zmod_lem_54 W h.1 hx, ← abelian_heights_eq_of_zmod_lem_54 W h.1 hx, ← map_mul,
    ← map_mul, h_eq_hyp_3928]

end Corollaries
