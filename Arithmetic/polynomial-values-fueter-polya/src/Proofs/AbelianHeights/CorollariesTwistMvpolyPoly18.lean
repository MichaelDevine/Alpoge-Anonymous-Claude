module
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart37
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart25
public import Proofs.CoreArithmetic.CorollariesDiscr2
public import Proofs.PolynomialRings.CoreArithmeticNs144PolynomialRingsEq
public import Proofs.ZetaLSeries.CombinatoricsGraphNs40MatrixMatrixIff
public import Proofs.AbelianHeights.Torsion2PointsCombinatoricsGraphEq

@[expose] public section

namespace Corollaries

open Matrix
open scoped MatrixGroups

namespace AbelianHeightsTwistNs

open AbcStatement UpperHalfPlane CongruenceSubgroup
open Corollaries.ZetaLSeriesNs34 Corollaries.ZetaLSeriesNs34.Torsion2
open scoped ModularForm

section Twist

variable {p : ℕ} [Fact p.Prime]

open Classical in
private def mvpolyPolyDef_18 (t : ZMod p) (a : Fin 2 → ZMod p) : Fin 2 → ZMod p := ![a 0, t * a 1]

open Classical in
private lemma polynomial_rings_eq_lem_3172 (t : ZMod p) (a b : Fin 2 → ZMod p) :
    mvpolyPolyDef_18 t (a + b) = mvpolyPolyDef_18 t a + mvpolyPolyDef_18 t b := by
  funext i
  fin_cases i <;> simp [mvpolyPolyDef_18, mul_add]

open Classical in
private lemma matrix_linear_eq_of_submodule_matrix_lem_26 (t : ZMod p) (a : Fin 2 → ZMod p) : mvpolyPolyDef_18 t (-a) = -mvpolyPolyDef_18 t a := by
  funext i
  fin_cases i <;> simp [mvpolyPolyDef_18]

open Classical in
private def coreArithmeticDef_2270 (t : ZMod p) (ht : t ≠ 0) : (Fin 2 → ZMod p) ≃ (Fin 2 → ZMod p) where
  toFun := mvpolyPolyDef_18 t
  invFun := mvpolyPolyDef_18 t⁻¹
  left_inv a := by
    funext i
    fin_cases i <;> simp [mvpolyPolyDef_18, inv_mul_cancel_left₀ ht]
  right_inv a := by
    funext i
    fin_cases i <;> simp [mvpolyPolyDef_18, mul_inv_cancel_left₀ ht]

open Classical in
private lemma zmod_prop_of_prime_lem_32 :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hp,
    Nat.cast_one, mul_one]
  exact Complex.isPrimitiveRoot_exp p (by omega)

open Classical in
private lemma polynomial_rings_exists_of_coprime_lem_6 (σ : ℂ ≃+* ℂ) :
    ∃ t : ZMod p, t ≠ 0 ∧ σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t := by
  have hprim : IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p :=
    zmod_prop_of_prime_lem_32
  have deriv_coeff_nat_deg_le_lem_6 : σ (ZMod.stdAddChar (1 : ZMod p)) ^ p = 1 := by
    rw [← map_pow, hprim.pow_eq_one, map_one]
  obtain ⟨i, hi, hi'⟩ := hprim.eq_pow_of_pow_eq_one deriv_coeff_nat_deg_le_lem_6
  refine ⟨(i : ZMod p), ?_, ?_⟩
  · intro h0
    have matrix_linear_eq_zero_lem_1390 : i = 0 := by
      rw [ZMod.natCast_eq_zero_iff] at h0
      exact Nat.eq_zero_of_dvd_of_lt h0 hi
    subst matrix_linear_eq_zero_lem_1390
    have : σ (ZMod.stdAddChar (1 : ZMod p)) = σ 1 := by rw [← hi', pow_zero, map_one]
    have h1 := σ.injective this
    have := hprim.pow_eq_one_iff_dvd 1
    rw [pow_one] at this
    have hp1 : p ∣ 1 := this.1 h1
    exact (Fact.out : p.Prime).one_lt.ne' (Nat.dvd_one.1 hp1)
  · rw [← hi', ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]

open Classical in
private lemma zmod_eq_lem_300 (t : ZMod p) :
    ZMod.stdAddChar t = ZMod.stdAddChar (1 : ZMod p) ^ t.val := by
  rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_zmod_val]

open Classical in
private lemma combinatorics_graph_eq_lem_380 (h_step_hyp_17296 : IsSubmoduleCoeffAbsExistsPred) (coreArithmeticDef_2204 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * coreArithmeticDef_2204 a τ = combinatorics_graph_eq_lem_2332 3 a τ)
    (hc3 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t →
      ∀ a m, σ ((qExpansion p (coreArithmeticDef_2204 a)).coeff m) = (qExpansion p (coreArithmeticDef_2204 ![a 0, t * a 1])).coeff m)
    (artin_galois_eq_lem_1364 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (h_eq_hyp_1984 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * artin_galois_eq_lem_1364 a τ = combinatorics_graph_eq_lem_2332 5 a τ)
    (h_eq_hyp_3754 : ∀ (σ : ℂ ≃+* ℂ) (t : ZMod p), σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t →
      ∀ a m, σ ((qExpansion p (artin_galois_eq_lem_1364 a)).coeff m) = (qExpansion p (artin_galois_eq_lem_1364 ![a 0, t * a 1])).coeff m)
    (σ : ℂ ≃+* ℂ) (t : ZMod p) (ht : t ≠ 0)
    (hζ : σ (ZMod.stdAddChar (1 : ZMod p)) = ZMod.stdAddChar t)
    (c₄ c₆ : ℂ) (τ : ℍ) (μ : ℂ) (hM : IsAbelianHeightsNeZeroPred52 c₄ c₆ τ μ) (h4 : σ c₄ = c₄) (core_arithmetic_eq_lem_23628 : σ c₆ = c₆) :
    ∃ γ : SL(2, ℤ),
      (∀ b, σ (μ ^ 3 * coreArithmeticDef_2204 b τ) =
        μ ^ 3 * coreArithmeticDef_2204 (mvpolyPolyDef_18 t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ) ∧
      ∀ b, σ (μ ^ 5 * artin_galois_eq_lem_1364 b τ) =
        μ ^ 5 * artin_galois_eq_lem_1364 (mvpolyPolyDef_18 t b ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1) τ := by
  let wt : (Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p) → ℕ := Sum.elim (fun _ => 3) fun _ => 5
  let G : ∀ i, ModularForm (Gamma p) (wt i) := fun i => match i with
    | .inl a => coreArithmeticDef_2204 a
    | .inr a => artin_galois_eq_lem_1364 a
  let u : Equiv.Perm ((Fin 2 → ZMod p) ⊕ (Fin 2 → ZMod p)) :=
    Equiv.sumCongr (coreArithmeticDef_2270 t ht) (coreArithmeticDef_2270 t ht)
  have hp1 : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  obtain ⟨γ, hγ⟩ := h_step_hyp_17296 p _ wt G σ u hp1 (by rintro (a | a) <;> rfl) (by
    rintro (a | a) γ
    · refine Submodule.subset_span
        ⟨.inl (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1), rfl, ?_⟩
      exact zmod_dvd_lem_4 3 coreArithmeticDef_2204 hg3 a γ
    · refine Submodule.subset_span
        ⟨.inr (a ᵥ* (SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ).1), rfl, ?_⟩
      exact zmod_dvd_lem_4 5 artin_galois_eq_lem_1364 h_eq_hyp_1984 a γ) (by
    rintro (a | a) m
    · exact hc3 σ t hζ a m
    · exact h_eq_hyp_3754 σ t hζ a m) c₄ c₆ τ τ μ μ hM (by rw [h4, core_arithmetic_eq_lem_23628]; exact hM)
  refine ⟨γ, fun b => ?_, fun b => ?_⟩
  · exact (hγ (.inl b)).trans
      (congrArg (fun f => μ ^ 3 * f τ) (zmod_dvd_lem_4 3 coreArithmeticDef_2204 hg3 (mvpolyPolyDef_18 t b) γ))
  · exact (hγ (.inr b)).trans
      (congrArg (fun f => μ ^ 5 * f τ) (zmod_dvd_lem_4 5 artin_galois_eq_lem_1364 h_eq_hyp_1984 (mvpolyPolyDef_18 t b) γ))

open Classical in
private lemma abelian_heights_prop_of_deriv_zmod_lem (τ : ℍ) (μ : ℂ) (hμ : μ ≠ 0)
    (coreArithmeticDef_2204 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 3)
    (hg3 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 3 * coreArithmeticDef_2204 a τ = combinatorics_graph_eq_lem_2332 3 a τ)
    (artin_galois_eq_lem_1364 : (Fin 2 → ZMod p) → ModularForm (Gamma p) 5)
    (h_eq_hyp_1984 : ∀ a τ, (2 * Real.pi * Complex.I) ^ 5 * artin_galois_eq_lem_1364 a τ = combinatorics_graph_eq_lem_2332 5 a τ) (a : Fin 2 → ZMod p)
    (hz : polynomialRingsDef_88 τ μ a ∉ (CombinatoricsGraphNs40.IsMatrixMatrixIffPred τ μ hμ).lattice)
    (hd : (CombinatoricsGraphNs40.IsMatrixMatrixIffPred τ μ hμ).derivWeierstrassP (polynomialRingsDef_88 τ μ a) ≠ 0) :
    (CombinatoricsGraphNs40.IsMatrixMatrixIffPred τ μ hμ).weierstrassP (polynomialRingsDef_88 τ μ a) * (μ ^ 3 * coreArithmeticDef_2204 (-a) τ) =
      -(p : ℂ) ^ 2 * (μ ^ 5 * artin_galois_eq_lem_1364 (-a) τ) ∧ μ ^ 3 * coreArithmeticDef_2204 (-a) τ ≠ 0 := by
  set L := CombinatoricsGraphNs40.IsMatrixMatrixIffPred τ μ hμ
  have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hS : ∀ (k : ℕ) (g : (Fin 2 → ZMod p) → ModularForm (Gamma p) k),
      (∀ a τ, (2 * Real.pi * Complex.I) ^ k * g a τ = combinatorics_graph_eq_lem_2332 k a τ) →
      L.sumInvPow (polynomialRingsDef_88 τ μ a) k = (μ * p * Complex.I) ^ k * g (-a) τ := by
    intro k g hg
    rw [polynomialRingsDef_88, CombinatoricsGraphNs40.zmod_eq_of_prime_sum_lem_2]
    change (μ * p / (2 * Real.pi)) ^ k * combinatorics_graph_eq_lem_2332 k (-a) τ = _
    rw [← hg, ← mul_assoc, ← mul_pow]
    congr 2
    field_simp
  have hrel := CombinatoricsGraphNs40.zeta_lseries_eq_lem_10 L _ hz hd
  have val_fld_3972 : L.sumInvPow (polynomialRingsDef_88 τ μ a) 3 ≠ 0 := by
    intro h0
    apply hd
    rw [CombinatoricsGraphNs40.zeta_lseries_eq_lem_50, h0, mul_zero]
  have has_deriv_eq_lem_70 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq, neg_one_mul]
  have h_integrable_hyp_20 : Complex.I ^ 5 = Complex.I := by
    rw [show (5 : ℕ) = 2 + 2 + 1 from rfl, pow_succ, pow_add, Complex.I_sq]
    ring
  rw [hS 3 coreArithmeticDef_2204 hg3, hS 5 artin_galois_eq_lem_1364 h_eq_hyp_1984] at hrel
  rw [hS 3 coreArithmeticDef_2204 hg3] at val_fld_3972
  simp only [mul_pow, has_deriv_eq_lem_70, h_integrable_hyp_20] at hrel val_fld_3972
  constructor
  · apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.2 Complex.I_ne_zero) (pow_ne_zero 3 hp))
    linear_combination hrel
  · intro h0
    apply val_fld_3972
    linear_combination (-(p : ℂ) ^ 3 * Complex.I) * h0

end Twist

open Classical in
private lemma abelian_heights_prop_lem_212 {F K K' : Type*} [Field F] [Field K] [Field K'] [Algebra F K] [Algebra F K']
    {W : WeierstrassCurve F} (f : K →ₐ[F] K') (P : (W.baseChange K).toAffine.Point) (hP : P ≠ 0) :
    (WeierstrassCurve.Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y h =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    rfl

open Classical in
private lemma abelian_heights_eq_lem_1384 {K : Type*} [Field K] {W : WeierstrassCurve K}
    (P Q : W.toAffine.Point) (hP : P ≠ 0) (hQ : Q ≠ 0) (h : P.xRep 0 = Q.xRep 0) :
    P = Q ∨ P = -Q := by
  cases P with
  | zero => exact absurd rfl hP
  | some x y hxy =>
    cases Q with
    | zero => exact absurd rfl hQ
    | some x' y' hxy' =>
      have hx : x = x' := h
      subst hx
      rcases WeierstrassCurve.Affine.Y_eq_of_X_eq hxy.1 hxy'.1 rfl with hy | hy
      · left
        subst hy
        rfl
      · right
        rw [WeierstrassCurve.Affine.Point.neg_some]
        subst hy
        rfl

open Classical in
private theorem zmod_exists_of_prime_lem_4 (h_step_hyp_17296 : IsSubmoduleCoeffAbsExistsPred) (h_step_hyp_54988 : IsPrimeCoeffSumExistsPred)
    (h_step_hyp_29934 : IsSurjIffPred2) (h_step_hyp_6928 : PrimeProdZmodStruct) (F : Type) [Field F] [NumberField F]
    (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime] (ι : AlgebraicClosure F →+* ℂ) (τ : ℍ) (μ : ℂ)
    (hΔ : W.Δ ≠ 0) (hp3 : 3 ≤ p)
    (hM : IsAbelianHeightsNeZeroPred52 (ι (algebraMap F _ W.c₄)) (ι (algebraMap F _ W.c₆)) τ μ) :
    ∃ (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (ζ : AlgebraicClosure F),
      IsInjZmodEqZeroPred W p e ∧ ι ζ = ZMod.stdAddChar (1 : ZMod p) ∧ ∀ σ, ∃ (t : ZMod p)
        (g : SL(2, ZMod p)), σ ζ = ζ ^ t.val ∧
          ∀ a, schemesCurvesDef_452 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1) := by
  have hμ : μ ≠ 0 := hM.1
  have h2 : ∀ a : Fin 2 → ZMod p, a + a = 0 → a = 0 := by
    have h_le_hyp_11598 : (2 : ZMod p) ≠ 0 := by
      intro h
      have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
      rw [ZMod.natCast_eq_zero_iff] at h'
      have := Nat.le_of_dvd (by norm_num) h'
      omega
    intro a ha
    funext i
    have : (2 : ZMod p) * a i = 0 := by rw [two_mul]; exact congrFun ha i
    exact (mul_eq_zero.1 this).resolve_left h_le_hyp_11598
  obtain ⟨coreArithmeticDef_2204, hg3, hc3⟩ := h_step_hyp_54988 p 3 le_rfl
  obtain ⟨artin_galois_eq_lem_1364, h_eq_hyp_1984, h_eq_hyp_3754⟩ := h_step_hyp_54988 p 5 (by norm_num)
  set combinatoricsGraphDef_634 := ι (algebraMap F (AlgebraicClosure F) W.c₄)
  set polynomial_rings_prop_lem_1164 := ι (algebraMap F (AlgebraicClosure F) W.c₆)
  have hz : ZMod.stdAddChar (1 : ZMod p) ∈ Set.range ι := by
    refine CoreArithmeticNs144.polynomial_rings_mem_lem_226 ι _ (Set.range fun t : ZMod p => ZMod.stdAddChar t)
      (Set.finite_range _) fun σ _ => ?_
    obtain ⟨t, -, hζ⟩ := polynomial_rings_exists_of_coprime_lem_6 (p := p) σ
    exact ⟨t, hζ.symm⟩
  obtain ⟨ζ, h_step_hyp_17750⟩ := hz
  let _ : Algebra F ℂ := (ι.comp (algebraMap F (AlgebraicClosure F))).toAlgebra
  let core_arithmetic_mem_lem_790 : AlgebraicClosure F →ₐ[F] ℂ := { ι with commutes' := fun _ => rfl }
  set L := CombinatoricsGraphNs40.IsMatrixMatrixIffPred τ μ hμ
  have hL : IsAbelianHeightsEqPred336 (W.baseChange ℂ) L := by
    constructor
    · rw [CombinatoricsGraphNs40.zeta_lseries_eq_lem_62]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₄]
      change _ = combinatoricsGraphDef_634 / 12
      rw [hM.2.1]
    · rw [CombinatoricsGraphNs40.zeta_lseries_eq_lem_48]
      simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_c₆]
      change _ = polynomial_rings_prop_lem_1164 / 216
      rw [hM.2.2]
  obtain ⟨φ, h_surj_hyp_32, det_exists_lem_30, hx⟩ := h_step_hyp_29934 (W.baseChange ℂ) L hL
  set ψ := combinatoricsGraphDef_254 (p := p) τ μ hμ φ det_exists_lem_30
  have h_inj_hyp_124 := inj_prop_lem_82 (p := p) τ μ hμ φ det_exists_lem_30
  obtain ⟨e', matrix_linear_eq_zero_lem_1192, -⟩ := h_step_hyp_6928 F W p hΔ hp3
  set h_eq_hyp_4806 := WeierstrassCurve.Affine.Point.map (W' := W) core_arithmetic_mem_lem_790
  have h_inj_hyp_30 : Function.Injective h_eq_hyp_4806 := WeierstrassCurve.Affine.Point.map_injective core_arithmetic_mem_lem_790
  have hrange : ∀ b, ∃ a, ψ a = h_eq_hyp_4806 (e' b) := fun b => AddMonoidHom.mem_range.1
    (abelian_heights_mem_of_surj_lem τ μ hμ φ h_surj_hyp_32 det_exists_lem_30 _ (by
      rw [← map_nsmul, ← map_nsmul]
      have : p • b = 0 := by
        funext i
        simp [nsmul_eq_mul]
      rw [this, map_zero, map_zero]))
  choose M h_step_hyp_39418 using hrange
  have h_step_hyp_8548 : ∀ b c, M (b + c) = M b + M c := fun b c =>
    h_inj_hyp_124 (by rw [map_add, h_step_hyp_39418, h_step_hyp_39418, h_step_hyp_39418, map_add, map_add])
  have h_eq_hyp_4702 : Function.Injective M := fun b c h => matrix_linear_eq_zero_lem_1192.1 (h_inj_hyp_30 (by rw [← h_step_hyp_39418, ← h_step_hyp_39418, h]))
  let h_zmod_eq_hyp_34 : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) := AddMonoidHom.mk' M h_step_hyp_8548
  have hMb : Function.Bijective h_zmod_eq_hyp_34 := ⟨h_eq_hyp_4702, Finite.injective_iff_surjective.1 h_eq_hyp_4702⟩
  let h_eq_hyp_6944 := AddEquiv.ofBijective h_zmod_eq_hyp_34 hMb
  let e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W := e'.comp h_eq_hyp_6944.symm.toAddMonoidHom
  have h_step_hyp_39982 : ∀ a, h_eq_hyp_4806 (e a) = ψ a := by
    intro a
    change h_eq_hyp_4806 (e' (h_eq_hyp_6944.symm a)) = ψ a
    rw [← h_step_hyp_39418]
    congr 1
    exact h_eq_hyp_6944.apply_symm_apply a
  have he : IsInjZmodEqZeroPred W p e := by
    refine ⟨matrix_linear_eq_zero_lem_1192.1.comp h_eq_hyp_6944.symm.injective, fun T hT => ?_⟩
    obtain ⟨b, rfl⟩ := matrix_linear_eq_zero_lem_1192.2 T hT
    exact ⟨h_eq_hyp_6944 b, by change e' (h_eq_hyp_6944.symm (h_eq_hyp_6944 b)) = e' b; rw [h_eq_hyp_6944.symm_apply_apply]⟩
  have h_ne_zero_hyp_1598 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → ψ a ≠ 0 := fun a ha h =>
    ha (h_inj_hyp_124 (h.trans (map_zero ψ).symm))
  have h_mem_hyp_3538 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → polynomialRingsDef_88 τ μ a ∉ L.lattice := fun a ha h =>
    ha ((abelian_heights_iff_of_zmod_lem_6 τ μ hμ a).1 h)
  have hd : ∀ a : Fin 2 → ZMod p, a ≠ 0 → L.derivWeierstrassP (polynomialRingsDef_88 τ μ a) ≠ 0 := by
    intro a ha h0
    have h_eq_hyp_3140 := abelian_heights_mem_of_deriv_lem _ L hL φ det_exists_lem_30 hx _ (h_mem_hyp_3538 a ha) h0
    apply ha (h2 a (h_inj_hyp_124 _))
    rw [map_add, map_zero]
    change φ (polynomialRingsDef_88 τ μ a) + φ (polynomialRingsDef_88 τ μ a) = 0
    rw [← map_add, ← two_mul, det_exists_lem_30]
    exact h_eq_hyp_3140
  have h_step_hyp_36518 : ∀ a : Fin 2 → ZMod p, a ≠ 0 → (ψ a).xRep 0 =
      L.weierstrassP (polynomialRingsDef_88 τ μ a) - (W.baseChange ℂ).b₂ / 12 := fun a ha => hx _ (h_mem_hyp_3538 a ha)
  refine ⟨e, ζ, he, h_step_hyp_17750, fun σ => ?_⟩
  obtain ⟨σ', hσ'⟩ := CoreArithmeticNs144.polynomial_rings_eq_lem_4264 ι σ
  have hfix : ∀ r : F, σ' (ι (algebraMap F _ r)) = ι (algebraMap F _ r) := fun r => by
    rw [hσ', σ.commutes]
  obtain ⟨t, ht, h_step_hyp_49302⟩ := polynomial_rings_exists_of_coprime_lem_6 (p := p) σ'
  obtain ⟨γ, h3, h5⟩ := combinatorics_graph_eq_lem_380 h_step_hyp_17296 coreArithmeticDef_2204 hg3 hc3 artin_galois_eq_lem_1364 h_eq_hyp_1984 h_eq_hyp_3754 σ' t ht h_step_hyp_49302 combinatoricsGraphDef_634 polynomial_rings_prop_lem_1164 τ μ hM
    (hfix _) (hfix _)
  set G := SpecialLinearGroup.map (Int.castRingHom (ZMod p)) γ
  let A : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    AddMonoidHom.mk' (fun a => mvpolyPolyDef_18 t a ᵥ* G.1) fun a b => by rw [polynomial_rings_eq_lem_3172, Matrix.add_vecMul]
  have h_submodule_hyp_62 : Function.Injective A := fun a b h =>
    (coreArithmeticDef_2270 t ht).injective (abelian_heights_eq_of_inj_lem G h)
  let σA : ℂ →ₐ[F] ℂ := { σ'.toRingHom with commutes' := fun r => hfix r }
  have hcomm : ∀ P, h_eq_hyp_4806 (schemesCurvesDef_452 W σ P) =
      WeierstrassCurve.Affine.Point.map (W' := W) σA (h_eq_hyp_4806 P) := by
    intro P
    have hc : core_arithmetic_mem_lem_790.comp (σ : AlgebraicClosure F →ₐ[F] AlgebraicClosure F) = σA.comp core_arithmetic_mem_lem_790 := by
      ext y
      exact (hσ' y).symm
    simp only [schemesCurvesDef_452, h_eq_hyp_4806, WeierstrassCurve.Affine.Point.map_map, hc]
  have h_step_hyp_63322 : ∀ a, (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = ψ.comp A a ∨
      (WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ a = -ψ.comp A a := by
    intro a
    by_cases ha : a = 0
    · left
      subst ha
      simp
    have hAa : A a ≠ 0 := fun h => ha (h_submodule_hyp_62 (h.trans (map_zero A).symm))
    apply abelian_heights_eq_lem_1384
    · exact fun h =>
        h_ne_zero_hyp_1598 a ha (WeierstrassCurve.Affine.Point.map_injective σA (h.trans (map_zero _).symm))
    · exact h_ne_zero_hyp_1598 _ hAa
    change (WeierstrassCurve.Affine.Point.map (W' := W) σA (ψ a)).xRep 0 = (ψ (A a)).xRep 0
    rw [abelian_heights_prop_lem_212 σA _ (h_ne_zero_hyp_1598 a ha), h_step_hyp_36518 a ha, h_step_hyp_36518 _ hAa]
    obtain ⟨r1, -⟩ := abelian_heights_prop_of_deriv_zmod_lem τ μ hμ coreArithmeticDef_2204 hg3 artin_galois_eq_lem_1364 h_eq_hyp_1984 a (h_mem_hyp_3538 a ha) (hd a ha)
    obtain ⟨r2, polynomial_rings_not_lem_24⟩ := abelian_heights_prop_of_deriv_zmod_lem τ μ hμ coreArithmeticDef_2204 hg3 artin_galois_eq_lem_1364 h_eq_hyp_1984 (A a) (h_mem_hyp_3538 _ hAa) (hd _ hAa)
    have hnA : mvpolyPolyDef_18 t (-a) ᵥ* G.1 = -A a := by
      rw [matrix_linear_eq_of_submodule_matrix_lem_26, Matrix.neg_vecMul]
      rfl
    have matrix_linear_eq_lem_9940 : σ' (μ ^ 3 * coreArithmeticDef_2204 (-a) τ) = μ ^ 3 * coreArithmeticDef_2204 (-A a) τ := by rw [h3, hnA]
    have matrix_linear_eq_lem_8308 : σ' (μ ^ 5 * artin_galois_eq_lem_1364 (-a) τ) = μ ^ 5 * artin_galois_eq_lem_1364 (-A a) τ := by rw [h5, hnA]
    have key : σ' (L.weierstrassP (polynomialRingsDef_88 τ μ a)) =
        L.weierstrassP (polynomialRingsDef_88 τ μ (A a)) := by
      have := congrArg σ' r1
      rw [map_mul, matrix_linear_eq_lem_9940, map_mul, map_neg, map_pow, map_natCast, matrix_linear_eq_lem_8308] at this
      exact mul_right_cancel₀ polynomial_rings_not_lem_24 (this.trans r2.symm)
    change σ' (L.weierstrassP (polynomialRingsDef_88 τ μ a) - (W.baseChange ℂ).b₂ / 12) =
      L.weierstrassP (polynomialRingsDef_88 τ μ (A a)) - (W.baseChange ℂ).b₂ / 12
    rw [map_sub, map_div₀, key, map_ofNat]
    congr 2
    simp only [WeierstrassCurve.baseChange, WeierstrassCurve.map_b₂]
    exact hfix _
  have h_step_hyp_4922 : σ ζ = ζ ^ t.val := ι.injective (by
    rw [← hσ', h_step_hyp_17750, h_step_hyp_49302, map_pow, h_step_hyp_17750, zmod_eq_lem_300])
  rcases abelian_heights_eq_of_inj_lem_10 ((WeierstrassCurve.Affine.Point.map (W' := W) σA).comp ψ) (ψ.comp A)
      (h_inj_hyp_124.comp h_submodule_hyp_62) h2 h_step_hyp_63322 with hpos | hneg
  · refine ⟨t, G, h_step_hyp_4922, fun a => h_inj_hyp_30 ?_⟩
    rw [hcomm, h_step_hyp_39982, h_step_hyp_39982]
    exact hpos a
  · refine ⟨t, -G, h_step_hyp_4922, fun a => h_inj_hyp_30 ?_⟩
    rw [hcomm, h_step_hyp_39982, h_step_hyp_39982]
    refine (hneg a).trans ?_
    change -ψ (A a) = ψ (mvpolyPolyDef_18 t a ᵥ* (-G).1)
    rw [← map_neg]
    congr 1
    change -(mvpolyPolyDef_18 t a ᵥ* G.1) = mvpolyPolyDef_18 t a ᵥ* (-G).1
    rw [SpecialLinearGroup.coe_neg, Matrix.vecMul_neg]

end AbelianHeightsTwistNs

open Classical in
theorem zmod_exists_of_prime_lem_2 (h_step_hyp_29934 : IsSurjIffPred2) (h_step_hyp_6928 : PrimeProdZmodStruct)
    (F : Type) [Field F] [NumberField F] (W : WeierstrassCurve F) (p : ℕ) [Fact p.Prime]
    (hΔ : W.Δ ≠ 0) (hp : 3 ≤ p) :
    ∃ (e : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) (ζ : AlgebraicClosure F),
      IsInjZmodEqZeroPred W p e ∧ IsPrimitiveRoot ζ p ∧ ∀ σ, ∃ (t : ZMod p) (g : SL(2, ZMod p)),
        σ ζ = ζ ^ t.val ∧ ∀ a, schemesCurvesDef_452 W σ (e a) = e (![a 0, t * a 1] ᵥ* g.1) := by
  obtain ⟨φ⟩ : Nonempty (F →+* ℂ) := inferInstance
  let := φ.toAlgebra
  let ι : AlgebraicClosure F →+* ℂ := (IsAlgClosed.lift : AlgebraicClosure F →ₐ[F] ℂ).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have h0 : ι (algebraMap F _ (1728 * W.Δ)) = 0 := by
      rw [W.c_relation, map_sub, map_sub, map_pow, map_pow, map_pow, map_pow, h, sub_self]
    have h1 : (1728 : F) * W.Δ = 0 := (map_eq_zero _).1 ((map_eq_zero ι).1 h0)
    exact hΔ ((mul_eq_zero.1 h1).resolve_left (by norm_num))
  obtain ⟨τ, μ, -, h_le_hyp_6656, -⟩ := core_arithmetic_eq_lem_14074 _ _ hc
  obtain ⟨e, ζ, he, hζ, hσ⟩ := AbelianHeightsTwistNs.zmod_exists_of_prime_lem_4 core_arithmetic_eq_lem_8580 core_arithmetic_eq_lem_9358
    h_step_hyp_29934 h_step_hyp_6928 F W p ι τ μ hΔ hp h_le_hyp_6656
  refine ⟨e, ζ, he, IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective, hσ⟩
  rw [hζ]
  exact AbelianHeightsTwistNs.zmod_prop_of_prime_lem_32

end Corollaries
