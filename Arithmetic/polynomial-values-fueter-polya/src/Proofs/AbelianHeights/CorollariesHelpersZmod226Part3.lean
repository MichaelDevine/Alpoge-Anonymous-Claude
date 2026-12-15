module
public import Proofs.AbelianHeights.CorollariesMatrixNeZeroPart3
import Proofs.AbelianHeights.CorollariesAbelianHeights182
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.Valuation.Integral

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

@[instance_reducible]
private noncomputable def zmodDef_226 (p : ℕ) : MulAction SL(2, ℤ) (Fin 2 → ZMod p) where
  smul g b := (g.1.map ((↑) : ℤ → ZMod p)).mulVec b
  one_smul b := by
    show ((1 : SL(2, ℤ)).1.map ((↑) : ℤ → ZMod p)).mulVec b = b
    simp
  mul_smul g h b := by
    show ((g * h).1.map ((↑) : ℤ → ZMod p)).mulVec b =
      (g.1.map ((↑) : ℤ → ZMod p)).mulVec ((h.1.map ((↑) : ℤ → ZMod p)).mulVec b)
    rw [Matrix.mulVec_mulVec, Matrix.SpecialLinearGroup.coe_mul]
    exact congrArg (· *ᵥ b) (Matrix.map_mul (f := Int.castRingHom (ZMod p)))

private lemma abelian_heights_ne_zero_of_matrix_lem_4 {p : ℕ} (g : SL(2, ℤ)) {b : Fin 2 → ZMod p} (hb : b ≠ 0) :
    (g.1.map ((↑) : ℤ → ZMod p)).mulVec b ≠ 0 := by
  intro h
  have diff_det_eq_of_matrix_lem_6 : (g.1.map ((↑) : ℤ → ZMod p)).det = 1 := by
    rw [show g.1.map ((↑) : ℤ → ZMod p) = (Int.castRingHom (ZMod p)).mapMatrix g.1 from rfl,
      ← RingHom.map_det, Matrix.SpecialLinearGroup.det_coe, map_one]
  apply hb
  have := congrArg (Matrix.mulVec (g.1.map ((↑) : ℤ → ZMod p)).adjugate) h
  rwa [Matrix.mulVec_mulVec, Matrix.adjugate_mul, diff_det_eq_of_matrix_lem_6, one_smul, Matrix.one_mulVec,
    Matrix.mulVec_zero] at this

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private lemma ideal_val_eq_of_prime_spectrum_lem_2 {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)}
    (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (x : F) :
    w.valuation L (algebraMap F L x) = v.valuation F x ^ v.asIdeal.ramificationIdx' w.asIdeal := by
  have : w.asIdeal.LiesOver v.asIdeal := ⟨hwv.symm⟩
  exact (HeightOneSpectrum.valuation_liesOver L v w x).symm

private lemma val_iff_of_prime_spectrum_lem_34 {v : HeightOneSpectrum (𝓞 F)} (x : F) :
    0 ≤ valPrimeSpectrumDef_6 v x ↔ v.valuation F x ≤ 1 := by
  unfold valPrimeSpectrumDef_6
  by_cases hx : v.valuation F x = 0
  · simp [hx]
  · rw [neg_nonneg, WithZero.log_le_iff_le_exp hx, WithZero.exp_zero]

private lemma val_eq_of_prime_spectrum_lem_70 {v : HeightOneSpectrum (𝓞 F)} {p : ℕ} (hp : p ≠ 0)
    (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0) : v.valuation F (12 * p : F) = 1 := by
  have core_arithmetic_eq_lem_23628 : v.valuation F (6 * p : F) = 1 := by
    have coeff_ne_zero_of_val_lem : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold valPrimeSpectrumDef_6 at h_le_hyp_9886
    rw [← WithZero.exp_log coeff_ne_zero_of_val_lem, neg_eq_zero.1 h_le_hyp_9886, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have h2 : v.valuation F (2 : F) ≤ 1 := by simpa using hn 2
  have h3 : v.valuation F (3 * p : F) ≤ 1 := by simpa using hn (3 * p)
  have h2' : v.valuation F (2 : F) = 1 := by
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h3
    rw [← map_mul, show (2 : F) * (3 * p) = 6 * p by ring, core_arithmetic_eq_lem_23628] at this
    exact lt_irrefl _ this
  rw [show (12 * p : F) = 2 * (6 * p) by ring, map_mul, h2', core_arithmetic_eq_lem_23628, one_mul]

private lemma mvpoly_poly_sum_mem_lem_16 {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset (Equiv.Perm ι))
    (f : ι → ℍ → ℂ) (τ : ℍ) (a : ι) (g : Option ι → Polynomial ℂ) (hg0 : g none = Polynomial.X)
    (hg1 : ∀ b, g (some b) = if b = a then 1 else 0) :
    MvPolynomial.eval₂Hom Polynomial.C g (∏ e ∈ S, (MvPolynomial.X none -
      ∑ b, MvPolynomial.X (some b) * MvPolynomial.C (f (e b) τ))) =
    ∏ e ∈ S, (Polynomial.X - Polynomial.C (f (e a) τ)) := by
  rw [map_prod]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [map_sub, map_sum, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval₂Hom_C, hg0,
    hg1, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

end Helpers

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem abelian_heights_prop_of_prime_spectrum_prime_lem_6
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (val_fld_4384 : IsPrimeZmodEqPred12) (h_step_hyp_20798 : IsPrimeZmodExistsPred22)
    (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    (hj : 0 ≤ valPrimeSpectrumDef_6 v (jInv W)) (k : Fin 3) {a : Fin 2 → ZMod p} (ha : a ≠ 0) :
    w.valuation L (zmodDef_116 P.e k a) ≤ 1 := by
  have hp0 : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hw : ∀ x : F, v.valuation F x ≤ 1 → w.valuation L (algebraMap F L x) ≤ 1 := fun x hx => by
    rw [ideal_val_eq_of_prime_spectrum_lem_2 hwv]
    exact pow_le_one' hx _
  set T := (w.valuation L).integer
  have h_val_eq_hyp : (w.valuation L).Integers T := Valuation.integer.integers _
  have hinj : Function.Injective ι := ι.injective
  set R : Subring ℂ := T.map ι
  have h_step_hyp_11562 : matrixZmodPrimeDef p ≤ R := by
    rw [matrixZmodPrimeDef, Subring.closure_le, Set.singleton_subset_iff]
    have hprim : IsPrimitiveRoot (ι ζ) p := hζ.map_of_injective hinj
    have deriv_coeff_nat_deg_le_lem_6 : ((ZMod.stdAddChar (1 : ZMod p) : ℂ)) ^ p = 1 := by
      rw [← AddChar.map_nsmul_eq_pow]
      simp
    obtain ⟨i, -, hi⟩ := hprim.eq_pow_of_pow_eq_one deriv_coeff_nat_deg_le_lem_6
    refine ⟨ζ ^ i, ?_, by rw [map_pow, hi]⟩
    have h_step_hyp_31648 : IsIntegral T ζ := ⟨Polynomial.X ^ p - Polynomial.C 1,
      Polynomial.monic_X_pow_sub_C 1 hp0, by simp [hζ.pow_eq_one]⟩
    exact Subring.pow_mem _ (h_val_eq_hyp.mem_of_integral h_step_hyp_31648) i
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have h_step_hyp_55418 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  have h_step_hyp_38926 : discrMatrixDef P.τ = ι (algebraMap F L (jInv W)) := by
    rw [abelian_heights_eq_lem_1470 matrix_eq_zero_lem_168 _ h_step_hyp_55418 Λ hΛ P.τ hτ]
    simp [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]
  have h_lt_hyp_1456 : discrMatrixDef P.τ ∈ R := h_step_hyp_38926 ▸ ⟨_, hw _ ((val_iff_of_prime_spectrum_lem_34 _).1 hj), rfl⟩
  let _ := zmodDef_226 p
  set Ξ : (Fin 2 → ZMod p) → ℍ → ℂ :=
    fun b τ => if b = 0 then 0 else (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p b τ
  have matrix_linear_eq_lem_5150 : ∀ b, ∃ β : ℕ → ℂ, (∀ n, β n ∈ matrixZmodPrimeDef p) ∧ PolynomialRingsNs2194 p p (Ξ b) β := by
    intro b
    by_cases hb : b = 0
    · have h0 : Ξ b = fun _ => 0 := funext fun τ => by simp [Ξ, hb]
      refine ⟨0, fun _ => zero_mem _, ?_⟩
      rw [h0]
      exact ⟨mdifferentiable_const, fun τ => by simp [hasSum_zero]⟩
    · obtain ⟨β, hβ, hE⟩ := h_le_hyp_7008 k p b hb
      have h1 : Ξ b = fun τ => (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p b τ :=
        funext fun τ => by simp [Ξ, hb]
      exact ⟨β, hβ, h1 ▸ hE⟩
  have hinv : ∀ (g : SL(2, ℤ)) b τ, Ξ (g • b) (g • τ) = Ξ b τ := by
    intro g b τ
    change Ξ ((g.1.map ((↑) : ℤ → ZMod p)).mulVec b) (g • τ) = Ξ b τ
    by_cases hb : b = 0
    · simp [Ξ, hb]
    · simp only [Ξ, hb, abelian_heights_ne_zero_of_matrix_lem_4 g hb, ↓reduceIte]
      rw [h_mem_hyp_660 k p g b τ]
  obtain ⟨H, hH⟩ := h_step_hyp_22306 (matrixZmodPrimeDef p) (Fin 2 → ZMod p) p p Ξ
    (Fact.out : p.Prime).pos matrix_linear_eq_lem_5150 hinv
  let ψ : Polynomial (matrixZmodPrimeDef p) →+* R :=
    Polynomial.eval₂RingHom (Subring.inclusion h_step_hyp_11562) ⟨discrMatrixDef P.τ, h_lt_hyp_1456⟩
  have hψ : R.subtype.comp ψ = Polynomial.eval₂RingHom (matrixZmodPrimeDef p).subtype (discrMatrixDef P.τ) := by
    refine Polynomial.ringHom_ext (fun c => ?_) ?_ <;> simp [ψ]
  let matrixDef_32 : Option (Fin 2 → ZMod p) → Polynomial R :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let polynomialRingsDef_228 : Option (Fin 2 → ZMod p) → Polynomial ℂ :=
    fun o => o.elim Polynomial.X fun b => if b = a then 1 else 0
  let Q : Polynomial R := MvPolynomial.eval₂Hom Polynomial.C matrixDef_32 (MvPolynomial.map ψ H)
  have key : ∀ Hc : MvPolynomial (Option (Fin 2 → ZMod p)) R,
      (MvPolynomial.eval₂Hom Polynomial.C matrixDef_32 Hc).map R.subtype =
        MvPolynomial.eval₂Hom Polynomial.C polynomialRingsDef_228 (MvPolynomial.map R.subtype Hc) := by
    intro Hc
    induction Hc using MvPolynomial.induction_on with
    | C c => simp
    | add f g hf hg => simp only [map_add, Polynomial.map_add, hf, hg]
    | mul_X f o hf =>
      simp only [map_mul, Polynomial.map_mul, hf, MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
      congr 1
      cases o with
      | none => simp [matrixDef_32, polynomialRingsDef_228]
      | some b => by_cases h : b = a <;> simp [matrixDef_32, polynomialRingsDef_228, h]
  have hQ := congrArg (MvPolynomial.eval₂Hom Polynomial.C polynomialRingsDef_228) (hH P.τ)
  rw [← hψ, ← MvPolynomial.map_map, ← key,
    mvpoly_poly_sum_mem_lem_16 _ _ _ a polynomialRingsDef_228 rfl fun b => rfl] at hQ
  have h_step_hyp_18768 : (Q.map R.subtype).Monic := by
    rw [← hQ]
    exact Polynomial.monic_prod_of_monic _ _ fun e _ => Polynomial.monic_X_sub_C _
  have h_eq_hyp_5318 : Q.Monic := Polynomial.monic_of_injective Subtype.val_injective h_step_hyp_18768
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : (Q.map R.subtype).eval (Ξ a P.τ) = 0 := by
    rw [← hQ, Polynomial.eval_prod]
    refine Finset.prod_eq_zero (i := Equiv.refl _) ?_ (by simp)
    refine Finset.mem_filter.2 ⟨?_, 1, fun b => one_smul _ b⟩
    convert Finset.mem_univ (Equiv.refl (Fin 2 → ZMod p))
  let eT : T ≃+* R := T.equivMapOfInjective ι hinj
  let IsCoreArithmeticIffPred24 : Polynomial T := Q.map (eT.symm : R →+* T)
  set y : L := (abelianHeightsDef_274 k p : L) * zmodDef_116 P.e k a with hy
  have h_step_hyp_61502 : ι y = Ξ a P.τ := by
    simp only [y, map_mul, map_natCast, abelian_heights_eq_of_prime_zmod_lem_20 hΔ P k ha, Ξ, ha, ↓reduceIte]
  have hint : IsIntegral T y := by
    refine ⟨IsCoreArithmeticIffPred24, h_eq_hyp_5318.map _, hinj ?_⟩
    rw [Polynomial.hom_eval₂, map_zero, h_step_hyp_61502, Polynomial.eval₂_map, ← witt_subspace_prop_of_mvpoly_poly_lem_138, Polynomial.eval_map]
    congr 1
    ext x
    change ι ((eT.symm x : T) : L) = (x : ℂ)
    rw [← Subring.coe_equivMapOfInjective_apply T ι hinj, RingEquiv.apply_symm_apply]
  have hy1 : w.valuation L y ≤ 1 := h_val_eq_hyp.mem_of_integral hint
  have h12 : w.valuation L (abelianHeightsDef_274 k p : L) = 1 := by
    have h : (abelianHeightsDef_274 k p : L) = algebraMap F L ((12 * p : F) ^ (k.val + 1)) := by
      simp [abelianHeightsDef_274, map_ofNat]
    rw [h, ideal_val_eq_of_prime_spectrum_lem_2 hwv, map_pow, val_eq_of_prime_spectrum_lem_70 hp0 h_le_hyp_9886, one_pow, one_pow]
  rwa [hy, map_mul, h12, one_mul] at hy1

end Corollaries
