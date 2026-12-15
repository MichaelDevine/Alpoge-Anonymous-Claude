module
public import Proofs.AbelianHeights.CorollariesAbelianHeightsNs90Part2
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
public import Proofs.ArtinGalois.CorollariesAbelianHeightsEq
import Proofs.AbelianHeights.CorollariesAbelianHeights182

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Helpers

private lemma zmod_prop_of_prime_lem_6 (p : ℕ) [Fact p.Prime] :
    IsPrimitiveRoot (ZMod.stdAddChar (1 : ZMod p) : ℂ) p := by
  have deriv_coeff_nat_deg_le_lem_6 : ∀ l : ℕ, (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ l = ZMod.stdAddChar (l : ZMod p) := by
    intro l
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one]
  refine IsPrimitiveRoot.iff_def _ _ |>.2 ⟨?_, fun l hl => ?_⟩
  · rw [deriv_coeff_nat_deg_le_lem_6, ZMod.natCast_self, AddChar.map_zero_eq_one]
  · rw [deriv_coeff_nat_deg_le_lem_6, ← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := p))] at hl
    exact (ZMod.natCast_eq_zero_iff l p).1 (ZMod.injective_stdAddChar hl)

private lemma abelian_heights_eq_zero_lem_94 {Ω : Type} [Field Ω]
    (ν : AddValuation Ω (WithTop ℝ)) {p : ℕ} (hp : 0 < p) {ω : Ω} (hω : ω ^ p = 1) : ν ω = 0 := by
  have h_step_hyp_2520 : ω ≠ 0 := by
    rintro rfl
    rw [zero_pow hp.ne'] at hω
    exact zero_ne_one hω
  obtain ⟨c, hc⟩ := WithTop.ne_top_iff_exists.1 ((AddValuation.ne_top_iff ν).2 h_step_hyp_2520)
  have h := congrArg ν hω
  rw [AddValuation.map_pow, AddValuation.map_one, ← hc, ← WithTop.coe_nsmul] at h
  have h' : (p : ℝ) * c = 0 := by
    rw [← nsmul_eq_mul]
    exact_mod_cast h
  rw [← hc, (mul_eq_zero.1 h').resolve_left (by exact_mod_cast hp.ne'), WithTop.coe_zero]

private lemma abelian_heights_eq_lem_1620 {Ω : Type} [Field Ω] (ν : AddValuation Ω (WithTop ℝ))
    {p : ℕ} (hν : ν (p : Ω) = 0) {η : Ω} (hη : η ^ p = 1) (h : 0 < ν (η - 1)) : η = 1 := by
  by_contra coeff_ne_zero_of_val_lem
  have hsum : ∑ i ∈ Finset.range p, η ^ i = 0 := by
    have := geom_sum_mul η p
    rw [hη, sub_self] at this
    exact (mul_eq_zero.1 this).resolve_right (sub_ne_zero.2 coeff_ne_zero_of_val_lem)
  have h_lt_hyp_1032 : (0 : WithTop ℝ) ≤ ν η := by
    have := AddValuation.map_add ν (η - 1) 1
    rw [sub_add_cancel, AddValuation.map_one] at this
    exact le_trans (le_min h.le le_rfl) this
  have h_abs_hyp_36 : ∀ i ∈ Finset.range p, ν (η - 1) ≤ ν (η ^ i - 1) := by
    intro i _
    rw [← geom_sum_mul η i, AddValuation.map_mul]
    have : (0 : WithTop ℝ) ≤ ν (∑ j ∈ Finset.range i, η ^ j) :=
      AddValuation.map_le_sum ν fun j _ => by
        rw [AddValuation.map_pow]
        exact nsmul_nonneg h_lt_hyp_1032 j
    exact le_add_of_nonneg_left this
  have h_le_hyp_7034 : ∑ i ∈ Finset.range p, (η ^ i - 1) = -(p : Ω) := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one,
      zero_sub]
  have hle := AddValuation.map_le_sum ν h_abs_hyp_36
  rw [h_le_hyp_7034, AddValuation.map_neg, hν] at hle
  exact absurd (lt_of_lt_of_le h hle) (lt_irrefl _)

private lemma zmod_eq_lem_650 (p : ℕ) [NeZero p] (m : ℕ) (τ : ℍ) :
    Function.Periodic.qParam p ((ModularGroup.T ^ (m : ℤ) • τ : ℍ) : ℂ) =
      (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ m * Function.Periodic.qParam p τ := by
  rw [ModularGroup.coe_T_zpow_smul_eq, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one,
    ZMod.stdAddChar_apply, ZMod.toCircle_natCast, Function.Periodic.qParam,
    Function.Periodic.qParam, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma zmod_eq_lem_458 {p : ℕ} [NeZero p] {f f' : ℍ → ℂ} {β γ : ℕ → ℂ} (m : ℕ)
    (hf : PolynomialRingsNs2194 p p f β) (hf' : PolynomialRingsNs2194 p p f' γ)
    (he : ∀ τ, f' τ = f (ModularGroup.T ^ (m : ℤ) • τ)) :
    PolynomialRingsNs2194 p p f' (fun n => β n * (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (m * n)) := by
  refine ⟨hf'.1, fun τ => ?_⟩
  have h := hf.2 (ModularGroup.T ^ (m : ℤ) • τ)
  rw [zmod_eq_lem_650, ← he] at h
  have hp1 : (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ p = 1 := by
    rw [← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  convert h using 1
  · funext n
    beta_reduce
    rw [mul_pow, pow_mul]
    ring
  · rw [mul_pow, ← pow_mul, mul_comm m p, pow_mul, hp1, one_pow, one_mul]

private lemma zmod_eq_lem_918 {p : ℕ} (A B : SL(2, ℤ)) :
    (A * B).1.map ((↑) : ℤ → ZMod p) = A.1.map (↑) * B.1.map (↑) :=
  (Int.castRingHom (ZMod p)).mapMatrix.map_mul A.1 B.1

end Helpers

section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L]

private lemma abelian_heights_prop_lem_450 {W : WeierstrassCurve F} (σ : L ≃ₐ[F] L)
    (P : (W.baseChange L).toAffine.Point) :
    (WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L) P).xRep 0 = σ (P.xRep 0) := by
  rcases P with _ | ⟨x, y, h⟩
  · simp [WeierstrassCurve.Affine.Point.map, WeierstrassCurve.Affine.Point.xRep]
  · simp [WeierstrassCurve.Affine.Point.map_some]

private lemma abelian_heights_eq_of_matrix_zmod_lem_8 {W : WeierstrassCurve F} {p : ℕ}
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} {σ : L ≃ₐ[F] L}
    {M : Matrix (Fin 2) (Fin 2) (ZMod p)} (hM : AbelianHeightsOrderNs e σ M) (k : Fin 3)
    (a : Fin 2 → ZMod p) : σ (zmodDef_116 e k a) = zmodDef_116 e k (M *ᵥ a) := by
  have hx : σ ((e a).xRep 0) = (e (M *ᵥ a)).xRep 0 := by
    rw [← hM a, abelian_heights_prop_lem_450]
  fin_cases k <;>
    simp [zmodDef_116, map_div₀, map_mul, map_add, map_pow, AlgEquiv.commutes, hx, map_ofNat]

private lemma abelian_heights_eq_of_prime_lem_20 (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ}
    [Fact p.Prime] {ι : L →+* ℂ} {ζ : L} (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) :
    discrMatrixDef P.τ = ι (algebraMap F L (jInv W)) := by
  obtain ⟨Λ, hΛ, hτ, -⟩ := P.lattice
  have h_step_hyp_55418 : (W.map (ι.comp (algebraMap F L))).Δ ≠ 0 := by
    rw [WeierstrassCurve.map_Δ]
    exact (map_ne_zero _).2 hΔ
  rw [abelian_heights_eq_lem_1470 matrix_eq_zero_lem_168 _ h_step_hyp_55418 Λ hΛ P.τ hτ]
  simp [jInv, WeierstrassCurve.map_c₄, WeierstrassCurve.map_Δ]

end Torsion

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

omit [FiniteDimensional F L] [IsGalois F L] in
private lemma abelian_heights_eq_zero_of_prime_spectrum_lem_10 {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) {p : ℕ} (hp : p ≠ 0)
    (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valPrimeSpectrumDef_6 w y : ℝ) : WithTop ℝ)) :
    ν (p : Ω) = 0 := by
  have core_arithmetic_eq_lem_23628 : v.valuation F (6 * p : F) = 1 := by
    have coeff_ne_zero_of_val_lem : v.valuation F (6 * p : F) ≠ 0 := by
      rw [Valuation.ne_zero_iff]
      exact mul_ne_zero (by norm_num) (Nat.cast_ne_zero.2 hp)
    unfold valPrimeSpectrumDef_6 at h_le_hyp_9886
    rw [← WithZero.exp_log coeff_ne_zero_of_val_lem, neg_eq_zero.1 h_le_hyp_9886, WithZero.exp_zero]
  have hn : ∀ n : ℕ, v.valuation F (n : F) ≤ 1 := fun n => by
    exact_mod_cast v.valuation_le_one (K := F) (n : 𝓞 F)
  have h_ne_zero_hyp_922 : v.valuation F (6 : F) ≤ 1 := by simpa using hn 6
  have h_step_hyp_45388 : v.valuation F (p : F) = 1 := by
    refine le_antisymm (hn p) (not_lt.1 fun hlt => ?_)
    have := mul_lt_one_of_lt_of_le hlt h_ne_zero_hyp_922
    rw [← map_mul, show (p : F) * 6 = 6 * p by ring, core_arithmetic_eq_lem_23628] at this
    exact lt_irrefl _ this
  have h_step_hyp_62778 : valPrimeSpectrumDef_6 v (p : F) = 0 := by
    unfold valPrimeSpectrumDef_6
    rw [h_step_hyp_45388, WithZero.log_one, neg_zero]
  have h_step_hyp_37850 : valPrimeSpectrumDef_6 w (p : L) = 0 := by
    have := abelian_heights_eq_of_prime_spectrum_lem_44 hwv (p : F)
    rwa [map_natCast, h_step_hyp_62778, mul_zero] at this
  have := hν (p : L) (Nat.cast_ne_zero.2 hp)
  rwa [map_natCast, h_step_hyp_37850, Int.cast_zero, WithTop.coe_zero] at this


theorem abelian_heights_prop_of_prime_lem_40
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_eq_hyp_5290 : IsPrimeZmodNeZeroPred2) (val_fld_4384 : IsPrimeZmodEqPred12)
    (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10)
    (h_mem_hyp_1868 : IsAnalyticOrderEqZeroPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_subset_hyp_124 : MvpolyPolyCoeffStruct14) (h_step_hyp_9322 : PolyIdealHasSumStruct2)
    (h_lt_hyp_898 : PolyIdealHasSumStruct) (h_le_hyp_5894 : MvpolyPolyIdealStruct30)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ}
    {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v)
    (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0) (core_arithmetic_eq_lem_15176 : 0 < -valPrimeSpectrumDef_6 v (jInv W) ∧ -valPrimeSpectrumDef_6 v (jInv W) < p)
    (σ : L ≃ₐ[F] L) (hσ : IsInertiaAt w σ) (M : Matrix (Fin 2) (Fin 2) (ZMod p))
    (hM : AbelianHeightsOrderNs P.e σ M) {Ω : Type} [Field Ω] [Algebra L Ω]
    (ν : AddValuation Ω (WithTop ℝ))
    (hν : ∀ y : L, y ≠ 0 → ν (algebraMap L Ω y) = ((valPrimeSpectrumDef_6 w y : ℝ) : WithTop ℝ))
    (σ' : Ω ≃+* Ω) (hσ' : ∀ y : L, σ' (algebraMap L Ω y) = algebraMap L Ω (σ y))
    (h_step_hyp_19764 : ∀ z, ν (σ' z) = ν z) (κ : matrixZmodPrimeDef p →+* L) (hκ : ∀ z, ι (κ z) = z) :
    ∃ Λ : ℝ, ∀ (q : F) (x : Ω) (g : SL(2, ℤ)), valPrimeSpectrumDef_6 v q = -valPrimeSpectrumDef_6 v (jInv W) →
      x ^ p = algebraMap L Ω (algebraMap F L q) → AbelianHeightsNs90 P.e ν κ x g Λ →
      ∃ ε r : ZMod p, (ε = 1 ∨ ε = -1) ∧
        σ' x = algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩) ^
          (-r).val * x ∧
        M = ε • ((g.1.map ((↑) : ℤ → ZMod p))⁻¹ * !![1, r; 0, 1] * g.1.map ((↑) : ℤ → ZMod p)) := by
  have hpP : p.Prime := Fact.out
  have hp0 : 0 < p := hpP.pos
  obtain ⟨matrixLinearDef_936, hg0⟩ : ∃ matrixLinearDef_936 : matrixZmodPrimeDef p,
      matrixLinearDef_936 = ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ), Subring.subset_closure rfl⟩ := ⟨_, rfl⟩
  obtain ⟨h_step_hyp_2214, h_mem_hyp_3942⟩ : ∃ z : L, z = κ matrixLinearDef_936 := ⟨_, rfl⟩
  have h_step_hyp_11978 : IsPrimitiveRoot h_step_hyp_2214 p :=
    IsPrimitiveRoot.of_map_of_injective (f := ι)
      (by rw [h_mem_hyp_3942, hκ, hg0]; exact zmod_prop_of_prime_lem_6 p) ι.injective
  have hω : IsPrimitiveRoot (algebraMap L Ω h_step_hyp_2214) p :=
    h_step_hyp_11978.map_of_injective (algebraMap L Ω).injective
  have h_step_hyp_2520 : algebraMap L Ω h_step_hyp_2214 ≠ 0 := hω.ne_zero hpP.ne_zero
  have h_le_hyp_846 : ν (p : Ω) = 0 := abelian_heights_eq_zero_of_prime_spectrum_lem_10 hwv hpP.ne_zero h_le_hyp_9886 ν hν
  have h_step_hyp_28446 : σ h_step_hyp_2214 = h_step_hyp_2214 := by
    have hle : w.valuation L h_step_hyp_2214 ≤ 1 := by
      by_contra h
      push Not at h
      have h2 : w.valuation L h_step_hyp_2214 ^ p = 1 := by rw [← map_pow, h_step_hyp_11978.pow_eq_one, map_one]
      exact (one_lt_pow₀ h hpP.ne_zero).ne' h2
    by_contra coeff_ne_zero_of_val_lem
    have core_arithmetic_exists_lem_828 : σ h_step_hyp_2214 - h_step_hyp_2214 ≠ 0 := sub_ne_zero.2 coeff_ne_zero_of_val_lem
    have hpos : 0 < ν (algebraMap L Ω (σ h_step_hyp_2214 - h_step_hyp_2214)) := by
      have abs_sum_le_lem_246 : w.valuation L (σ h_step_hyp_2214 - h_step_hyp_2214) ≠ 0 := (Valuation.ne_zero_iff _).2 core_arithmetic_exists_lem_828
      have hl : WithZero.log (w.valuation L (σ h_step_hyp_2214 - h_step_hyp_2214)) < 0 := by
        rw [WithZero.log_lt_iff_lt_exp abs_sum_le_lem_246, WithZero.exp_zero]
        exact hσ h_step_hyp_2214 hle
      have ho : (0 : ℝ) < (valPrimeSpectrumDef_6 w (σ h_step_hyp_2214 - h_step_hyp_2214) : ℝ) := by
        unfold valPrimeSpectrumDef_6
        exact_mod_cast (by omega : (0 : ℤ) < -WithZero.log (w.valuation L (σ h_step_hyp_2214 - h_step_hyp_2214)))
      rw [hν _ core_arithmetic_exists_lem_828]
      exact WithTop.coe_pos.2 ho
    have h_le_hyp_3124 : (σ h_step_hyp_2214) ^ p = 1 := by rw [← map_pow, h_step_hyp_11978.pow_eq_one, map_one]
    have hη : algebraMap L Ω (σ h_step_hyp_2214) * (algebraMap L Ω h_step_hyp_2214)⁻¹ = 1 := by
      refine abelian_heights_eq_lem_1620 ν h_le_hyp_846 ?_ ?_
      · rw [mul_pow, ← map_pow, h_le_hyp_3124, map_one, inv_pow, hω.pow_eq_one, inv_one, mul_one]
      · have e : algebraMap L Ω (σ h_step_hyp_2214) * (algebraMap L Ω h_step_hyp_2214)⁻¹ - 1 =
            algebraMap L Ω (σ h_step_hyp_2214 - h_step_hyp_2214) * (algebraMap L Ω h_step_hyp_2214)⁻¹ := by
          rw [map_sub, sub_mul, mul_inv_cancel₀ h_step_hyp_2520]
        rw [e, AddValuation.map_mul, AddValuation.map_inv,
          abelian_heights_eq_zero_lem_94 ν hp0 hω.pow_eq_one, neg_zero, add_zero]
        exact hpos
    rw [mul_inv_eq_one₀ h_step_hyp_2520] at hη
    exact coeff_ne_zero_of_val_lem ((algebraMap L Ω).injective hη)
  have h_step_hyp_46118 : ∀ z, σ (κ z) = κ z := by
    rintro ⟨z, hz⟩
    induction hz using Subring.closure_induction with
    | mem y hy =>
      rw [Set.mem_singleton_iff] at hy
      subst hy
      rw [h_mem_hyp_3942, hg0] at h_step_hyp_28446
      exact h_step_hyp_28446
    | zero =>
      have h : (⟨0, Subring.zero_mem _⟩ : matrixZmodPrimeDef p) = 0 := rfl
      rw [h, map_zero, map_zero]
    | one =>
      have h : (⟨1, Subring.one_mem _⟩ : matrixZmodPrimeDef p) = 1 := rfl
      rw [h, map_one, map_one]
    | add y y' hy hy' ih ih' =>
      have h : (⟨y + y', Subring.add_mem _ hy hy'⟩ : matrixZmodPrimeDef p) = ⟨y, hy⟩ + ⟨y', hy'⟩ := rfl
      rw [h, map_add, map_add, ih, ih']
    | neg y hy ih =>
      have h : (⟨-y, Subring.neg_mem _ hy⟩ : matrixZmodPrimeDef p) = -⟨y, hy⟩ := rfl
      rw [h, map_neg, map_neg, ih]
    | mul y y' hy hy' ih ih' =>
      have h : (⟨y * y', Subring.mul_mem _ hy hy'⟩ : matrixZmodPrimeDef p) = ⟨y, hy⟩ * ⟨y', hy'⟩ := rfl
      rw [h, map_mul, map_mul, ih, ih']
  have h_lt_hyp_1466 : jInv W ≠ 0 := by
    intro h
    have h1 := core_arithmetic_eq_lem_15176.1
    rw [h] at h1
    simp [valPrimeSpectrumDef_6] at h1
  have h_ne_hyp_418 : jInv W ≠ 1728 := by
    intro h
    have h1 := core_arithmetic_eq_lem_15176.1
    rw [h] at h1
    have hle : v.valuation F (1728 : F) ≤ 1 := by
      exact_mod_cast v.valuation_le_one (K := F) ((1728 : ℕ) : 𝓞 F)
    have coeff_ne_zero_of_val_lem : v.valuation F (1728 : F) ≠ 0 := (Valuation.ne_zero_iff _).2 (by norm_num)
    have hl : WithZero.log (v.valuation F (1728 : F)) ≤ 0 := by
      rwa [WithZero.log_le_iff_le_exp coeff_ne_zero_of_val_lem, WithZero.exp_zero]
    unfold valPrimeSpectrumDef_6 at h1
    omega
  have h_step_hyp_38926 := abelian_heights_eq_of_prime_lem_20 matrix_eq_zero_lem_168 hΔ P
  have hj0 : discrMatrixDef P.τ ≠ 0 := by
    rw [h_step_hyp_38926]
    intro h
    exact h_lt_hyp_1466 ((map_eq_zero _).1 ((map_eq_zero _).1 h))
  have h_eq_hyp_5364 : discrMatrixDef P.τ ≠ 1728 := by
    rw [h_step_hyp_38926]
    intro h
    apply h_ne_hyp_418
    apply (ι.comp (algebraMap F L)).injective
    simp only [RingHom.comp_apply, map_ofNat]
    exact h
  have hL := matrix_eq_zero_lem_168 P.τ
  have hD0 : abelianHeightsDef_74 P.τ ≠ 0 := by
    intro h
    apply hj0
    rw [← hL, zmodDef_170, h, div_zero]
  have h_ne_zero_hyp_1670 : abelianHeightsDef_246 P.τ ≠ 0 := by
    intro h
    apply hj0
    rw [← hL, zmodDef_170, h]
    simp
  have h_ne_zero_hyp_2024 : abelianHeightsDef_328 P.τ ≠ 0 := by
    intro h
    apply h_eq_hyp_5364
    have e : abelianHeightsDef_74 P.τ = abelianHeightsDef_246 P.τ ^ 3 / 1728 := by
      rw [abelianHeightsDef_74, h]
      ring
    rw [← hL, zmodDef_170, e, div_div_eq_mul_div, mul_div_cancel_left₀ _ (pow_ne_zero 3 h_ne_zero_hyp_1670)]
  have hX : ∀ b b', absZmodDef_24 0 p b P.τ = absZmodDef_24 0 p b' P.τ →
      zmodZmodDef_50 p b P.τ = zmodZmodDef_50 p b' P.τ := by
    intro b b' h
    simp only [absZmodDef_24] at h
    have hc : abelianHeightsDef_246 P.τ * abelianHeightsDef_328 P.τ / abelianHeightsDef_74 P.τ ≠ 0 :=
      div_ne_zero (mul_ne_zero h_ne_zero_hyp_1670 h_ne_zero_hyp_2024) hD0
    refine mul_left_cancel₀ hc ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact h
  have h_step_hyp_6248 : (abelianHeightsDef_274 0 p : L) ≠ 0 := Nat.cast_ne_zero.2 (by unfold abelianHeightsDef_274; positivity)
  obtain ⟨V, hV⟩ : ∃ V : (Fin 2 → ZMod p) → L,
      V = fun b => (abelianHeightsDef_274 0 p : L) * zmodDef_116 P.e 0 b := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ := (Set.finite_range
    (fun b : (Fin 2 → ZMod p) × (Fin 2 → ZMod p) => valPrimeSpectrumDef_6 w (V b.1 - V b.2))).bddAbove
  have h_eq_hyp_8844 : ∀ b b', valPrimeSpectrumDef_6 w (V b - V b') ≤ B := fun b b' => hB ⟨(b, b'), rfl⟩
  refine ⟨(B : ℝ) + ((primeSpectrumIdealPrimeSpectrumDef (F := F) w * (-valPrimeSpectrumDef_6 v (jInv W)) : ℤ) : ℝ) + 1, ?_⟩
  intro q x g hq hxp hm
  have polynomial_rings_eq_lem_1442 : q ≠ 0 := by
    rintro rfl
    have h1 := core_arithmetic_eq_lem_15176.1
    rw [← hq] at h1
    simp [valPrimeSpectrumDef_6] at h1
  have h_ne_zero_hyp_30 : algebraMap F L q ≠ 0 := (map_ne_zero _).2 polynomial_rings_eq_lem_1442
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_pow hp0.ne'] at hxp
    exact h_ne_zero_hyp_30 ((algebraMap L Ω).injective (by rw [← hxp, map_zero]))
  have h_le_hyp_538 : ν (x ^ p) = ((valPrimeSpectrumDef_6 w (algebraMap F L q) : ℝ) : WithTop ℝ) := by
    rw [hxp, hν _ h_ne_zero_hyp_30]
  have h_eq_hyp_4922 : valPrimeSpectrumDef_6 w (algebraMap F L q) = primeSpectrumIdealPrimeSpectrumDef (F := F) w * (-valPrimeSpectrumDef_6 v (jInv W)) := by
    rw [abelian_heights_eq_of_prime_spectrum_lem_44 hwv, hq]
  have h_eq_hyp_8684 : (σ' x / x) ^ p = 1 := by
    rw [div_pow, ← map_pow, hxp, hσ', AlgEquiv.commutes, div_self]
    exact (map_ne_zero _).2 h_ne_zero_hyp_30
  obtain ⟨i, hip, hi⟩ := hω.eq_pow_of_pow_eq_one h_eq_hyp_8684
  have h_step_hyp_32424 : σ' x = algebraMap L Ω h_step_hyp_2214 ^ i * x := by rw [hi, div_mul_cancel₀ _ hx0]
  have h_exp_le_hyp_16 : ((i : ZMod p)).val = i := ZMod.val_natCast_of_lt hip
  have h_step_hyp_8310 : g.1.map ((↑) : ℤ → ZMod p) * (g⁻¹).1.map (↑) = 1 := by
    rw [← zmod_eq_lem_918, mul_inv_cancel]
    simp
  have h_zmod_eq_hyp_20 : (g⁻¹).1.map ((↑) : ℤ → ZMod p) * g.1.map (↑) = 1 := by
    rw [← zmod_eq_lem_918, inv_mul_cancel]
    simp
  set G := g.1.map ((↑) : ℤ → ZMod p) with hG
  set ArtinGaloisNs1534 := (g⁻¹).1.map ((↑) : ℤ → ZMod p) with h_step_hyp_31806
  obtain ⟨t', ht'⟩ : ∃ t' : Matrix (Fin 2) (Fin 2) (ZMod p), t' = !![1, -(i : ZMod p); 0, 1] :=
    ⟨_, rfl⟩
  set Ti := (ModularGroup.T ^ (i : ℤ)).1.map ((↑) : ℤ → ZMod p) with hTi
  have h_tendsto_hyp_58 : Ti * t' = 1 := by
    rw [hTi, ModularGroup.coe_T_zpow, ht']
    ext a b
    fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have h_inj_hyp_232 : ∀ b, b ≠ 0 → G *ᵥ b ≠ 0 := by
    intro b hb h
    apply hb
    rw [← one_mulVec b, ← h_zmod_eq_hyp_20, ← mulVec_mulVec, h, mulVec_zero]
  have h_lt_hyp_1186 : ∀ a, a ≠ 0 → M *ᵥ a ≠ 0 := by
    intro a ha h0
    apply ha
    apply P.inj_eq_lem_460
    apply WeierstrassCurve.Affine.Point.map_injective (W' := W) (f := (σ : L →ₐ[F] L))
    rw [hM a, h0, map_zero, map_zero]
  have h_step_hyp_63322 : ∀ a, a ≠ 0 →
      M *ᵥ a = ArtinGaloisNs1534 *ᵥ (t' *ᵥ (G *ᵥ a)) ∨ M *ᵥ a = -(ArtinGaloisNs1534 *ᵥ (t' *ᵥ (G *ᵥ a))) := by
    intro a ha
    obtain ⟨a', ha'⟩ : ∃ a', a' = ArtinGaloisNs1534 *ᵥ (t' *ᵥ (G *ᵥ a)) := ⟨_, rfl⟩
    rw [← ha']
    have h_step_hyp_6448 : G *ᵥ a' = t' *ᵥ (G *ᵥ a) := by rw [ha', mulVec_mulVec, h_step_hyp_8310, one_mulVec]
    have h_le_hyp_4510 : G *ᵥ a = Ti *ᵥ (G *ᵥ a') := by rw [h_step_hyp_6448, mulVec_mulVec, h_tendsto_hyp_58, one_mulVec]
    have h_lt_hyp_2124 : a' ≠ 0 := by
      intro h0
      apply h_inj_hyp_232 a ha
      rw [h_le_hyp_4510, h0, mulVec_zero, mulVec_zero]
    obtain ⟨β, h_step_hyp_61750, hβ⟩ := h_le_hyp_7008 0 p (G *ᵥ a) (h_inj_hyp_232 a ha)
    obtain ⟨γ, -, hγ⟩ := h_le_hyp_7008 0 p (G *ᵥ a') (h_inj_hyp_232 a' h_lt_hyp_2124)
    have h_step_hyp_28838 : ∀ τ, (abelianHeightsDef_274 0 p : ℂ) * absZmodDef_24 0 p (G *ᵥ a') τ =
        (abelianHeightsDef_274 0 p : ℂ) * absZmodDef_24 0 p (G *ᵥ a) (ModularGroup.T ^ (i : ℤ) • τ) := by
      intro τ
      have h := h_mem_hyp_660 0 p (ModularGroup.T ^ (i : ℤ)) (G *ᵥ a') τ
      rw [← hTi, ← h_le_hyp_4510] at h
      rw [h]
    have hβ' := zmod_eq_lem_458 i hβ hγ h_step_hyp_28838
    obtain ⟨β₀, hβ₀⟩ : ∃ β₀ : ℕ → matrixZmodPrimeDef p, β₀ = fun j => ⟨β j, h_step_hyp_61750 j⟩ := ⟨_, rfl⟩
    obtain ⟨β₁, hβ₁⟩ : ∃ β₁ : ℕ → matrixZmodPrimeDef p, β₁ = fun j => β₀ j * matrixLinearDef_936 ^ (i * j) :=
      ⟨_, rfl⟩
    have h_step_hyp_11720 : PolynomialRingsNs2194 p p (fun τ => (abelianHeightsDef_274 0 p : ℂ) * absZmodDef_24 0 p (G *ᵥ a) τ)
        (fun j => (β₀ j : ℂ)) := by
      rw [hβ₀]
      exact hβ
    have h_eq_hyp_7774 : PolynomialRingsNs2194 p p (fun τ => (abelianHeightsDef_274 0 p : ℂ) * absZmodDef_24 0 p (G *ᵥ a') τ)
        (fun j => (β₁ j : ℂ)) := by
      have e : (fun j => (β₁ j : ℂ)) =
          fun n => β n * (ZMod.stdAddChar (1 : ZMod p) : ℂ) ^ (i * n) := by
        funext j
        rw [hβ₁, hβ₀, hg0]
        simp
      rw [e]
      exact hβ'
    obtain ⟨D₀, h_eq_hyp_3386⟩ := hm 0 a β₀ ha h_step_hyp_11720
    obtain ⟨D₁, h_le_hyp_11480⟩ := hm 0 a' β₁ h_lt_hyp_2124 h_eq_hyp_7774
    have hE := h_eq_hyp_3386 (max D₀ D₁) (le_max_left _ _)
    have h_exp_le_hyp_114 := h_le_hyp_11480 (max D₀ D₁) (le_max_right _ _)
    obtain ⟨S, hS⟩ : ∃ S : Ω,
        S = ∑ j ∈ Finset.range (max D₀ D₁ + 1), algebraMap L Ω (κ (β₀ j)) * x ^ j := ⟨_, rfl⟩
    obtain ⟨S', hS'⟩ : ∃ S' : Ω,
        S' = ∑ j ∈ Finset.range (max D₀ D₁ + 1), algebraMap L Ω (κ (β₁ j)) * x ^ j := ⟨_, rfl⟩
    rw [← hS] at hE
    rw [← hS'] at h_exp_le_hyp_114
    have h_log_height_hyp_40 : σ' S = S' := by
      rw [hS, hS', map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_mul, map_pow, hσ', h_step_hyp_46118, h_step_hyp_32424]
      simp only [hβ₁, map_mul, map_pow, ← h_mem_hyp_3942]
      ring
    have h_val_hyp_156 : σ' (algebraMap L Ω ((abelianHeightsDef_274 0 p : L) * zmodDef_116 P.e 0 a) * x ^ p -
        S) = algebraMap L Ω (V (M *ᵥ a)) * x ^ p - S' := by
      rw [map_sub, h_log_height_hyp_40, map_mul, map_pow, hσ', h_step_hyp_32424, map_mul, map_natCast,
        abelian_heights_eq_of_matrix_zmod_lem_8 hM, mul_pow, ← pow_mul, mul_comm i p, pow_mul,
        hω.pow_eq_one, one_pow, one_mul, hV]
    have e : σ' (algebraMap L Ω ((abelianHeightsDef_274 0 p : L) * zmodDef_116 P.e 0 a) * x ^ p -
        S) - (algebraMap L Ω ((abelianHeightsDef_274 0 p : L) * zmodDef_116 P.e 0 a') * x ^ p - S') =
        algebraMap L Ω (V (M *ᵥ a) - V a') * x ^ p := by
      rw [h_val_hyp_156, hV]
      simp only [map_sub]
      ring
    have artin_galois_exists_of_submodule_matrix_lem := AddValuation.map_sub ν
      (σ' (algebraMap L Ω ((abelianHeightsDef_274 0 p : L) * zmodDef_116 P.e 0 a) * x ^ p - S))
      (algebraMap L Ω ((abelianHeightsDef_274 0 p : L) * zmodDef_116 P.e 0 a') * x ^ p - S')
    rw [h_step_hyp_19764, e] at artin_galois_exists_of_submodule_matrix_lem
    have hdiff := le_trans (le_min hE h_exp_le_hyp_114) artin_galois_exists_of_submodule_matrix_lem
    have hd : V (M *ᵥ a) - V a' = 0 := by
      by_contra hd
      rw [AddValuation.map_mul, hν _ hd, h_le_hyp_538, h_eq_hyp_4922, ← WithTop.coe_add, WithTop.coe_le_coe] at hdiff
      have h2 : ((valPrimeSpectrumDef_6 w (V (M *ᵥ a) - V a') : ℤ) : ℝ) ≤ B := by exact_mod_cast h_eq_hyp_8844 (M *ᵥ a) a'
      push_cast at hdiff
      linarith
    have hV0 : zmodDef_116 P.e 0 (M *ᵥ a) = zmodDef_116 P.e 0 a' := by
      simp only [hV, sub_eq_zero] at hd
      exact mul_left_cancel₀ h_step_hyp_6248 hd
    have hw := congrArg ι hV0
    rw [abelian_heights_eq_of_prime_zmod_lem_20 hΔ P 0 (h_lt_hyp_1186 a ha), abelian_heights_eq_of_prime_zmod_lem_20 hΔ P 0 h_lt_hyp_2124] at hw
    by_contra coeff_ne_zero_of_val_lem
    push Not at coeff_ne_zero_of_val_lem
    exact (h_step_hyp_20798 p (M *ᵥ a) a' (h_lt_hyp_1186 a ha) h_lt_hyp_2124 coeff_ne_zero_of_val_lem.1 coeff_ne_zero_of_val_lem.2).1 P.τ (hX _ _ hw)
  have hcard : ({1, -1} : Finset (Matrix (Fin 2) (Fin 2) (ZMod p))).card ≤ 6 :=
    Finset.card_le_two.trans (by norm_num)
  obtain ⟨U, hU, hMU⟩ := h_step_hyp_9506 p {1, -1} M (ArtinGaloisNs1534 * t' * G) (by omega) hcard (fun a => by
    by_cases ha : a = 0
    · exact ⟨1, by simp, by simp [ha]⟩
    · rcases h_step_hyp_63322 a ha with h | h
      · exact ⟨1, by simp, by rw [h, one_mulVec, mulVec_mulVec, mulVec_mulVec]⟩
      · exact ⟨-1, by simp, by rw [h, neg_mulVec, one_mulVec, mulVec_mulVec, mulVec_mulVec]⟩)
  have h_matrix_eq_hyp : G⁻¹ = ArtinGaloisNs1534 := Matrix.inv_eq_left_inv h_zmod_eq_hyp_20
  have hx' : σ' x = algebraMap L Ω (κ ⟨(ZMod.stdAddChar (1 : ZMod p) : ℂ),
      Subring.subset_closure rfl⟩) ^ (-(-(i : ZMod p))).val * x := by
    rw [neg_neg, h_exp_le_hyp_16, h_step_hyp_32424, h_mem_hyp_3942, hg0]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hU
  rcases hU with rfl | rfl
  · exact ⟨1, -(i : ZMod p), Or.inl rfl, hx', by rw [hMU, one_mul, one_smul, h_matrix_eq_hyp, ht']⟩
  · exact ⟨-1, -(i : ZMod p), Or.inr rfl, hx', by
      rw [hMU, neg_one_mul, neg_one_smul, h_matrix_eq_hyp, ht']⟩

end Corollaries
