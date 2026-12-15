module
public import Proofs.MatrixLinear.CoreArithmeticNs172CombinatoricsGraphNs372
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart33
public import Proofs.PolynomialRings.CoreArithmeticNs172PrimeZmodEq
public import Proofs.CoreArithmetic.CorollariesNormLtPred6
public import Proofs.CoreArithmetic.CorollariesCoeffNormEq
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart28
public import Proofs.CoreArithmetic.CorollariesDiscrProd2
public import Proofs.AbelianHeights.CoreArithmeticNs172AbelianHeightsLe

@[expose] public section


namespace Corollaries.CoreArithmeticNs172

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def IsCoreArithmeticEqZeroPred30 (k p : ℕ) (c : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1 else if p ∣ m then c * (ArithmeticFunction.sigma (k - 1) (m / p) : ℤ) else 0

private lemma core_arithmetic_eq_lem_2896 (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    Function.Periodic.qParam p τ ^ p = cexp (2 * π * Complex.I * τ) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp

private lemma core_arithmetic_eq_lem_3500 {k : ℕ} (hk : 3 ≤ k) (core_arithmetic_eq_lem_1694 : Even k) (c : ℤ)
    (hc : -(2 * k / bernoulli k : ℂ) = c) (p : ℕ) (hp : 0 < p) :
    CoreArithmeticNs868 p 0 (fun τ => ModularForm.E hk τ)
      (PowerSeries.map (Int.castRingHom ℂ) (IsCoreArithmeticEqZeroPred30 k p c)) := by
  intro τ
  set T := Function.Periodic.qParam p τ
  set q := cexp (2 * π * Complex.I * τ)
  have hs := EisensteinSeries.summable_sigma_mul_cexp_pow (by omega : 1 ≤ k) τ
  have zmodDef_48 : ModularForm.E hk τ =
      1 + c * ∑' n : ℕ, (ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n := by
    rw [EisensteinSeries.q_expansion_bernoulli hk core_arithmetic_eq_lem_1694 τ]
    simp_rw [zpow_natCast]
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n),
      hs.tsum_eq_zero_add, ← hc]
    simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, zero_add]
    ring
  have hsum : HasSum (fun n : ℕ => (if n = 0 then (1 : ℂ) else 0) +
      c * ((ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n)) (ModularForm.E hk τ) := by
    rw [zmodDef_48]
    exact (hasSum_ite_eq 0 (1 : ℂ)).add (hs.hasSum.mul_left _)
  have hinj : Function.Injective (fun n : ℕ => p * n) := fun a b h => by
    simpa [hp.ne'] using h
  have hcoeff (m : ℕ) :
      PowerSeries.coeff m (PowerSeries.map (Int.castRingHom ℂ) (IsCoreArithmeticEqZeroPred30 k p c)) =
        if m = 0 then 1
        else if p ∣ m then c * (ArithmeticFunction.sigma (k - 1) (m / p) : ℂ) else 0 := by
    simp only [IsCoreArithmeticEqZeroPred30, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  simp only [pow_zero, one_mul]
  rw [← (hinj).hasSum_iff]
  · convert hsum using 1
    funext n
    simp only [Function.comp_apply, hcoeff, pow_mul, T, core_arithmetic_eq_lem_2896 p hp τ]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have h1 : p * n ≠ 0 := by positivity
      have h2 : n ≠ 0 := hn.ne'
      simp [h1, h2, Nat.mul_div_cancel_left n hp, q, mul_assoc]
  · intro m hm
    rw [hcoeff]
    have h0 : m ≠ 0 := fun h => hm ⟨0, by simp [h]⟩
    have hd : ¬ p ∣ m := fun ⟨n, hn⟩ => hm ⟨n, hn.symm⟩
    simp [h0, hd]

private lemma core_arithmetic_eq_lem_20538 (k p : ℕ) (c : ℤ) :
    PowerSeries.constantCoeff (IsCoreArithmeticEqZeroPred30 k p c) = 1 := by
  simp [IsCoreArithmeticEqZeroPred30]

private lemma discr_eq_lem_66 (p : ℕ) (hp : 0 < p) :
    ∃ A : PowerSeries ℂ, PowerSeries.constantCoeff A = 1 ∧
      CoreArithmeticNs868 p p (fun τ => (ModularForm.discriminant τ)⁻¹ * ModularForm.E₄ τ *
        ModularForm.E₆ τ) A := by
  have h_ne_zero_hyp_388 : bernoulli 4 = -1 / 30 := by decide +kernel
  have h_eq_hyp_7738 : bernoulli 6 = 1 / 42 := by decide +kernel
  have h₄ : CoreArithmeticNs868 p 0 (fun τ => ModularForm.E₄ τ)
      (PowerSeries.map (Int.castRingHom ℂ) (IsCoreArithmeticEqZeroPred30 4 p 240)) :=
    core_arithmetic_eq_lem_3500 (by norm_num) ⟨2, rfl⟩ 240 (by rw [h_ne_zero_hyp_388]; norm_num) p hp
  have h₆ : CoreArithmeticNs868 p 0 (fun τ => ModularForm.E₆ τ)
      (PowerSeries.map (Int.castRingHom ℂ) (IsCoreArithmeticEqZeroPred30 6 p (-504))) :=
    core_arithmetic_eq_lem_3500 (by norm_num) ⟨3, rfl⟩ (-504) (by rw [h_eq_hyp_7738]; norm_num) p hp
  obtain ⟨d, core_arithmetic_exists_lem_828, hd⟩ := discr_eq_lem_12 p hp
  refine ⟨_, ?_, (hd.mul hp h₄).mul hp h₆⟩
  rw [map_mul, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, core_arithmetic_exists_lem_828,
    core_arithmetic_eq_lem_20538, map_one, mul_one]

private lemma zmod_lt_of_prime_lem (p : ℕ) [Fact (1 < p)] : (-1 : ZMod p).val + 1 = p := by
  have : Fact (1 < p) := ⟨(matrix_linear_eq_lem_8250 p).one_lt⟩
  rw [ZMod.neg_val, ZMod.val_one]
  simp only [one_ne_zero, ↓reduceIte]
  have := (matrix_linear_eq_lem_8250 p).one_lt
  omega

private lemma coeff_eq_of_prime_zmod_lem (p : ℕ) [Fact (1 < p)] (s : ZMod p) :
    PowerSeries.coeff 0 (zmodDef_114 p ![s, -1]) = 1 / 12 := by
  have h := zmod_lt_of_prime_lem p
  have ha : (-1 : ZMod p).val ≠ 0 := by
    have := (matrix_linear_eq_lem_8250 p).two_le
    omega
  simp [zmodDef_114, IsSumEqZeroPred28, ha]

private lemma coeff_eq_of_prime_zmod_lem_2 (p : ℕ) [Fact (1 < p)] (hp : 3 ≤ p) (s : ZMod p) :
    PowerSeries.coeff 1 (zmodDef_114 p ![s, -1]) = zmodDef_408 p ^ s.val := by
  have h := zmod_lt_of_prime_lem p
  have h1 : ¬ (-1 : ZMod p).val ∣ 1 := fun hd => by
    have := Nat.le_of_dvd one_pos hd
    omega
  have h2 : p = 1 + (-1 : ZMod p).val := by omega
  have h3 : p + (-1 : ZMod p).val ≠ 1 := by omega
  have h4 : p ≠ 1 := by omega
  simp only [zmodDef_114, IsSumEqZeroPred28, PowerSeries.coeff_mk]
  simpa [h1, h3, h4] using fun h' => absurd h2 h'

private lemma core_arithmetic_eq_of_discr_prime_lem_2 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (A : PowerSeries ℂ) (hA : CoreArithmeticNs868 p p (fun τ => (ModularForm.discriminant τ)⁻¹ *
      ModularForm.E₄ τ * ModularForm.E₆ τ) A) :
    CoreArithmeticNs868 p p (fun τ => (abelianHeightsDef_274 0 p : ℂ) * absZmodDef_24 0 p v τ)
      (-(PowerSeries.C (12 * (p : ℂ)) * (A * zmodDef_114 p v))) := by
  have hp : 0 < p := (matrix_linear_eq_lem_8250 p).pos
  have hπ : -(4 * (π : ℂ) ^ 2) ≠ 0 := by simp [pi_ne_zero]
  have IsConvexMeasureExistsPred82 := (abelian_heights_prop_of_prime_zmod_lem_16 p v core_arithmetic_eq_lem_15176).sum_mem_lem_8 (-(12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹))
  rw [← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel_right₀ hπ, map_neg, neg_mul] at IsConvexMeasureExistsPred82
  have h := hA.mul hp IsConvexMeasureExistsPred82
  rw [add_zero, mul_neg, mul_left_comm] at h
  intro τ
  convert h τ using 2
  have hΔ := ModularForm.discriminant_ne_zero τ
  simp only [abelianHeightsDef_274, absZmodDef_24, core_arithmetic_eq_lem_5230, discr_eq_lem_38, discr_eq_lem_68]
  push_cast
  norm_num
  field_simp
  ring

theorem core_arithmetic_lt_lem_428 : IsPrimeZmodExistsPred10 := by
  intro p _ hp3
  have hp : 0 < p := (matrix_linear_eq_lem_8250 p).pos
  obtain ⟨A, h_ne_zero_hyp_1368, hA⟩ := discr_eq_lem_66 p hp
  have core_arithmetic_eq_lem_15176 : ∀ t : ZMod p, (![t, -1] : Fin 2 → ZMod p) ≠ 0 := fun t h => by
    have := congrFun h 1
    simp at this
  have key : ∀ (t : ZMod p) (β : ℕ → ℂ),
      PolynomialRingsNs2194 p p (fun τ => abelianHeightsDef_274 0 p * absZmodDef_24 0 p ![t, -1] τ) β →
      β 0 = -p ∧ β 1 = -(12 * p * zmodDef_408 p ^ t.val) - PowerSeries.coeff 1 A * p := by
    intro t β hβ
    have hq : CoreArithmeticNs868 p p (fun τ => (abelianHeightsDef_274 0 p : ℂ) * absZmodDef_24 0 p ![t, -1] τ)
        (PowerSeries.mk β) := fun τ => by simpa only [PowerSeries.coeff_mk] using hβ.2 τ
    have e := CoreArithmeticNs868.convex_measure_mem_lem_14 hp hq (core_arithmetic_eq_of_discr_prime_lem_2 p _ (core_arithmetic_eq_lem_15176 t) A hA)
    have c₀ := congrArg (PowerSeries.coeff 0) e
    have c₁ := congrArg (PowerSeries.coeff 1) e
    have h_coeff_hyp_76 : PowerSeries.coeff 0 A = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h_ne_zero_hyp_1368]
    simp only [PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_C_mul] at c₀ c₁
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c₀
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ (n := 0),
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c₁
    constructor
    · rw [c₀, h_coeff_hyp_76, coeff_eq_of_prime_zmod_lem]
      ring
    · rw [c₁]
      simp only [zero_add, h_coeff_hyp_76, coeff_eq_of_prime_zmod_lem, coeff_eq_of_prime_zmod_lem_2 p hp3]
      ring
  refine ⟨-12 * p, by have := (matrix_linear_eq_lem_8250 p).ne_zero; omega, ⟨-1, by ring⟩, ?_⟩
  intro s s' β β' hβ hβ'
  obtain ⟨h0, h1⟩ := key s β hβ
  obtain ⟨h_deriv_hyp_28, h_eq_hyp_8490⟩ := key s' β' hβ'
  refine ⟨h0.trans h_deriv_hyp_28.symm, ?_⟩
  rw [h1, h_eq_hyp_8490]
  push_cast
  ring

end Corollaries.CoreArithmeticNs172
