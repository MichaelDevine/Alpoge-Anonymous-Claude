module
public import Proofs.Matrix.MatrixDetRingHomDefs
public import Proofs.Complex.ComplexEq2
public import Proofs.MvPolynomial.MvpolyMatrixDet166
public import Proofs.PowerSeries.PowerSeriesComplexNorm
public import Proofs.PowerSeries.PowerSeriesComplexDeriv2
public import Proofs.PowerSeries.PowerSeriesComplexCoeff
public import Proofs.PowerSeries.PowerSeriesComplexAnalytic2
public import Proofs.Weierstrass.WeierstrassPowerSeriesZmodLe2

@[expose] public section


namespace AuxNs3019.AuxNs345

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def powerSeriesDef_16 (k p : ℕ) (c : ℤ) : PowerSeries ℤ :=
  PowerSeries.mk fun m =>
    if m = 0 then 1 else if p ∣ m then c * (ArithmeticFunction.sigma (k - 1) (m / p) : ℤ) else 0

private lemma aux_eq_lem_1991 (p : ℕ) (hp : 0 < p) (τ : ℍ) :
    Function.Periodic.qParam p τ ^ p = cexp (2 * π * Complex.I * τ) := by
  rw [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  have : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast
  field_simp

private lemma power_series_complex_lem_2 {k : ℕ} (hk : 3 ≤ k) (aux_sym_969 : Even k) (c : ℤ)
    (hc : -(2 * k / bernoulli k : ℂ) = c) (p : ℕ) (hp : 0 < p) :
    AuxNs1619 p 0 (fun τ => ModularForm.E hk τ)
      (PowerSeries.map (Int.castRingHom ℂ) (powerSeriesDef_16 k p c)) := by
  intro τ
  set T := Function.Periodic.qParam p τ
  set q := cexp (2 * π * Complex.I * τ)
  have hs := EisensteinSeries.summable_sigma_mul_cexp_pow (by omega : 1 ≤ k) τ
  have aux_sym_1515 : ModularForm.E hk τ =
      1 + c * ∑' n : ℕ, (ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n := by
    rw [EisensteinSeries.q_expansion_bernoulli hk aux_sym_969 τ]
    simp_rw [zpow_natCast]
    rw [tsum_pnat_eq_tsum_succ (f := fun n => (ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n),
      hs.tsum_eq_zero_add, ← hc]
    simp only [ArithmeticFunction.map_zero, Nat.cast_zero, zero_mul, zero_add]
    ring
  have hsum : HasSum (fun n : ℕ => (if n = 0 then (1 : ℂ) else 0) +
      c * ((ArithmeticFunction.sigma (k - 1) n : ℂ) * q ^ n)) (ModularForm.E hk τ) := by
    rw [aux_sym_1515]
    exact (hasSum_ite_eq 0 (1 : ℂ)).add (hs.hasSum.mul_left _)
  have hinj : Function.Injective (fun n : ℕ => p * n) := fun a b h => by
    simpa [hp.ne'] using h
  have hcoeff (m : ℕ) :
      PowerSeries.coeff m (PowerSeries.map (Int.castRingHom ℂ) (powerSeriesDef_16 k p c)) =
        if m = 0 then 1
        else if p ∣ m then c * (ArithmeticFunction.sigma (k - 1) (m / p) : ℂ) else 0 := by
    simp only [powerSeriesDef_16, PowerSeries.coeff_map, PowerSeries.coeff_mk]
    split_ifs <;> simp
  simp only [pow_zero, one_mul]
  rw [← (hinj).hasSum_iff]
  · convert hsum using 1
    funext n
    simp only [Function.comp_apply, hcoeff, pow_mul, T, aux_eq_lem_1991 p hp τ]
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

private lemma power_series_eq_lem_24 (k p : ℕ) (c : ℤ) :
    PowerSeries.constantCoeff (powerSeriesDef_16 k p c) = 1 := by
  simp [powerSeriesDef_16]

private lemma power_series_complex_eq_lem_9 (p : ℕ) (hp : 0 < p) :
    ∃ A : PowerSeries ℂ, PowerSeries.constantCoeff A = 1 ∧
      AuxNs1619 p p (fun τ => (ModularForm.discriminant τ)⁻¹ * ModularForm.E₄ τ *
        ModularForm.E₆ τ) A := by
  have h_step_11590 : bernoulli 4 = -1 / 30 := by decide +kernel
  have h_step_44475 : bernoulli 6 = 1 / 42 := by decide +kernel
  have h₄ : AuxNs1619 p 0 (fun τ => ModularForm.E₄ τ)
      (PowerSeries.map (Int.castRingHom ℂ) (powerSeriesDef_16 4 p 240)) :=
    power_series_complex_lem_2 (by norm_num) ⟨2, rfl⟩ 240 (by rw [h_step_11590]; norm_num) p hp
  have h₆ : AuxNs1619 p 0 (fun τ => ModularForm.E₆ τ)
      (PowerSeries.map (Int.castRingHom ℂ) (powerSeriesDef_16 6 p (-504))) :=
    power_series_complex_lem_2 (by norm_num) ⟨3, rfl⟩ (-504) (by rw [h_step_44475]; norm_num) p hp
  obtain ⟨d, aux_sym_6653, hd⟩ := power_series_complex_eq_lem p hp
  refine ⟨_, ?_, (hd.mul hp h₄).mul hp h₆⟩
  rw [map_mul, map_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply, aux_sym_6653,
    power_series_eq_lem_24, map_one, mul_one]

private lemma zmod_eq_lem_93 (p : ℕ) [Fact (1 < p)] : (-1 : ZMod p).val + 1 = p := by
  have : Fact (1 < p) := ⟨(aux_lem_19523 p).one_lt⟩
  rw [ZMod.neg_val, ZMod.val_one]
  simp only [one_ne_zero, ↓reduceIte]
  have := (aux_lem_19523 p).one_lt
  omega

private lemma power_series_coeff_eq_of_zmod_lem (p : ℕ) [Fact (1 < p)] (s : ZMod p) :
    PowerSeries.coeff 0 (powerSeriesZmodComplexDef p ![s, -1]) = 1 / 12 := by
  have h := zmod_eq_lem_93 p
  have ha : (-1 : ZMod p).val ≠ 0 := by
    have := (aux_lem_19523 p).two_le
    omega
  simp [powerSeriesZmodComplexDef, powerSeriesComplexFinsetDef, ha]

private lemma power_series_coeff_eq_of_zmod_lem_2 (p : ℕ) [Fact (1 < p)] (hp : 3 ≤ p) (s : ZMod p) :
    PowerSeries.coeff 1 (powerSeriesZmodComplexDef p ![s, -1]) = zmodComplexDef_20 p ^ s.val := by
  have h := zmod_eq_lem_93 p
  have h1 : ¬ (-1 : ZMod p).val ∣ 1 := fun hd => by
    have := Nat.le_of_dvd one_pos hd
    omega
  have h2 : p = 1 + (-1 : ZMod p).val := by omega
  have h3 : p + (-1 : ZMod p).val ≠ 1 := by omega
  have h4 : p ≠ 1 := by omega
  simp only [powerSeriesZmodComplexDef, powerSeriesComplexFinsetDef, PowerSeries.coeff_mk]
  simpa [h1, h3, h4] using fun h' => absurd h2 h'

private lemma power_series_complex_of_zmod_lem_2 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (aux_sym_6589 : v ≠ 0)
    (A : PowerSeries ℂ) (hA : AuxNs1619 p p (fun τ => (ModularForm.discriminant τ)⁻¹ *
      ModularForm.E₄ τ * ModularForm.E₆ τ) A) :
    AuxNs1619 p p (fun τ => (aux_sym_3180 0 p : ℂ) * zmodComplexDef_17 0 p v τ)
      (-(PowerSeries.C (12 * (p : ℂ)) * (A * powerSeriesZmodComplexDef p v))) := by
  have hp : 0 < p := (aux_lem_19523 p).pos
  have hπ : -(4 * (π : ℂ) ^ 2) ≠ 0 := by simp [pi_ne_zero]
  have aux_sym_5944 := (power_series_complex_of_zmod_lem p v aux_sym_6589).aux_lem_188 (-(12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹))
  rw [← mul_assoc, ← map_mul, neg_mul, inv_mul_cancel_right₀ hπ, map_neg, neg_mul] at aux_sym_5944
  have h := hA.mul hp aux_sym_5944
  rw [add_zero, mul_neg, mul_left_comm] at h
  intro τ
  convert h τ using 2
  have hΔ := ModularForm.discriminant_ne_zero τ
  simp only [aux_sym_3180, zmodComplexDef_17, complex_eq_lem_166, complex_eq_lem_381, complex_eq_lem_548]
  push_cast
  norm_num
  field_simp
  ring

theorem aux_lem_16177 : zmodComplexDef_7 := by
  intro p _ hp3
  have hp : 0 < p := (aux_lem_19523 p).pos
  obtain ⟨A, h_step_37854, hA⟩ := power_series_complex_eq_lem_9 p hp
  have aux_sym_6589 : ∀ t : ZMod p, (![t, -1] : Fin 2 → ZMod p) ≠ 0 := fun t h => by
    have := congrFun h 1
    simp at this
  have key : ∀ (t : ZMod p) (β : ℕ → ℂ),
      AuxNs6518 p p (fun τ => aux_sym_3180 0 p * zmodComplexDef_17 0 p ![t, -1] τ) β →
      β 0 = -p ∧ β 1 = -(12 * p * zmodComplexDef_20 p ^ t.val) - PowerSeries.coeff 1 A * p := by
    intro t β hβ
    have hq : AuxNs1619 p p (fun τ => (aux_sym_3180 0 p : ℂ) * zmodComplexDef_17 0 p ![t, -1] τ)
        (PowerSeries.mk β) := fun τ => by simpa only [PowerSeries.coeff_mk] using hβ.2 τ
    have e := AuxNs1619.aux_lem_392 hp hq (power_series_complex_of_zmod_lem_2 p _ (aux_sym_6589 t) A hA)
    have c₀ := congrArg (PowerSeries.coeff 0) e
    have c₁ := congrArg (PowerSeries.coeff 1) e
    have h_step_43276 : PowerSeries.coeff 0 A = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, h_step_37854]
    simp only [PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_C_mul] at c₀ c₁
    rw [PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c₀
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ (n := 0),
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at c₁
    constructor
    · rw [c₀, h_step_43276, power_series_coeff_eq_of_zmod_lem]
      ring
    · rw [c₁]
      simp only [zero_add, h_step_43276, power_series_coeff_eq_of_zmod_lem, power_series_coeff_eq_of_zmod_lem_2 p hp3]
      ring
  refine ⟨-12 * p, by have := (aux_lem_19523 p).ne_zero; omega, ⟨-1, by ring⟩, ?_⟩
  intro s s' β β' hβ hβ'
  obtain ⟨h0, h1⟩ := key s β hβ
  obtain ⟨h_step_51736, h_step_48525⟩ := key s' β' hβ'
  refine ⟨h0.trans h_step_51736.symm, ?_⟩
  rw [h1, h_step_48525]
  push_cast
  ring

end AuxNs3019.AuxNs345
