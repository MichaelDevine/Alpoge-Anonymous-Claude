module
public import Proofs.MatrixLinear.CoreArithmeticNs172CombinatoricsGraphNs372
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart33
public import Proofs.PolynomialRings.CoreArithmeticNs172PrimeZmodEq
public import Proofs.CoreArithmetic.CorollariesNormLtPred6
public import Proofs.CoreArithmetic.CorollariesCoeffNormEq
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart28
public import Proofs.CoreArithmetic.CorollariesDiscrProd2
public import Proofs.AbelianHeights.CoreArithmeticNs172AbelianHeightsLe
public import Proofs.CoreArithmetic.CoreArithmeticNs172ZmodEqPrime
public import Proofs.CoreArithmetic.CorollariesCoreArithmeticEqPart27

@[expose] public section

namespace Corollaries.CoreArithmeticNs172

open UpperHalfPlane Complex Real
open scoped MatrixGroups Manifold

private noncomputable def coreArithmeticDef_1850 (k : Fin 3) (e₄ e₆ d : PowerSeries ℤ) (Z : PowerSeries ℂ) :
    PowerSeries ℂ :=
  match k with
  | 0 => -(PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₄ *
      PowerSeries.map (Int.castRingHom ℂ) e₆ * Z)
  | 1 => PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₄ ^ 2 * Z ^ 2
  | 2 => -(PowerSeries.map (Int.castRingHom ℂ) d * PowerSeries.map (Int.castRingHom ℂ) e₆ * Z ^ 3)

private noncomputable def primeZmodDef_26 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) :
    PowerSeries ℂ :=
  PowerSeries.C (12 * (p : ℂ)) * zmodDef_114 p v

private theorem core_arithmetic_prop_lem_576 {p A : ℕ} {f g : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : CoreArithmeticNs868 p A f φ) (hfg : ∀ τ, f τ = g τ) : CoreArithmeticNs868 p A g φ := fun τ => by
  rw [← hfg τ]
  exact h τ

private theorem core_arithmetic_eq_lem_16128 {p A : ℕ} {f : ℍ → ℂ} {φ : PowerSeries ℂ}
    (h : CoreArithmeticNs868 p A f φ) : CoreArithmeticNs868 p A (fun τ => -f τ) (-φ) := by
  refine core_arithmetic_prop_lem_576 ?_ fun τ => neg_one_mul (f τ)
  have h1 := h.sum_mem_lem_8 (-1)
  rwa [map_neg, map_one, neg_one_mul] at h1

private theorem core_arithmetic_eq_of_prime_zmod_lem_16 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (core_arithmetic_eq_lem_15176 : v ≠ 0) :
    CoreArithmeticNs868 p 0 (fun τ => 12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹ * zmodZmodDef_50 p v τ)
      (primeZmodDef_26 p v) := by
  have hπ : -(4 * (π : ℂ) ^ 2) ≠ 0 := by simp [pi_ne_zero]
  have h := (abelian_heights_prop_of_prime_zmod_lem_16 p v core_arithmetic_eq_lem_15176).sum_mem_lem_8 (12 * (p : ℂ) * (-(4 * (π : ℂ) ^ 2))⁻¹)
  convert h using 1
  rw [primeZmodDef_26, ← mul_assoc, ← map_mul, inv_mul_cancel_right₀ hπ]

private theorem core_arithmetic_eq_of_discr_prime_lem (k : Fin 3) (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p)
    (core_arithmetic_eq_lem_15176 : v ≠ 0) (e₄ e₆ d : PowerSeries ℤ)
    (h₄ : CoreArithmeticNs868 p 0 (fun τ => ModularForm.E₄ τ) (PowerSeries.map (Int.castRingHom ℂ) e₄))
    (h₆ : CoreArithmeticNs868 p 0 (fun τ => ModularForm.E₆ τ) (PowerSeries.map (Int.castRingHom ℂ) e₆))
    (hd : CoreArithmeticNs868 p p (fun τ => (ModularForm.discriminant τ)⁻¹)
      (PowerSeries.map (Int.castRingHom ℂ) d)) :
    CoreArithmeticNs868 p p (fun τ => (abelianHeightsDef_274 k p : ℂ) * absZmodDef_24 k p v τ)
      (coreArithmeticDef_1850 k e₄ e₆ d (primeZmodDef_26 p v)) := by
  have hp : 0 < p := (matrix_linear_eq_lem_8250 p).pos
  have IsConvexMeasureExistsPred82 := core_arithmetic_eq_of_prime_zmod_lem_16 p v core_arithmetic_eq_lem_15176
  have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 pi_ne_zero
  match k with
  | 0 =>
    refine core_arithmetic_prop_lem_576 (core_arithmetic_eq_lem_16128 (((hd.mul hp h₄).mul hp h₆).mul hp IsConvexMeasureExistsPred82)) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [abelianHeightsDef_274, absZmodDef_24, core_arithmetic_eq_lem_5230, discr_eq_lem_38, discr_eq_lem_68]
    push_cast
    norm_num
    field_simp
    ring
  | 1 =>
    refine core_arithmetic_prop_lem_576 ((hd.mul hp (h₄.pow hp 2)).mul hp (IsConvexMeasureExistsPred82.pow hp 2)) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [abelianHeightsDef_274, absZmodDef_24, core_arithmetic_eq_lem_5230, discr_eq_lem_68]
    push_cast
    norm_num
    field_simp
    ring
  | 2 =>
    refine core_arithmetic_prop_lem_576 (core_arithmetic_eq_lem_16128 ((hd.mul hp h₆).mul hp (IsConvexMeasureExistsPred82.pow hp 3))) fun τ => ?_
    have hΔ := ModularForm.discriminant_ne_zero τ
    simp only [abelianHeightsDef_274, absZmodDef_24, discr_eq_lem_38, discr_eq_lem_68]
    push_cast
    norm_num
    field_simp
    ring

private theorem coeff_iff_lem_8 {S : Subring ℂ} {φ : PowerSeries ℂ} :
    φ ∈ (PowerSeries.map S.subtype).range ↔ ∀ n, PowerSeries.coeff n φ ∈ S := by
  constructor
  · rintro ⟨ψ, rfl⟩ n
    rw [PowerSeries.coeff_map]
    exact (PowerSeries.coeff n ψ).2
  · intro h
    exact ⟨PowerSeries.mk fun n => ⟨_, h n⟩, by ext n; simp [PowerSeries.coeff_map]⟩

private theorem coeff_mem_of_prime_lem (k : Fin 3) (p : ℕ) [Fact (1 < p)] (e₄ e₆ d : PowerSeries ℤ)
    (Z : PowerSeries ℂ) (IsConvexMeasureExistsPred82 : ∀ n, PowerSeries.coeff n Z ∈ matrixZmodPrimeDef p) (n : ℕ) :
    PowerSeries.coeff n (coreArithmeticDef_1850 k e₄ e₆ d Z) ∈ matrixZmodPrimeDef p := by
  have hi : ∀ e : PowerSeries ℤ, PowerSeries.map (Int.castRingHom ℂ) e ∈
      (PowerSeries.map (matrixZmodPrimeDef p).subtype).range := fun e =>
    coeff_iff_lem_8.2 fun m => by
      rw [PowerSeries.coeff_map, eq_intCast]
      exact intCast_mem _ _
  have hZ' := coeff_iff_lem_8.2 IsConvexMeasureExistsPred82
  revert n
  rw [← coeff_iff_lem_8]
  match k with
  | 0 => exact neg_mem (mul_mem (mul_mem (mul_mem (hi d) (hi e₄)) (hi e₆)) hZ')
  | 1 => exact mul_mem (mul_mem (hi d) (pow_mem (hi e₄) 2)) (pow_mem hZ' 2)
  | 2 => exact neg_mem (mul_mem (mul_mem (hi d) (hi e₆)) (pow_mem hZ' 3))

private theorem core_arithmetic_eq_lem_19826 (σ : ℂ ≃+* ℂ) (k : Fin 3) (e₄ e₆ d : PowerSeries ℤ)
    (Z : PowerSeries ℂ) :
    PowerSeries.map (σ : ℂ →+* ℂ) (coreArithmeticDef_1850 k e₄ e₆ d Z) =
      coreArithmeticDef_1850 k e₄ e₆ d (PowerSeries.map (σ : ℂ →+* ℂ) Z) := by
  have hi : ∀ e : PowerSeries ℤ, PowerSeries.map (σ : ℂ →+* ℂ)
      (PowerSeries.map (Int.castRingHom ℂ) e) = PowerSeries.map (Int.castRingHom ℂ) e :=
    fun e => by ext n; simp [PowerSeries.coeff_map]
  match k with
  | 0 => simp only [coreArithmeticDef_1850, map_neg, map_mul, hi]
  | 1 => simp only [coreArithmeticDef_1850, map_mul, map_pow, hi]
  | 2 => simp only [coreArithmeticDef_1850, map_neg, map_mul, map_pow, hi]

private theorem core_arithmetic_eq_of_prime_zmod_lem_22 (p : ℕ) [Fact (1 < p)] (v : Fin 2 → ZMod p) (s : ZMod p)
    (σ : ℂ ≃+* ℂ) (hσ : σ (zmodDef_408 p) = zmodDef_408 p ^ s.val) :
    PowerSeries.map (σ : ℂ →+* ℂ) (primeZmodDef_26 p v) = primeZmodDef_26 p ![s * v 0, v 1] := by
  have hζ : zmodDef_408 p ^ p = 1 := by
    rw [zmodDef_408, ← AddChar.map_nsmul_eq_pow, nsmul_eq_mul, mul_one, ZMod.natCast_self,
      AddChar.map_zero_eq_one]
  have hw : σ ((zmodDef_408 p ^ (v 0).val)⁻¹) = (zmodDef_408 p ^ (s * v 0).val)⁻¹ := by
    rw [map_inv₀, map_pow, hσ, ← pow_mul, ZMod.val_mul, ← pow_eq_pow_mod _ hζ]
  rw [primeZmodDef_26, primeZmodDef_26, map_mul, PowerSeries.map_C, zmodDef_114, zmodDef_114,
    core_arithmetic_eq_lem_640, hw]
  simp only [map_mul, map_natCast, map_ofNat, Matrix.cons_val_zero, Matrix.cons_val_one]

theorem core_arithmetic_lt_lem_806 : IsPrimeZmodExistsPred2 := by
  intro k p _ v core_arithmetic_eq_lem_15176
  have hp : 0 < p := (matrix_linear_eq_lem_8250 p).pos
  obtain ⟨e₄, h₄⟩ := core_arithmetic_eq_lem_15006 p hp
  obtain ⟨e₆, h₆⟩ := core_arithmetic_eq_lem_19512 p hp
  obtain ⟨d, -, hd⟩ := discr_eq_lem_12 p hp
  have h := core_arithmetic_eq_of_discr_prime_lem k p v core_arithmetic_eq_lem_15176 e₄ e₆ d h₄ h₆ hd
  refine ⟨fun n => PowerSeries.coeff n (coreArithmeticDef_1850 k e₄ e₆ d (primeZmodDef_26 p v)),
    coeff_mem_of_prime_lem k p e₄ e₆ d _ (fun n => ?_), h.complex_analytic_prop_of_matrix_zmod_lem_2 hp, fun τ => h τ⟩
  rw [primeZmodDef_26, PowerSeries.coeff_C_mul]
  exact coeff_mem_of_prime_zmod_lem_2 p v core_arithmetic_eq_lem_15176 n

theorem core_arithmetic_lt_lem_16 : IsPrimeZmodNeZeroPred2 := by
  intro k p _ v s σ β β' core_arithmetic_eq_lem_15176 hs hσ hβ hβ' n
  have hp : 0 < p := (matrix_linear_eq_lem_8250 p).pos
  obtain ⟨e₄, h₄⟩ := core_arithmetic_eq_lem_15006 p hp
  obtain ⟨e₆, h₆⟩ := core_arithmetic_eq_lem_19512 p hp
  obtain ⟨d, -, hd⟩ := discr_eq_lem_12 p hp
  have hv' : ![s * v 0, v 1] ≠ 0 := by
    intro h
    have h0 : s * v 0 = 0 := by simpa using congrFun h 0
    have h1 : v 1 = 0 := by simpa using congrFun h 1
    have h_deriv_hyp_28 : v 0 = 0 := by
      simpa using (hs.mul_right_eq_zero).1 h0
    exact core_arithmetic_eq_lem_15176 (funext fun i => by fin_cases i <;> simp [h_deriv_hyp_28, h1])
  have toQ : ∀ (f : ℍ → ℂ) (γ : ℕ → ℂ), PolynomialRingsNs2194 p p f γ →
      CoreArithmeticNs868 p p f (PowerSeries.mk γ) := fun f γ h τ => by
    simpa only [PowerSeries.coeff_mk] using h.2 τ
  have e₁ := CoreArithmeticNs868.convex_measure_mem_lem_14 hp (toQ _ _ hβ) (core_arithmetic_eq_of_discr_prime_lem k p v core_arithmetic_eq_lem_15176 e₄ e₆ d h₄ h₆ hd)
  have e₂ := CoreArithmeticNs868.convex_measure_mem_lem_14 hp (toQ _ _ hβ') (core_arithmetic_eq_of_discr_prime_lem k p _ hv' e₄ e₆ d h₄ h₆ hd)
  have c₁ := congrArg (PowerSeries.coeff n) e₁
  have c₂ := congrArg (PowerSeries.coeff n) e₂
  rw [PowerSeries.coeff_mk] at c₁ c₂
  rw [c₁, c₂, ← core_arithmetic_eq_of_prime_zmod_lem_22 p v s σ hσ, ← core_arithmetic_eq_lem_19826, PowerSeries.coeff_map]
  rfl

end Corollaries.CoreArithmeticNs172
