module
public import Proofs.AbelianHeights.CorollariesMatrixZmodExists
public import Proofs.PolynomialRings.CorollariesCyclotomicIdealPrimeMem

@[expose] public section

namespace Corollaries

open NumberField Matrix
open scoped MatrixGroups Classical

namespace AbelianHeightsTorsionNs

section Torsion

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime]

theorem abelian_heights_eq_lem_480 (σ σ' : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F) (P : SchemesCurvesStruct92 W) :
    schemesCurvesDef_452 W (σ.trans σ') P = schemesCurvesDef_452 W σ' (schemesCurvesDef_452 W σ P) := by
  simp only [schemesCurvesDef_452]
  rw [WeierstrassCurve.Affine.Point.map_map]
  rfl

theorem matrix_exists_lem_84 {e₁ : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W} (h₁ : IsInjZmodEqZeroPred W p e₁)
    (e₂ : (Fin 2 → ZMod p) →+ SchemesCurvesStruct92 W) :
    ∃ C : Matrix (Fin 2) (Fin 2) (ZMod p), ∀ a, e₂ a = e₁ (C *ᵥ a) := by
  have hmem : ∀ a, ∃ b, e₁ b = e₂ a := by
    intro a
    apply h₁.2
    have : p • a = 0 := by funext i; simp
    rw [← map_nsmul, this, map_zero]
  choose f hf using hmem
  let φ : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := f
      map_zero' := h₁.1 (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => h₁.1 (by rw [hf, map_add, map_add, hf, hf]) }
  refine ⟨LinearMap.toMatrix' (φ.toZModLinearMap p), fun a => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hf a).symm

theorem abelian_heights_eq_of_matrix_zmod_lem_2 (t : ZMod p) (a : Fin 2 → ZMod p) (G : Matrix (Fin 2) (Fin 2) (ZMod p)) :
    ![a 0, t * a 1] ᵥ* G = (Gᵀ * diagonal ![1, t]) *ᵥ a := by
  rw [← mulVec_mulVec, mulVec_transpose]
  congr 1
  ext i
  fin_cases i <;> simp [mulVec_diagonal]

theorem abelian_heights_exists_of_prime_lem_4 (q : ℕ) (hq : q.Prime) (h_le_hyp_11598 : 20 ≤ q) : ∃ n s k, IsPrimeZmodDvdPred q n s k := by
  have h2 : q % 2 = 1 := by
    by_contra h
    have := hq.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero (by omega))
    omega
  have h3 : q % 3 ≠ 0 := by
    intro h
    have := hq.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h)
    omega
  unfold IsPrimeZmodDvdPred
  have h_dvd_hyp_98 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
  rcases (show q % 3 = 1 ∨ q % 3 = 2 by omega) with h_eq_hyp_9622 | h_eq_hyp_9622 <;> rcases h_dvd_hyp_98 with h_dvd_hyp_98 | h_dvd_hyp_98 | h_dvd_hyp_98 | h_dvd_hyp_98
  · exact ⟨7, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨13, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨19, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨1, 17, 10, by omega, by omega, by omega⟩
  · exact ⟨7, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨13, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨19, 1, 2, by omega, by omega, by omega⟩
  · exact ⟨1, 1, 2, by omega, by omega, by omega⟩

end Torsion

end AbelianHeightsTorsionNs

open AbelianHeightsTorsionNs PolynomialRingsCyclotomicNs in
theorem prime_eq_lem_284 : AbelianHeightsTorsionNs := by
  intro h_eq_hyp_8870 h_step_hyp_15340 h_step_hyp_36902 hMod F _ _ W p hΔ hp h_le_hyp_12504 hd val_fld_6034
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, s, k, h_step_hyp_8866⟩ := abelian_heights_exists_of_prime_lem_4 p hp h_le_hyp_12504
  obtain ⟨κ, hκ⟩ := h_step_hyp_15340 n h_step_hyp_8866.1
  obtain ⟨ρ, hρ⟩ := h_step_hyp_36902 p (by omega)
  have : Algebra.IsAlgebraic ℚ (AlgebraicClosure F) := Algebra.IsAlgebraic.trans ℚ F _
  let ι : AlgebraicClosure F →+* ℂ :=
    (IsAlgClosed.lift (M := ℂ) (R := ℚ) (S := AlgebraicClosure F)).toRingHom
  have hc : ι (algebraMap F _ W.c₄) ^ 3 ≠ ι (algebraMap F _ W.c₆) ^ 2 := by
    intro h
    have hrel := congrArg (fun x => ι (algebraMap F (AlgebraicClosure F) x)) W.c_relation
    simp only [map_mul, map_sub, map_pow, map_ofNat] at hrel
    rw [h, sub_self, mul_eq_zero] at hrel
    rcases hrel with h' | h'
    · norm_num at h'
    · exact hΔ (by simpa using h')
  obtain ⟨τ, μ, -, absDef_164, -⟩ := hMod _ _ hc
  obtain ⟨eg, f₀, ζ, hbg, -, hζ, hact⟩ := h_eq_hyp_8870 F W p n s k κ ρ ι τ μ hΔ (by omega) h_step_hyp_8866 hκ hρ absDef_164
  have hprim : IsPrimitiveRoot ζ p := by
    refine IsPrimitiveRoot.of_map_of_injective (f := ι) ?_ ι.injective
    rw [hζ, ← Int.cast_one, ZMod.stdAddChar_coe, Int.cast_one, mul_one]
    exact Complex.isPrimitiveRoot_exp p hp.ne_zero
  obtain ⟨e, he, polynomial_rings_eq_lem_5442⟩ := val_fld_6034
  refine ⟨e, he, fun g => ?_⟩
  obtain ⟨C, hC⟩ := matrix_exists_lem_84 hbg e
  obtain ⟨D, hD⟩ := matrix_exists_lem_84 he eg
  have hCD : C * D = 1 := by
    refine Matrix.toLin'.injective (LinearMap.ext fun w => ?_)
    apply hbg.1
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply, one_mulVec, ← mulVec_mulVec, ← hC, ← hD]
  have h_det_hyp_26 : C.det * D.det = 1 := by rw [← det_mul, hCD, det_one]
  set u : ZMod p := (g : Matrix (Fin 2) (Fin 2) (ZMod p)).det with hu
  have hunit : IsUnit u := (Matrix.isUnit_iff_isUnit_det _).mp g.isUnit
  have hcop : u.val.Coprime p := by
    have := ZMod.val_coe_unit_coprime hunit.unit
    rwa [IsUnit.unit_spec] at this
  obtain ⟨σ₀, h_step_hyp_41162⟩ := polynomial_rings_eq_of_discr_prime_lem p hp hd hprim hcop
  obtain ⟨t, g₀, h_step_hyp_49302, hg₀, -⟩ := hact σ₀
  have ht : t = u := by
    rw [h_step_hyp_41162] at h_step_hyp_49302
    exact ZMod.val_injective p (hprim.pow_inj (ZMod.val_lt u) (ZMod.val_lt t) h_step_hyp_49302).symm
  set N := D * (((g₀.1)ᵀ * diagonal ![1, t]) * C) with h_step_hyp_57466
  have hN : ∀ v, schemesCurvesDef_452 W σ₀ (e v) = e (N *ᵥ v) := by
    intro v
    rw [hC, hg₀, abelian_heights_eq_of_matrix_zmod_lem_2, hD, h_step_hyp_57466]
    simp only [mulVec_mulVec]
  have h_det_hyp_86 : N.det = u := by
    rw [h_step_hyp_57466, det_mul, det_mul, det_mul, det_transpose, g₀.2, det_diagonal, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
    rw [ht]
    linear_combination u * h_det_hyp_26
  have h_step_hyp_55616 : IsUnit N.det := h_det_hyp_86 ▸ hunit
  let h : SL(2, ZMod p) := ⟨N⁻¹ * g, by
    rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv', h_det_hyp_86, ← hu]
    exact inv_mul_cancel₀ hunit.ne_zero⟩
  obtain ⟨σ₁, h_step_hyp_15786⟩ := polynomial_rings_eq_lem_5442 h
  refine ⟨σ₁.trans σ₀, fun v => ?_⟩
  rw [abelian_heights_eq_lem_480, h_step_hyp_15786, hN, mulVec_mulVec]
  congr 2
  exact mul_nonsing_inv_cancel_left _ _ h_step_hyp_55616

end Corollaries
