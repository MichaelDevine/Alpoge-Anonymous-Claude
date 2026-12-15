module
public import Proofs.AbelianHeights.CorollariesTorsionPrimeSpectrumAbs
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.ArtinGalois.CorollariesArtinGaloisPrime
public import Proofs.AbelianHeights.CorollariesHelpersAbelianHeightsEqPart2

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

section Order

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private theorem abelian_heights_eq_lem_2696 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    valPrimeSpectrumDef_6 w (x * y) = valPrimeSpectrumDef_6 w x + valPrimeSpectrumDef_6 w y := by
  unfold valPrimeSpectrumDef_6
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private theorem abelian_heights_eq_lem_2618 (x : L) (k : ℤ) : valPrimeSpectrumDef_6 w (x ^ k) = k * valPrimeSpectrumDef_6 w x := by
  unfold valPrimeSpectrumDef_6
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul]
  ring

private theorem val_iff_lem_382 (x : L) : valPrimeSpectrumDef_6 w x⁻¹ = -valPrimeSpectrumDef_6 w x := by
  simpa using abelian_heights_eq_lem_2618 w x (-1)

private theorem val_iff_lem_412 {x : L} (hx : x ≠ 0) : 0 ≤ valPrimeSpectrumDef_6 w x ↔ w.valuation L x ≤ 1 := by
  unfold valPrimeSpectrumDef_6
  rw [neg_nonneg, ← WithZero.exp_le_exp, WithZero.exp_log ((Valuation.ne_zero_iff _).2 hx),
    WithZero.exp_zero]

private theorem sum_prod_mem_lem_44 (s : Finset L) (hs : ∀ x ∈ s, x ≠ 0) :
    valPrimeSpectrumDef_6 w (∏ x ∈ s, x) = ∑ x ∈ s, valPrimeSpectrumDef_6 w x := by
  induction s using Finset.induction_on with
  | empty => simp [valPrimeSpectrumDef_6]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      abelian_heights_eq_lem_2696 w (hs a (Finset.mem_insert_self a s))
        (Finset.prod_ne_zero_iff.2 fun x hx => hs x (Finset.mem_insert_of_mem hx)),
      ih fun x hx => hs x (Finset.mem_insert_of_mem hx)]

end Order
section Inertia

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]

private theorem IsInertiaAt.deriv_val_exists_lem {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt w σ) {x : L} (hx : w.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  have h : σ x = x + (σ x - x) := by ring
  rw [h]
  exact Valuation.map_add_le _ hx (hσ x hx).le

private theorem IsInertiaAt.val_lt_lem_134 {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt w σ) {x : L} (hx : w.valuation L x < 1) : w.valuation L (σ x) < 1 := by
  have h : σ x = x + (σ x - x) := by ring
  rw [h]
  exact Valuation.map_add_lt _ hx (hσ x hx.le)

private theorem IsInertiaAt.mul {w : HeightOneSpectrum (𝓞 L)} {σ τ : L ≃ₐ[F] L}
    (hσ : IsInertiaAt w σ) (hτ : IsInertiaAt w τ) : IsInertiaAt w (σ * τ) := by
  intro x hx
  have h : (σ * τ) x - x = σ (τ x - x) + (σ x - x) := by
    rw [AlgEquiv.mul_apply, map_sub]
    ring
  rw [h]
  exact Valuation.map_add_lt _ (hσ.val_lt_lem_134 (hτ x hx)) (hσ x hx)

private theorem prime_spectrum_eq_lem_18 (w : HeightOneSpectrum (𝓞 L)) : IsInertiaAt w (1 : L ≃ₐ[F] L) :=
  fun x _ => by simp

private def primeSpectrumDef_12 [FiniteDimensional F L] (w : HeightOneSpectrum (𝓞 L)) : Subgroup (L ≃ₐ[F] L) where
  carrier := {σ | IsInertiaAt w σ}
  one_mem' := prime_spectrum_eq_lem_18 w
  mul_mem' hσ hτ := IsInertiaAt.mul hσ hτ
  inv_mem' := by
    intro σ hσ
    have deriv_coeff_nat_deg_le_lem_6 : ∀ n : ℕ, IsInertiaAt w (σ ^ n) := by
      intro n
      induction n with
      | zero => exact prime_spectrum_eq_lem_18 w
      | succ n ih => rw [pow_succ]; exact ih.mul hσ
    have h : σ ^ (orderOf σ - 1) = σ⁻¹ := by
      rw [← mul_eq_one_iff_eq_inv, ← pow_succ, Nat.sub_add_cancel (orderOf_pos σ),
        pow_orderOf_eq_one]
    show IsInertiaAt w σ⁻¹
    rw [← h]
    exact deriv_coeff_nat_deg_le_lem_6 _

private theorem abelian_heights_eq_of_prime_spectrum_val_lem_2 {w : HeightOneSpectrum (𝓞 L)} {τ : L ≃ₐ[F] L}
    (hτ : ∀ x : L, w.valuation L x ≤ 1 → w.valuation L (τ x) ≤ 1) {ϖ : L}
    (hϖ : valPrimeSpectrumDef_6 w ϖ = 1) {x : L} (hx : x ≠ 0) : valPrimeSpectrumDef_6 w (τ x) = valPrimeSpectrumDef_6 w x * valPrimeSpectrumDef_6 w (τ ϖ) := by
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := by
    rintro rfl
    simp [valPrimeSpectrumDef_6] at hϖ
  have core_arithmetic_exists_lem_758 : ϖ ^ valPrimeSpectrumDef_6 w x ≠ 0 := zpow_ne_zero _ h_ne_zero_hyp_1776
  set u := x * (ϖ ^ valPrimeSpectrumDef_6 w x)⁻¹ with h_step_hyp_27284
  have hu0 : u ≠ 0 := mul_ne_zero hx (inv_ne_zero core_arithmetic_exists_lem_758)
  have h_ne_zero_hyp_1944 : τ u ≠ 0 := by simpa using hu0
  have hu : valPrimeSpectrumDef_6 w u = 0 := by
    rw [abelian_heights_eq_lem_2696 w hx (inv_ne_zero core_arithmetic_exists_lem_758), val_iff_lem_382, abelian_heights_eq_lem_2618, hϖ]
    ring
  have h_step_hyp_13324 : valPrimeSpectrumDef_6 w (τ u) = 0 := by
    have h1 : 0 ≤ valPrimeSpectrumDef_6 w (τ u) :=
      (val_iff_lem_412 w h_ne_zero_hyp_1944).2 (hτ u ((val_iff_lem_412 w hu0).1 hu.ge))
    have hu' : valPrimeSpectrumDef_6 w u⁻¹ = 0 := by rw [val_iff_lem_382, hu, neg_zero]
    have h2 : 0 ≤ valPrimeSpectrumDef_6 w (τ u⁻¹) :=
      (val_iff_lem_412 w (by simpa using hu0)).2
        (hτ _ ((val_iff_lem_412 w (inv_ne_zero hu0)).1 hu'.ge))
    rw [map_inv₀, val_iff_lem_382] at h2
    omega
  have hx' : x = u * ϖ ^ valPrimeSpectrumDef_6 w x := by
    rw [h_step_hyp_27284, mul_assoc, inv_mul_cancel₀ core_arithmetic_exists_lem_758, mul_one]
  conv_lhs => rw [hx']
  rw [map_mul, map_zpow₀, abelian_heights_eq_lem_2696 w h_ne_zero_hyp_1944 (zpow_ne_zero _ (by simpa using h_ne_zero_hyp_1776)), h_step_hyp_13324,
    abelian_heights_eq_lem_2618]
  ring

private theorem abelian_heights_eq_of_prime_spectrum_lem_10 [FiniteDimensional F L] {w : HeightOneSpectrum (𝓞 L)} {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ primeSpectrumDef_12 w) (x : L) : valPrimeSpectrumDef_6 w (σ x) = valPrimeSpectrumDef_6 w x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  obtain ⟨ϖ, h_val_hyp_154⟩ := w.valuation_exists_uniformizer L
  have hϖ : valPrimeSpectrumDef_6 w ϖ = 1 := by simp [valPrimeSpectrumDef_6, h_val_hyp_154]
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := by
    rintro rfl
    simp [valPrimeSpectrumDef_6] at hϖ
  have hσ' : IsInertiaAt w σ⁻¹ := (primeSpectrumDef_12 w).inv_mem hσ
  have hc : valPrimeSpectrumDef_6 w (σ ϖ) * valPrimeSpectrumDef_6 w (σ⁻¹ ϖ) = 1 := by
    have h := abelian_heights_eq_of_prime_spectrum_val_lem_2 (τ := σ⁻¹) (fun y hy => hσ'.deriv_val_exists_lem hy) hϖ
      (x := σ ϖ) (by simpa using h_ne_zero_hyp_1776)
    rw [← AlgEquiv.mul_apply, inv_mul_cancel, AlgEquiv.one_apply, hϖ] at h
    exact h.symm
  have hc0 : 0 ≤ valPrimeSpectrumDef_6 w (σ ϖ) :=
    (val_iff_lem_412 w (by simpa using h_ne_zero_hyp_1776)).2
      ((show IsInertiaAt w σ from hσ).deriv_val_exists_lem ((val_iff_lem_412 w h_ne_zero_hyp_1776).1 (by omega)))
  have hc1 : valPrimeSpectrumDef_6 w (σ ϖ) = 1 := Int.eq_one_of_mul_eq_one_right hc0 hc
  rw [abelian_heights_eq_of_prime_spectrum_val_lem_2 (fun y hy => (show IsInertiaAt w σ from hσ).deriv_val_exists_lem hy) hϖ hx, hc1,
    mul_one]

end Inertia
section Torsion

variable {F L : Type} [Field F] [Field L] [Algebra F L] {W : WeierstrassCurve F} {p : ℕ}

private theorem AbelianHeightsOrderNs.abelian_heights_eq_of_matrix_inj_lem
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    {σ : L ≃ₐ[F] L} {M M' : Matrix (Fin 2) (Fin 2) (ZMod p)} (h : AbelianHeightsOrderNs e σ M)
    (h' : AbelianHeightsOrderNs e σ M') : M = M' := by
  have core_arithmetic_eq_lem_15176 : ∀ v, M.mulVec v = M'.mulVec v := fun v => he ((h v).symm.trans (h' v))
  ext i j
  simpa [Matrix.mulVec_single_one] using congrFun (core_arithmetic_eq_lem_15176 (Pi.single j 1)) i

private theorem artin_galois_prop_of_zmod_lem_8 (e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point) :
    AbelianHeightsOrderNs e (1 : L ≃ₐ[F] L) 1 := by
  intro v
  rw [Matrix.one_mulVec]
  generalize e v = P
  cases P <;> rfl

private theorem AbelianHeightsOrderNs.mul {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point}
    {σ τ : L ≃ₐ[F] L} {M N : Matrix (Fin 2) (Fin 2) (ZMod p)} (hσ : AbelianHeightsOrderNs e σ M)
    (hτ : AbelianHeightsOrderNs e τ N) : AbelianHeightsOrderNs e (σ * τ) (M * N) := by
  intro v
  have hc : ((σ * τ : L ≃ₐ[F] L) : L →ₐ[F] L) = (σ : L →ₐ[F] L).comp (τ : L →ₐ[F] L) :=
    AlgHom.ext fun _ => rfl
  rw [hc, ← WeierstrassCurve.Affine.Point.map_map, hτ v, hσ, Matrix.mulVec_mulVec]

private theorem matrix_zmod_prop_of_prime_lem [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (matrix_linear_eq_zero_lem_1192 : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    ∃ M : Matrix (Fin 2) (Fin 2) (ZMod p), AbelianHeightsOrderNs e σ M := by
  set φ := WeierstrassCurve.Affine.Point.map (W' := W) (σ : L →ₐ[F] L)
  have hmem : ∀ v, φ (e v) ∈ e.range := by
    intro v
    refine matrix_linear_eq_zero_lem_1192 _ ?_
    have core_arithmetic_eq_lem_15176 : p • v = 0 := by
      ext i
      simp
    rw [← map_nsmul, ← map_nsmul, core_arithmetic_eq_lem_15176, map_zero, map_zero]
  choose g hg using hmem
  have matrix_linear_le_lem_250 : ∀ a b, g (a + b) = g a + g b := by
    intro a b
    apply he
    rw [hg, map_add, map_add, map_add, hg, hg]
  let f : (Fin 2 → ZMod p) →+ (Fin 2 → ZMod p) :=
    { toFun := g
      map_zero' := he (by rw [hg, map_zero, map_zero])
      map_add' := matrix_linear_le_lem_250 }
  refine ⟨LinearMap.toMatrix' (f.toZModLinearMap p), fun v => ?_⟩
  rw [LinearMap.toMatrix'_mulVec]
  exact (hg v).symm

private noncomputable def matrixZmodPrimeDef_6 [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (matrix_linear_eq_zero_lem_1192 : ∀ T, p • T = 0 → T ∈ e.range) : (L ≃ₐ[F] L) →* (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun σ => (matrix_zmod_prop_of_prime_lem he matrix_linear_eq_zero_lem_1192 σ).choose
      map_one' := (matrix_zmod_prop_of_prime_lem he matrix_linear_eq_zero_lem_1192 1).choose_spec.abelian_heights_eq_of_matrix_inj_lem he
        (artin_galois_prop_of_zmod_lem_8 e)
      map_mul' := fun σ τ => (matrix_zmod_prop_of_prime_lem he matrix_linear_eq_zero_lem_1192 (σ * τ)).choose_spec.abelian_heights_eq_of_matrix_inj_lem he
        ((matrix_zmod_prop_of_prime_lem he matrix_linear_eq_zero_lem_1192 σ).choose_spec.mul
          (matrix_zmod_prop_of_prime_lem he matrix_linear_eq_zero_lem_1192 τ).choose_spec) }

private theorem matrix_zmod_prop_of_prime_inj_lem [Fact p.Prime]
    {e : (Fin 2 → ZMod p) →+ (W.baseChange L).toAffine.Point} (he : Function.Injective e)
    (matrix_linear_eq_zero_lem_1192 : ∀ T, p • T = 0 → T ∈ e.range) (σ : L ≃ₐ[F] L) :
    AbelianHeightsOrderNs e σ (matrixZmodPrimeDef_6 he matrix_linear_eq_zero_lem_1192 σ : Matrix (Fin 2) (Fin 2) (ZMod p)) :=
  (matrix_zmod_prop_of_prime_lem he matrix_linear_eq_zero_lem_1192 σ).choose_spec

end Torsion
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem abelian_heights_prop_of_prime_lem_50
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_eq_hyp_5290 : IsPrimeZmodNeZeroPred2) (val_fld_4384 : IsPrimeZmodEqPred12)
    (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10)
    (h_mem_hyp_1868 : IsAnalyticOrderEqZeroPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_step_hyp_34676 : IsPrimeZmodExistsPred10) (h_subset_hyp_124 : MvpolyPolyCoeffStruct14)
    (h_step_hyp_9322 : PolyIdealHasSumStruct2) (h_lt_hyp_898 : PolyIdealHasSumStruct) (h_le_hyp_5894 : MvpolyPolyIdealStruct30)
    {W : WeierstrassCurve F} (hΔ : W.Δ ≠ 0) {p : ℕ} [Fact p.Prime] (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L}
    (hζ : IsPrimitiveRoot ζ p) (P : IsMvpolyPolyInfPlaceExistsPred4 F L W p ι ζ) {w : HeightOneSpectrum (𝓞 L)}
    {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v) (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    (core_arithmetic_eq_lem_15176 : 0 < -valPrimeSpectrumDef_6 v (jInv W) ∧ -valPrimeSpectrumDef_6 v (jInv W) < p) :
    ∃ (σ : L ≃ₐ[F] L) (M : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt w σ ∧
      AbelianHeightsOrderNs P.e σ M ∧ orderOf M = p := by
  obtain ⟨y, hy0, h_step_hyp_2858, m, hm, h_step_hyp_56996⟩ := abelian_heights_prop_of_prime_lem_24 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798
    h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_step_hyp_34676 h_subset_hyp_124 h_step_hyp_9322 h_lt_hyp_898 h_le_hyp_5894 hΔ hp hζ P hwv h_le_hyp_9886 core_arithmetic_eq_lem_15176
  by_contra coeff_ne_zero_of_val_lem
  set I := primeSpectrumDef_12 (F := F) w with hI
  set ρ := (matrixZmodPrimeDef_6 P.inj_eq_lem_460 P.prop_fld_1518).comp I.subtype with hρ
  have hcard : ¬ p ∣ Nat.card ρ.range := by
    intro hd
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card' p hd
    obtain ⟨σ, hσ⟩ := g.2
    have h_step_hyp_30152 : orderOf ((ρ σ : (Matrix (Fin 2) (Fin 2) (ZMod p))ˣ) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) = p := by
      rw [orderOf_units, hσ, Subgroup.orderOf_coe, hg]
    exact coeff_ne_zero_of_val_lem ⟨σ, _, σ.2, matrix_zmod_prop_of_prime_inj_lem P.inj_eq_lem_460 P.prop_fld_1518 (σ : L ≃ₐ[F] L),
      h_step_hyp_30152⟩
  have det_exists_lem_30 : ρ.ker ≤ MulAction.stabilizer I y := by
    intro σ hσ
    rw [MulAction.mem_stabilizer_iff]
    have h1 : (matrixZmodPrimeDef_6 P.inj_eq_lem_460 P.prop_fld_1518 (σ : L ≃ₐ[F] L) :
        Matrix (Fin 2) (Fin 2) (ZMod p)) = 1 := by
      rw [MonoidHom.mem_ker] at hσ
      exact congrArg Units.val hσ
    have h2 := matrix_zmod_prop_of_prime_inj_lem P.inj_eq_lem_460 P.prop_fld_1518 (σ : L ≃ₐ[F] L)
    rw [h1] at h2
    exact h_step_hyp_2858 _ h2
  have hk : ¬ p ∣ (MulAction.orbit I y).ncard := by
    rw [← MulAction.index_stabilizer]
    exact fun h => hcard ((Subgroup.index_ker ρ) ▸ h.trans (Subgroup.index_dvd_of_le det_exists_lem_30))
  have hfin : (MulAction.orbit I y).Finite := Set.finite_range fun g : I => g • y
  set s := hfin.toFinset with h_step_hyp_21154
  have hmem : ∀ x, x ∈ s ↔ ∃ g : I, (g : L ≃ₐ[F] L) y = x := by
    intro x
    rw [Set.Finite.mem_toFinset, MulAction.mem_orbit_iff]
    rfl
  have hs : ∀ x ∈ s, x ≠ 0 ∧ valPrimeSpectrumDef_6 w x = valPrimeSpectrumDef_6 w y := by
    intro x hx
    obtain ⟨g, rfl⟩ := (hmem x).1 hx
    exact ⟨by simpa using hy0, abelian_heights_eq_of_prime_spectrum_lem_10 g.2 y⟩
  have h_step_hyp_34020 : valPrimeSpectrumDef_6 w (∏ x ∈ s, x) = s.card * valPrimeSpectrumDef_6 w y := by
    rw [sum_prod_mem_lem_44 w s fun x hx => (hs x hx).1, Finset.sum_congr rfl fun x hx => (hs x hx).2,
      Finset.sum_const, nsmul_eq_mul]
  have hfix : ∀ σ ∈ I, σ (∏ x ∈ s, x) = ∏ x ∈ s, x := by
    intro σ hσ
    rw [map_prod]
    refine Finset.prod_nbij' (fun x => σ x) (fun x => σ.symm x) ?_ ?_ ?_ ?_ fun _ _ => rfl
    · intro x hx
      obtain ⟨g, rfl⟩ := (hmem x).1 hx
      exact (hmem _).2 ⟨⟨σ, hσ⟩ * g, rfl⟩
    · intro x hx
      obtain ⟨g, rfl⟩ := (hmem x).1 hx
      exact (hmem _).2 ⟨⟨σ, hσ⟩⁻¹ * g, rfl⟩
    · intro x _
      simp
    · intro x _
      simp
  have hN : 0 < primeSpectrumIdealPrimeSpectrumDef (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  have h_dvd_hyp_104 : ¬ (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℤ) ∣ valPrimeSpectrumDef_6 w (∏ x ∈ s, x) := by
    rw [h_step_hyp_34020]
    rintro ⟨t, ht⟩
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    have h1 : (primeSpectrumIdealPrimeSpectrumDef (F := F) w : ℤ) * (s.card * m) =
        primeSpectrumIdealPrimeSpectrumDef (F := F) w * (p * t) := by
      linear_combination (-(s.card : ℤ)) * h_step_hyp_56996 + (p : ℤ) * ht
    have h2 := mul_left_cancel₀ (by exact_mod_cast hN.ne') h1
    rcases hpz.dvd_or_dvd ⟨t, h2⟩ with h3 | h3
    · rw [← Set.ncard_eq_toFinset_card _ hfin] at h3
      exact hk (Int.natCast_dvd_natCast.mp h3)
    · exact hm h3
  obtain ⟨σ, hσ, h_step_hyp_25610⟩ := artin_galois_prop_of_prime_spectrum_galois_lem_8 hwv _ h_dvd_hyp_104
  exact h_step_hyp_25610 (hfix σ hσ)

end Corollaries
