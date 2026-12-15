module
public import Proofs.AbelianHeights.CorollariesTorsionPrimeSpectrumAbs
public import Proofs.AbelianHeights.CorollariesAbelianHeights192Part2
public import Proofs.PolynomialRings.CorollariesPolyIdealSum
public import Proofs.ArtinGalois.CorollariesAbelianHeightsEq
public import Proofs.AbelianHeights.CorollariesZmodPrime32
public import Proofs.MatrixLinear.CorollariesZmodNeZeroPart2
public import Proofs.MatrixLinear.CorollariesZmodMatrixDet
public import Proofs.CoreArithmetic.CorollariesAbsSumLe

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L]

theorem abelian_heights_prop_of_prime_lem_18
    (h_mem_hyp_660 : IsPrimeZmodEqPred4) (h_le_hyp_7008 : IsPrimeZmodExistsPred2) (h_eq_hyp_5290 : IsPrimeZmodNeZeroPred2) (val_fld_4384 : IsPrimeZmodEqPred12)
    (h_step_hyp_20798 : IsPrimeZmodExistsPred22) (h_step_hyp_22306 : IsMvpolyPolySumExistsPred4) (h_step_hyp_9506 : IsMatrixPrimeCardExistsPred) (h_mem_hyp_3164 : IsAbelianHeightsIffPred10)
    (h_mem_hyp_1868 : IsAnalyticOrderEqZeroPred) (matrix_eq_zero_lem_168 : IsAbelianHeightsEqPred250) (h_subset_hyp_124 : MvpolyPolyCoeffStruct14) (h_step_hyp_9322 : PolyIdealHasSumStruct2)
    (h_lt_hyp_898 : PolyIdealHasSumStruct) (h_le_hyp_5894 : MvpolyPolyIdealStruct30)
    {W₁ W₂ : WeierstrassCurve F} (hΔ₁ : W₁.Δ ≠ 0) (h_ne_zero_hyp_408 : W₂.Δ ≠ 0) {p : ℕ} [Fact p.Prime]
    (hp : 1000 ≤ p) {ι : L →+* ℂ} {ζ : L} (hζ : IsPrimitiveRoot ζ p) (P₁ : IsMvpolyPolyInfPlaceExistsPred4 F L W₁ p ι ζ)
    (P₂ : IsMvpolyPolyInfPlaceExistsPred4 F L W₂ p ι ζ) {t : ZMod p} {N A r : ℕ} {b : Fin r → ℍ → ℂ}
    {β : Fin r → ℕ → matrixZmodPrimeDef p} {n : ℕ}
    {m : Matrix (Fin 2) (Fin 2) (ZMod p) → Fin r → Fin r → matrixZmodPrimeDef p}
    {R : Matrix (Fin 2) (Fin 2) (ZMod p) → ℍ → ℍ → ℂ} (hR : ConvexMeasureNs256 t N A r b β n m R)
    (ψ : Matrix (Fin 2) (Fin 2) (ZMod p)) (hψ : ψ.det = t) (ht : t ≠ 0) (ρ : L) (hρ : ι ρ = R ψ P₁.τ P₂.τ) (h_lt_hyp_894 : ρ ≠ 0)
    {w : HeightOneSpectrum (𝓞 L)} {v : HeightOneSpectrum (𝓞 F)} (hwv : IsPrimeSpectrumIdealPrimeSpectrumEqPred w v)
    (h_le_hyp_9886 : valPrimeSpectrumDef_6 v (6 * p : F) = 0)
    (M : ℕ) (hM : M ^ 2 ≤ p) (h₁ : 0 < -valPrimeSpectrumDef_6 v (jInv W₁) ∧ -valPrimeSpectrumDef_6 v (jInv W₁) < M)
    (h₂ : 0 < -valPrimeSpectrumDef_6 v (jInv W₂) ∧ -valPrimeSpectrumDef_6 v (jInv W₂) < M)
    (h_eq_hyp_1154 : ∃ (σ : L ≃ₐ[F] L) (M₁ M₂ : Matrix (Fin 2) (Fin 2) (ZMod p)), IsInertiaAt w σ ∧
      AbelianHeightsOrderNs P₁.e σ M₁ ∧ AbelianHeightsOrderNs P₂.e σ M₂ ∧ (∀ s : ZMod p, M₁ ≠ s • 1) ∧
      IsPrimeSpectrumZmodMatrixExistsPred ψ M₁ M₂) :
    PrimeSpectrumMatrixDetStruct p A N ρ (algebraMap F L (jInv W₁)) (algebraMap F L (jInv W₂)) w
      (primeSpectrumIdealPrimeSpectrumDef (F := F) w * abelianHeightsDef_514 p) := by
  obtain ⟨σ, M₁, M₂, hσ, hM₁, hM₂, hns, hc⟩ := h_eq_hyp_1154
  have hpP : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hpP.pos
  obtain ⟨n₁, hn₁⟩ := Int.eq_ofNat_of_zero_le h₁.1.le
  obtain ⟨n₂, hn₂⟩ := Int.eq_ofNat_of_zero_le h₂.1.le
  have h_lt_hyp_188 : 0 < n₁ := by have := h₁.1; rw [hn₁] at this; exact_mod_cast this
  have h_lt_hyp_2222 : 0 < n₂ := by have := h₂.1; rw [hn₂] at this; exact_mod_cast this
  have h_lt_hyp_820 : n₁ < M := by have := h₁.2; rw [hn₁] at this; exact_mod_cast this
  have h_lt_hyp_1288 : n₂ < M := by have := h₂.2; rw [hn₂] at this; exact_mod_cast this
  have h_lt_hyp_1254 : n₁ ^ 2 < p := lt_of_lt_of_le (Nat.pow_lt_pow_left h_lt_hyp_820 two_ne_zero) hM
  have h_lt_hyp_1578 : n₂ ^ 2 < p := lt_of_lt_of_le (Nat.pow_lt_pow_left h_lt_hyp_1288 two_ne_zero) hM
  have hMp : M ≤ p := le_trans (Nat.le_self_pow two_ne_zero M) hM
  have h_lt_hyp_1274 : n₁ < p := by nlinarith
  have h_lt_hyp_942 : n₂ < p := by nlinarith
  have he : 0 < primeSpectrumIdealPrimeSpectrumDef (F := F) w := w.asIdeal.ramificationIdx_pos (𝓞 F)
  set e := primeSpectrumIdealPrimeSpectrumDef (F := F) w with h_step_hyp_55846
  obtain ⟨K, hK, hsum⟩ := sum_le_lem_1200 hp h_lt_hyp_188 h_lt_hyp_2222 h_lt_hyp_1254 h_lt_hyp_1578
  set Λ : ℝ := (valPrimeSpectrumDef_6 w (n : L) : ℝ) + N * (e * abelianHeightsDef_514 p) with hΛ
  obtain ⟨Ω, _, _, ν, κ, x₁, x₂, g₁, g₂, ε₁, ε₂, r₁, r₂, D₁, hν, hκ, hx₁, hx₂, hg₁, hg₂, hε₁, hε₂,
    h_step_hyp_20992, h_step_hyp_33334, hr, h_le_hyp_11480⟩ := abelian_heights_prop_of_prime_lem_28 h_mem_hyp_660 h_le_hyp_7008 h_eq_hyp_5290 val_fld_4384 h_step_hyp_20798 h_step_hyp_22306 h_step_hyp_9506 h_mem_hyp_3164 h_mem_hyp_1868 matrix_eq_zero_lem_168 h_subset_hyp_124 h_step_hyp_9322
      h_lt_hyp_898 h_le_hyp_5894 hΔ₁ h_ne_zero_hyp_408 hp hζ P₁ P₂ hR ψ hψ ρ hρ hwv h_le_hyp_9886
      ⟨h₁.1, by rw [hn₁]; exact_mod_cast h_lt_hyp_1274⟩ ⟨h₂.1, by rw [hn₂]; exact_mod_cast h_lt_hyp_942⟩
      σ M₁ M₂ hσ hM₁ hM₂ Λ
  set ψ' := g₂⁻¹ * ψ * g₁ with hψ'
  have hdet' : ψ'.det = t := by
    rw [hψ', Matrix.det_mul, Matrix.det_mul, Matrix.det_nonsing_inv, hg₁, hg₂, hψ]
    simp
  have hr₁ : r₁ ≠ 0 := by
    rintro rfl
    apply hns ε₁
    rw [h_step_hyp_20992]
    have h1 : !![(1 : ZMod p), 0; 0, 1] = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h1, mul_one, Matrix.mul_nonsing_inv _ (by rw [hg₁]; exact isUnit_one)]
  have h_step_hyp_15810 : ∀ k : ℕ, 0 < k → k < p → (k : ZMod p) ≠ 0 := by
    intro k hk hkp h
    rw [ZMod.natCast_eq_zero_iff] at h
    exact absurd (Nat.le_of_dvd hk h) (not_le.2 hkp)
  have h_lin_indep_hyp_70 : r₁ * (n₂ : ZMod p) = r₂ * n₁ := by
    rw [hn₁, hn₂] at hr
    simpa using hr
  obtain ⟨h_step_hyp_48100, h_step_hyp_22504⟩ := matrix_linear_prop_of_matrix_det_lem_78 (by omega) hg₁ hg₂ hε₁ hε₂ h_step_hyp_20992 h_step_hyp_33334
    (h_step_hyp_15810 n₁ h_lt_hyp_188 h_lt_hyp_1274) (h_step_hyp_15810 n₂ h_lt_hyp_2222 h_lt_hyp_942) h_lin_indep_hyp_70 hr₁ (hψ ▸ ht) hc
  let f : ℕ → ℕ × ZMod p × ℕ := fun k => (k * n₂, ((k * n₂ : ℕ) : ZMod p) / ψ' 0 0 * ψ' 0 1, k * n₁)
  let s : Finset (ℕ × ZMod p × ℕ) := (Finset.Icc 1 K).image f
  have hf : Set.InjOn f (Finset.Icc 1 K : Set ℕ) := by
    intro k _ k' _ h
    exact Nat.eq_of_mul_eq_mul_right h_lt_hyp_2222 (congrArg Prod.fst h)
  have h_step_hyp_39496 : ∀ z ∈ s, CombinatoricsGraphNs160 ψ' !![(z.1 : ℤ), (z.2.1.val : ℤ); 0, (z.2.2 : ℤ)] := by
    intro z hz
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hz
    exact zmod_prop_of_matrix_det_lem (hdet' ▸ ht) h_step_hyp_48100 h_step_hyp_22504 (Finset.mem_Icc.1 hk).1 h_lt_hyp_188 h_lt_hyp_2222
      (hK k hk).1 (hK k hk).2
  obtain ⟨h_step_hyp_43366, G, -, hcusp⟩ := hR.matrix_linear_le_of_mvpoly_poly_lem_2 ψ' s hdet' h_step_hyp_39496
  set l₁ : ℝ := e * n₁ / p with hl₁
  set l₂ : ℝ := e * n₂ / p with hl₂
  have h_lt_hyp_2264 : 0 < l₁ := by positivity
  have h_lt_hyp_2152 : 0 < l₂ := by positivity
  have h_eq_hyp_6694 : ν x₁ = l₁ := by rw [hx₁, hn₁]; simp [hl₁]; rfl
  have hx₂' : ν x₂ = l₂ := by rw [hx₂, hn₂]; simp [hl₂]; rfl
  have hs : ∀ z ∈ s, (z.1 : ℝ) * l₁ = z.2.2 * l₂ := by
    intro z hz
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hz
    simp only [f, hl₁, hl₂]
    push_cast
    ring
  obtain ⟨D₂, h_le_hyp_440⟩ := sum_le_of_prime_zmod_lem_4 ν κ hκ h_lt_hyp_2264 h_lt_hyp_2152 h_eq_hyp_6694 hx₂' h_step_hyp_43366 G N s hs
  set D := max D₁ D₂
  set g : ℕ → ℕ → matrixZmodPrimeDef p := fun a b => MvPowerSeries.coeff
    (Finsupp.single 0 a + Finsupp.single 1 b) (G * ∏ z ∈ s, (MvPowerSeries.X 1 ^ z.2.2 -
      MvPowerSeries.C (h_step_hyp_43366 ^ z.2.1.val) * MvPowerSeries.X 0 ^ z.1) ^ N) with hg
  have h_step_hyp_56414 : primeDef_46 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D =
      (n : Ω) * primeDef_46 κ g x₁ x₂ D := by
    unfold primeDef_46
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    have h := hcusp (Finsupp.single 0 a + Finsupp.single 1 b)
    simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, ite_true, one_ne_zero,
      zero_ne_one, ite_false, add_zero, zero_add] at h
    dsimp only [g]
    rw [h, map_mul, map_natCast]
    ring
  have prop_fld_1452 : (n : L) ≠ 0 := by exact_mod_cast hR.pos.2.ne'
  have h_step_hyp_37446 : ν (algebraMap L Ω (n : L)) = ((valPrimeSpectrumDef_6 w (n : L) : ℝ) : WithTop ℝ) := hν _ prop_fld_1452
  have hT : (((valPrimeSpectrumDef_6 w (n : L) : ℝ) + N * (e * abelianHeightsDef_514 p) : ℝ) : WithTop ℝ) ≤
      ν (primeDef_46 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D) := by
    rw [h_step_hyp_56414, AddValuation.map_mul, ← map_natCast (algebraMap L Ω), h_step_hyp_37446, WithTop.coe_add]
    refine add_le_add le_rfl (le_trans ?_ (h_le_hyp_440 D (le_max_right _ _)))
    refine WithTop.coe_le_coe.2 ?_
    have hsum' : ∑ z ∈ s, (z.1 : ℝ) * l₁ = e * ∑ k ∈ Finset.Icc 1 K, (k : ℝ) * n₂ * n₁ / p := by
      rw [Finset.sum_image hf, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [f, hl₁]
      push_cast
      ring
    rw [hsum']
    have matrix_linear_eq_zero_lem_1192 : (0 : ℝ) ≤ e := by positivity
    unfold abelianHeightsDef_514
    have := mul_le_mul_of_nonneg_left hsum matrix_linear_eq_zero_lem_1192
    have hN : (0 : ℝ) ≤ N := by positivity
    nlinarith [mul_le_mul_of_nonneg_left this hN]
  have hX := AddValuation.map_add ν
    (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A -
      primeDef_46 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D)
    (primeDef_46 κ (fun a b => ∑ i, ∑ i', m ψ' i i' * β i a * β i' b) x₁ x₂ D)
  rw [sub_add_cancel] at hX
  have h_step_hyp_48318 : ((Λ : ℝ) : WithTop ℝ) ≤ ν (algebraMap L Ω ((n : L) * ρ) * x₁ ^ A * x₂ ^ A) :=
    le_trans (le_min (h_le_hyp_11480 D (le_max_left _ _)) hT) hX
  rw [AddValuation.map_mul, AddValuation.map_mul, AddValuation.map_pow, AddValuation.map_pow,
    map_mul, AddValuation.map_mul, h_step_hyp_37446, hν ρ h_lt_hyp_894, h_eq_hyp_6694, hx₂'] at h_step_hyp_48318
  have key : Λ ≤ (valPrimeSpectrumDef_6 w (n : L) : ℝ) + valPrimeSpectrumDef_6 w ρ + A * l₁ + A * l₂ := by
    rw [← WithTop.coe_nsmul, ← WithTop.coe_nsmul, ← WithTop.coe_add, ← WithTop.coe_add,
      ← WithTop.coe_add, WithTop.coe_le_coe, nsmul_eq_mul, nsmul_eq_mul] at h_step_hyp_48318
    exact h_step_hyp_48318
  unfold PrimeSpectrumMatrixDetStruct primeSpectrumPrimeSpectrumDef_8
  rw [abelian_heights_eq_of_prime_spectrum_lem_44 hwv, abelian_heights_eq_of_prime_spectrum_lem_44 hwv]
  have hv₁ : valPrimeSpectrumDef_6 v (jInv W₁) = -(n₁ : ℤ) := by omega
  have hv₂ : valPrimeSpectrumDef_6 v (jInv W₂) = -(n₂ : ℤ) := by omega
  rw [hv₁, hv₂]
  have hm₁ : min 0 (((e : ℤ) * -(n₁ : ℤ) : ℤ) : ℝ) = -(e * n₁ : ℝ) := by
    push_cast
    rw [min_eq_right (by nlinarith [he, h_lt_hyp_188])]
    ring
  have hm₂ : min 0 (((e : ℤ) * -(n₂ : ℤ) : ℤ) : ℝ) = -(e * n₂ : ℝ) := by
    push_cast
    rw [min_eq_right (by nlinarith [he, h_lt_hyp_2222])]
    ring
  rw [hm₁, hm₂]
  rw [hΛ, hl₁, hl₂] at key
  have hA : (A : ℝ) / p * (-(e * n₁ : ℝ) + -(e * n₂)) = -(A * (e * n₁ / p) + A * (e * n₂ / p)) := by
    field_simp
    ring
  rw [hA]
  linarith

end Corollaries
