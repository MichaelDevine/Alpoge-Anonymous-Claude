module
public import Proofs.CombinatoricsGraph.ConvexMeasureNs62PolynomialRingsEq
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsNe
public import Proofs.AbelianHeights.ConvexMeasureNs62ZmodIff64
public import Proofs.AbelianHeights.CorollariesNonsingularComplexAnalyticEq
public import Proofs.AbelianHeights.CorollariesSumZmodEq
public import Proofs.CoreArithmetic.CorollariesMatrixCardZmod
public import Proofs.ComplexAnalytic.CorollariesComplexAnalyticEq

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open WeierstrassCurve.Affine
open scoped MatrixGroups Classical

private noncomputable def abelianHeightsDef_402 (L L' : PeriodPair) {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) : L.lattice ≃ L'.lattice where
  toFun l := ⟨c * l, (h _).2 (by rw [inv_mul_cancel_left₀ hc]; exact l.2)⟩
  invFun l := ⟨c⁻¹ * l, (h _).1 l.2⟩
  left_inv l := Subtype.ext (inv_mul_cancel_left₀ hc _)
  right_inv l := Subtype.ext (mul_inv_cancel_left₀ hc _)

private lemma abelian_heights_eq_lem_2038 {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) (n : ℕ) : L'.G n = (c ^ n)⁻¹ * L.G n := by
  rw [PeriodPair.G, PeriodPair.G, ← (abelianHeightsDef_402 L L' hc h).tsum_eq, ← tsum_mul_left]
  congr with l
  change ((c * l : ℂ) ^ n)⁻¹ = (c ^ n)⁻¹ * ((l : ℂ) ^ n)⁻¹
  rw [mul_pow, mul_inv]

private lemma abelian_heights_eq_lem_1398 {L L' : PeriodPair} {c : ℂ} (hc : c ≠ 0)
    (h : ∀ z, z ∈ L'.lattice ↔ c⁻¹ * z ∈ L.lattice) (z : ℂ) :
    L'.weierstrassP (c * z) = (c ^ 2)⁻¹ * L.weierstrassP z := by
  rw [PeriodPair.weierstrassP, PeriodPair.weierstrassP, ← (abelianHeightsDef_402 L L' hc h).tsum_eq,
    ← tsum_mul_left]
  congr with l
  change 1 / (c * z - c * l) ^ 2 - 1 / (c * l) ^ 2 = (c ^ 2)⁻¹ * (1 / (z - l) ^ 2 - 1 / (l : ℂ) ^ 2)
  rw [← mul_sub, mul_pow, mul_pow, one_div, one_div, one_div, one_div, mul_inv, mul_inv, mul_sub]

private lemma abelian_heights_eq_of_zmod_lem_26 {V : WeierstrassCurve ℂ} {Λ : PeriodPair} {c : ℂ}
    {σ : ℍ} (p : ℕ) (hΛ : IsAbelianHeightsEqPred336 V Λ) (hc : c ≠ 0)
    (h_card_le_hyp_218 : ∀ z, z ∈ Λ.lattice ↔ ∃ ω ∈ (abelianHeightsDef_192 σ).lattice, z = c * ω) (u : Fin 2 → ZMod p) :
    absZmodDef_24 0 p u σ = V.c₄ * V.c₆ / V.Δ * (abelianHeightsDef_220 V Λ (c * polynomialRingsDef_88 p u σ) + V.b₂ / 12) := by
  have h : ∀ z, z ∈ Λ.lattice ↔ c⁻¹ * z ∈ (abelianHeightsDef_192 σ).lattice := fun z => by
    rw [h_card_le_hyp_218]
    refine ⟨?_, fun hz => ⟨_, hz, (mul_inv_cancel_left₀ hc z).symm⟩⟩
    rintro ⟨ω, hω, rfl⟩
    rwa [inv_mul_cancel_left₀ hc]
  have hg₂ : Λ.g₂ = (c ^ 4)⁻¹ * (abelianHeightsDef_192 σ).g₂ := by
    rw [PeriodPair.g₂, PeriodPair.g₂, abelian_heights_eq_lem_2038 hc h]
    ring
  have hg₃ : Λ.g₃ = (c ^ 6)⁻¹ * (abelianHeightsDef_192 σ).g₃ := by
    rw [PeriodPair.g₃, PeriodPair.g₃, abelian_heights_eq_lem_2038 hc h]
    ring
  have h₄ : V.c₄ = (c ^ 4)⁻¹ * abelianHeightsDef_246 σ := by
    have h₁ := hΛ.1
    rw [hg₂] at h₁
    rw [abelianHeightsDef_246]
    linear_combination (-12 : ℂ) * h₁
  have h₆ : V.c₆ = (c ^ 6)⁻¹ * abelianHeightsDef_328 σ := by
    have h₁ := hΛ.2
    rw [hg₃] at h₁
    rw [abelianHeightsDef_328]
    linear_combination (-216 : ℂ) * h₁
  have hΔ : V.Δ = (c ^ 12)⁻¹ * abelianHeightsDef_74 σ := by
    have hr := V.c_relation
    rw [h₄, h₆] at hr
    rw [abelianHeightsDef_74]
    linear_combination (1 / 1728 : ℂ) * hr
  have hx : abelianHeightsDef_220 V Λ (c * polynomialRingsDef_88 p u σ) + V.b₂ / 12 = (c ^ 2)⁻¹ * zmodZmodDef_50 p u σ := by
    rw [abelianHeightsDef_220, sub_add_cancel, abelian_heights_eq_lem_1398 hc h, zmodZmodDef_50]
  have hk : (c ^ 12)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero _ hc)
  rw [h₄, h₆, hΔ, hx]
  rw [show (c ^ 4)⁻¹ * abelianHeightsDef_246 σ * ((c ^ 6)⁻¹ * abelianHeightsDef_328 σ) / ((c ^ 12)⁻¹ * abelianHeightsDef_74 σ) *
      ((c ^ 2)⁻¹ * zmodZmodDef_50 p u σ) =
      (c ^ 12)⁻¹ * (abelianHeightsDef_246 σ * abelianHeightsDef_328 σ * zmodZmodDef_50 p u σ) / ((c ^ 12)⁻¹ * abelianHeightsDef_74 σ) by ring,
    mul_div_mul_left _ _ hk]
  rfl

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem abelian_heights_prop_lem_736 (f : Frame W p L) (hj : jInv W ≠ 0) (hj' : jInv W ≠ 1728)
    (hp : 1000 ≤ p) (s : L ≃ₐ[ℚ] L) (a : F →+* L) (τ : ℂ ≃+* ℂ) (hτ : ∀ x, τ (f.ι x) = f.ι (s x))
    {Λ₁ Λ₂ : PeriodPair} {c₁ c₂ : ℂ} (h_step_hyp_27026 : IsAbelianHeightsEqPred336 (W.map (f.ι.comp a)) Λ₁) (hc₁ : c₁ ≠ 0)
    (h_iff_hyp_76 : ∀ z, z ∈ Λ₁.lattice ↔ ∃ ω ∈ (abelianHeightsDef_192 (f.τ a)).lattice, z = c₁ * ω)
    (h_step_hyp_48482 : IsAbelianHeightsEqPred336 (W.map (f.ι.comp ((s : L →+* L).comp a))) Λ₂) (hc₂ : c₂ ≠ 0)
    (h_iff_hyp_6 : ∀ z, z ∈ Λ₂.lattice ↔ ∃ ω ∈ (abelianHeightsDef_192 (f.τ ((s : L →+* L).comp a))).lattice, z = c₂ * ω)
    (h : (W.map (f.ι.comp a)).map (τ : ℂ →+* ℂ) = W.map (f.ι.comp ((s : L →+* L).comp a))) :
    ∃ ε : ZMod p, (ε = 1 ∨ ε = -1) ∧ ∀ v,
      IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h (matrixMatrixDef_236 (W.map (f.ι.comp a)) Λ₁ (c₁ * polynomialRingsDef_88 p v (f.τ a))) =
        matrixMatrixDef_236 (W.map (f.ι.comp ((s : L →+* L).comp a))) Λ₂
          (c₂ * polynomialRingsDef_88 p ((ε • f.S s a) *ᵥ v) (f.τ ((s : L →+* L).comp a))) := by
  set b := (s : L →+* L).comp a
  set h_step_hyp_62816 := W.map (f.ι.comp a)
  set CoreArithmeticNs632 := W.map (f.ι.comp b) with h_step_hyp_44912
  have hF := deriv_eq_lem_500
  obtain ⟨e₁, he₁, h_step_hyp_16872⟩ := zmod_eq_of_prime_lem_44 (f.τ a) p h_step_hyp_27026 hc₁ h_iff_hyp_76
  obtain ⟨e₂, he₂, h_step_hyp_44054⟩ := zmod_eq_of_prime_lem_44 (f.τ b) p h_step_hyp_48482 hc₂ h_iff_hyp_6
  have hΔ : W.Δ ≠ 0 := fun h₀ => hj (by simp [jInv, h₀])
  have h₄ : W.c₄ ≠ 0 := fun h₀ => hj (by simp [jInv, h₀])
  have h₆ : W.c₆ ≠ 0 := fun h₀ => hj' (by
    rw [jInv, div_eq_iff hΔ]
    linear_combination (-1 : F) * W.c_relation + W.c₆ * h₀)
  have hK : CoreArithmeticNs632.c₄ * CoreArithmeticNs632.c₆ / CoreArithmeticNs632.Δ ≠ 0 := by
    rw [h_step_hyp_44912, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_Δ]
    exact div_ne_zero (mul_ne_zero ((map_ne_zero _).2 h₄) ((map_ne_zero _).2 h₆))
      ((map_ne_zero _).2 hΔ)
  have diff_det_eq_of_matrix_lem_6 : (f.S s a).det ≠ 0 := by
    intro h₀
    have h₁ := f.det s a
    rw [h₀, ZMod.val_zero, pow_zero] at h₁
    exact f.root.ne_one (Fact.out : p.Prime).one_lt (s.injective (h₁.trans (map_one s).symm))
  have hX : ∀ v, (τ : ℂ →+* ℂ) (abelianHeightsDef_220 h_step_hyp_62816 Λ₁ (c₁ * polynomialRingsDef_88 p v (f.τ a))) =
      abelianHeightsDef_220 CoreArithmeticNs632 Λ₂ (c₂ * polynomialRingsDef_88 p (f.S s a *ᵥ v) (f.τ b)) := by
    intro v
    have key : τ (absZmodDef_24 0 p v (f.τ a)) = absZmodDef_24 0 p (f.S s a *ᵥ v) (f.τ b) := by
      rw [← f.prop_fld_1828, hτ, f.core_arithmetic_eq_lem_24108, f.prop_fld_1828]
    rw [abelian_heights_eq_of_zmod_lem_26 p h_step_hyp_27026 hc₁ h_iff_hyp_76 v,
      abelian_heights_eq_of_zmod_lem_26 p h_step_hyp_48482 hc₂ h_iff_hyp_6 (f.S s a *ᵥ v)] at key
    have hc₄ : τ h_step_hyp_62816.c₄ = CoreArithmeticNs632.c₄ := by rw [← h]; exact (WeierstrassCurve.map_c₄ h_step_hyp_62816 (τ : ℂ →+* ℂ)).symm
    have h_ne_zero_hyp_1800 : τ h_step_hyp_62816.c₆ = CoreArithmeticNs632.c₆ := by rw [← h]; exact (WeierstrassCurve.map_c₆ h_step_hyp_62816 (τ : ℂ →+* ℂ)).symm
    have hd : τ h_step_hyp_62816.Δ = CoreArithmeticNs632.Δ := by rw [← h]; exact (WeierstrassCurve.map_Δ h_step_hyp_62816 (τ : ℂ →+* ℂ)).symm
    have hb₂ : τ h_step_hyp_62816.b₂ = CoreArithmeticNs632.b₂ := by rw [← h]; exact (WeierstrassCurve.map_b₂ h_step_hyp_62816 (τ : ℂ →+* ℂ)).symm
    simp only [map_mul, map_div₀, map_add, map_ofNat, hc₄, h_ne_zero_hyp_1800, hd, hb₂] at key
    exact add_right_cancel (mul_left_cancel₀ hK key)
  have matrix_linear_eq_lem_7668 : ∀ v, matrixZmodZmodDef_6 e₁ e₂ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h) *ᵥ v = f.S s a *ᵥ v ∨
      matrixZmodZmodDef_6 e₁ e₂ (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h) *ᵥ v = -(f.S s a *ᵥ v) := by
    intro v
    by_cases core_arithmetic_eq_lem_15176 : v = 0
    · left
      simp [core_arithmetic_eq_lem_15176]
    refine Or.imp (fun e => he₂.1 e) (fun e => he₂.1 e) ?_
    rw [abelian_heights_eq_of_zmod_lem_10 he₂, map_neg, h_step_hyp_16872, h_step_hyp_44054]
    have hza : c₁ * polynomialRingsDef_88 p v (f.τ a) ∉ Λ₁.lattice := by
      rw [← abelian_heights_iff_lem_158 hF h_step_hyp_27026, ← h_step_hyp_16872]
      exact fun h₀ => core_arithmetic_eq_lem_15176 (he₁.1 (h₀.trans (map_zero e₁).symm))
    have hzb : c₂ * polynomialRingsDef_88 p (f.S s a *ᵥ v) (f.τ b) ∉ Λ₂.lattice := by
      rw [← abelian_heights_iff_lem_158 hF h_step_hyp_48482, ← h_step_hyp_44054]
      exact fun h₀ => core_arithmetic_eq_lem_15176 (eq_zero_of_mulVec_eq_zero diff_det_eq_of_matrix_lem_6 (he₂.1 (h₀.trans (map_zero e₂).symm)))
    obtain ⟨hna, hPa⟩ := abelian_heights_eq_lem_882 hF h_step_hyp_27026 hza
    obtain ⟨hnb, hPb⟩ := abelian_heights_eq_lem_882 hF h_step_hyp_48482 hzb
    obtain ⟨h', mvpoly_poly_coeff_eq_lem_106⟩ := abelian_heights_eq_lem_148 (τ : ℂ →+* ℂ) h hna
    rw [hPa, hPb, mvpoly_poly_coeff_eq_lem_106, Point.neg_some]
    rcases Y_eq_of_X_eq h'.1 hnb.1 (hX v) with hy | hy
    · left
      simp only [Point.some.injEq]
      exact ⟨hX v, hy⟩
    · right
      simp only [Point.some.injEq]
      exact ⟨hX v, hy⟩
  obtain ⟨U, hU, hMU⟩ := matrix_card_zmod_eq_lem p {1, -1} (matrixZmodZmodDef_6 e₁ e₂
      (IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h)) (f.S s a) (by omega) (Finset.card_le_two.trans (by norm_num))
    fun v => (matrix_linear_eq_lem_7668 v).elim (fun e => ⟨1, by simp, by simpa using e⟩)
      (fun e => ⟨-1, by simp, by simpa [neg_mulVec] using e⟩)
  have hε : ∀ ε : ZMod p, U = ε • 1 → ∀ v,
      IsAbelianHeightsExistsPred162 (τ : ℂ →+* ℂ) h (matrixMatrixDef_236 h_step_hyp_62816 Λ₁ (c₁ * polynomialRingsDef_88 p v (f.τ a))) =
        matrixMatrixDef_236 CoreArithmeticNs632 Λ₂ (c₂ * polynomialRingsDef_88 p ((ε • f.S s a) *ᵥ v) (f.τ b)) := by
    intro ε hεU v
    rw [← h_step_hyp_16872, ← h_step_hyp_44054, ← abelian_heights_eq_of_zmod_lem_10 he₂, hMU, hεU, smul_mul_assoc, one_mul]
  rcases Finset.mem_insert.1 hU with hU | hU
  · exact ⟨1, Or.inl rfl, hε 1 (by rw [hU, one_smul])⟩
  · exact ⟨-1, Or.inr rfl, hε (-1) (by rw [Finset.mem_singleton.1 hU, neg_one_smul])⟩

end Corollaries.ConvexMeasureNs62
