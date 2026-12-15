import Mathlib
import Proofs.ZetaLSeries.DeductionZetaLseriesEq
import Proofs.ZetaLSeries.DeductionInfPlaceProd
import Proofs.WittSubspace.DeductionInfPlaceSum
import Proofs.WittSubspace.DeductionMatrix738

namespace Deduction

namespace ZetaLSeriesNs44

open NumberField NumberField.InfinitePlace NumberField.Units NumberField.Units.dirichletUnitTheorem
  Complex MeasureTheory

open scoped nonZeroDivisors

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical

private theorem submodule_mem_lem_276 (ε : (𝓞 K)ˣ) :
    logEmbedding K (Additive.ofMul ε) ∈
      Submodule.span ℤ (Set.range ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))) := by
  rw [Module.Basis.ofZLatticeBasis_span]
  exact Submodule.mem_map.mpr ⟨Additive.ofMul ε, Submodule.mem_top, rfl⟩

private theorem convex_measure_iff_lem_270 (ε ε₀ : (𝓞 K)ˣ) :
    logEmbedding K (Additive.ofMul ε) = logEmbedding K (Additive.ofMul ε₀) ↔
      ε / ε₀ ∈ torsion K := by
  rw [← logEmbedding_eq_zero_iff, ofMul_div, map_sub, sub_eq_zero]

theorem integral_eq_of_measurable_sum_lem_2 {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (G : X × logSpace K → ENNReal) (hG : Measurable G) :
    ∑' ε : (𝓞 K)ˣ, ∫⁻ p in Set.univ ×ˢ infPlaceDef_4 K,
        G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume) =
      ((torsionOrder K : ℕ) : ENNReal) * ∫⁻ p, G p ∂(μ.prod volume) := by
  let L : AddSubgroup (logSpace K) :=
    (Submodule.span ℤ (Set.range ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)))).toAddSubgroup
  have : Countable L := by
    change Countable (Submodule.span ℤ
      (Set.range ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K))))
    infer_instance
  have hF : IsAddFundamentalDomain L (infPlaceDef_4 K) (volume : Measure (logSpace K)) :=
    ZSpan.isAddFundamentalDomain' _ volume
  let φ : (𝓞 K)ˣ → L := fun ε ↦ ⟨logEmbedding K (Additive.ofMul ε), submodule_mem_lem_276 ε⟩
  let H : logSpace K → ENNReal := fun y ↦ ∫⁻ x, G (x, y) ∂μ
  let k : L → ENNReal := fun ℓ ↦ ∫⁻ y in infPlaceDef_4 K, H (y + (ℓ : logSpace K))
  have h_abs_hyp_36 : ∀ c : logSpace K, ∫⁻ p in Set.univ ×ˢ infPlaceDef_4 K, G (p.1, p.2 + c)
      ∂(μ.prod volume) = ∫⁻ y in infPlaceDef_4 K, H (y + c) := by
    intro c
    rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_prod_symm]
    exact (hG.comp (measurable_fst.prodMk (measurable_snd.add_const c))).aemeasurable
  have hR : ∫⁻ p, G p ∂(μ.prod volume) = ∑' ℓ : L, k ℓ := by
    rw [lintegral_prod_symm _ hG.aemeasurable, hF.lintegral_eq_tsum'']
    refine tsum_congr fun ℓ ↦ ?_
    refine lintegral_congr fun y ↦ ?_
    simp only [H]
    rw [add_comm]
    rfl
  have hsurj : Function.Surjective φ := by
    intro ℓ
    have h : (ℓ : logSpace K) ∈ (Submodule.span ℤ
        (Set.range ((basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)))).toAddSubgroup := ℓ.2
    rw [Submodule.mem_toAddSubgroup, Module.Basis.ofZLatticeBasis_span] at h
    obtain ⟨y, -, hy⟩ := Submodule.mem_map.mp h
    exact ⟨Additive.toMul y, Subtype.ext hy⟩
  have h_step_hyp_26934 : ∀ ℓ : L, ENat.card (φ ⁻¹' {ℓ}) = (torsionOrder K : ℕ∞) := by
    intro ℓ
    obtain ⟨ε₀, rfl⟩ := hsurj ℓ
    have hmem : ∀ ε : (𝓞 K)ˣ, ε ∈ φ ⁻¹' {φ ε₀} ↔ ε / ε₀ ∈ torsion K := by
      intro ε
      rw [Set.mem_preimage, Set.mem_singleton_iff, ← convex_measure_iff_lem_270, Subtype.ext_iff]
    let e : (φ ⁻¹' {φ ε₀}) ≃ torsion K :=
      { toFun := fun ε ↦ ⟨ε.1 / ε₀, (hmem ε.1).1 ε.2⟩
        invFun := fun t ↦ ⟨t.1 * ε₀, (hmem _).2 (by rw [mul_div_cancel_right]; exact t.2)⟩
        left_inv := fun ε ↦ Subtype.ext (div_mul_cancel ε.1 ε₀)
        right_inv := fun t ↦ Subtype.ext (mul_div_cancel_right t.1 ε₀) }
    rw [ENat.card_congr e, ENat.card_eq_coe_natCard, torsionOrder]
  calc ∑' ε : (𝓞 K)ˣ, ∫⁻ p in Set.univ ×ˢ infPlaceDef_4 K,
        G (p.1, p.2 + logEmbedding K (Additive.ofMul ε)) ∂(μ.prod volume)
      = ∑' ε : (𝓞 K)ˣ, k (φ ε) := tsum_congr fun ε ↦ h_abs_hyp_36 _
    _ = ∑' ℓ : L, ∑' ε : (φ ⁻¹' {ℓ}), k (φ ε) := (ENNReal.tsum_fiberwise _ φ).symm
    _ = ∑' ℓ : L, ∑' _ : (φ ⁻¹' {ℓ}), k ℓ := by
        refine tsum_congr fun ℓ ↦ tsum_congr fun ε ↦ ?_
        rw [show φ ε.1 = ℓ from ε.2]
    _ = ∑' ℓ : L, ((torsionOrder K : ℕ) : ENNReal) * k ℓ := by
        refine tsum_congr fun ℓ ↦ ?_
        rw [ENNReal.tsum_const, h_step_hyp_26934]
        rfl
    _ = ((torsionOrder K : ℕ) : ENNReal) * ∫⁻ p, G p ∂(μ.prod volume) := by
        rw [ENNReal.tsum_mul_left, hR]

end ZetaLSeriesNs44

end Deduction
