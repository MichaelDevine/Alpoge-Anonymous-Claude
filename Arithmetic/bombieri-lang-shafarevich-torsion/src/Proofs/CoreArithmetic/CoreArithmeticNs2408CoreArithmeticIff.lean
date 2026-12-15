module
public import Proofs.CoreArithmetic.CoreArithmeticNs2408ConvexMeasureNs1966
public import Proofs.AbelianHeights.DualConstantsAbelianHeightsConstants

noncomputable section
namespace Arithmetic2.AbelianHeights.CoreArithmeticNs2408
open Dual
open scoped NNReal ENNReal
open NumberField IsDedekindDomain Neron AbelianHeightsNs526

public theorem core_arithmetic_iff_lem_1064 : IsCoreArithmeticEqPred1544 := by
  intro K₀ L K F _ _ _ _ _ _ a ψ polynomial_rings_eq_lem_148 g s w O T v h_step_hyp_14074 hch artin_galois_eq_lem_1764 hvc cut
  classical
  have h_step_hyp_49218 : ∀ x, v (ψ x) ≤ 1 ↔ x ∈ O := fun x => (cut x).symm
  obtain ⟨hfin, mvpoly_poly_ideal_exists_lem_42⟩ := K₀.polynomial_rings_le_of_finrank_log_lem L K F a ψ polynomial_rings_eq_lem_148
  have h_step_hyp_33556 : ∀ S : Finset F, ∃ (K₁ : Subfield F) (π : ArtinGaloisStruct462), (S : Set F) ⊆ K₁ ∧
      algebraMap ArtinGaloisStruct462 F π ∈ K₁ ∧ π ≠ 0 ∧ s.v π < 1 ∧ (∀ x ∈ K₁, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n) ∧
      ∀ x ∈ K₁, v x ≤ 1 → AbelianHeightsConstantsNs v (ψ ∘ T) x := by
    intro S
    obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin S ∅
    haveI : FiniteDimensional ℚ L₁ := hL₁
    haveI : NumberField L₁ := ⟨⟩
    let b : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
    let a' : L₁ →+* ArtinGaloisStruct462 := algebraMap L₁ ArtinGaloisStruct462
    have hab : a'.comp b = a := RingHom.ext fun _ => rfl
    obtain ⟨⟨K', _, _, _, hK'⟩, core_arithmetic_eq_lem_7230⟩ := mvpoly_poly_ideal_exists_lem_42 L₁ b a' hab
    obtain ⟨ψ', h_step_hyp_48136, h_step_hyp_60018, hrange⟩ := core_arithmetic_eq_lem_7230 K' hK'
    obtain ⟨w', hw'⟩ := convex_measure_le_lem_4236 s a'
    letI : Algebra L L₁ := b.toAlgebra
    have h_step_hyp_28640 : IsAbovePlace w w' := abelian_heights_prop_of_prime_spectrum_lem_20 hab h_step_hyp_14074 hw'
    have h_step_hyp_7498 : ∀ x : K, v (ψ' (algebraMap K K' x)) = v (ψ x) := fun x => by
      rw [← RingHom.comp_apply, h_step_hyp_60018]
    have h_step_hyp_16782 : ∀ c : L₁, v (ψ' (algebraMap L₁ K' c)) = s.v (a' c) := fun c => by
      rw [← RingHom.comp_apply, h_step_hyp_48136.1, RingHom.comp_apply, hvc]
    obtain ⟨r, hr1, h_step_hyp_30842, h_eq_hyp_7502⟩ := AbelianHeightsNs340.matrix_linear_eq_lem_6106 L K L₁ K' w w' O (v.comap ψ') hch.smooth hch.above hK' h_step_hyp_28640
      (fun x => by rw [Valuation.comap_apply, h_step_hyp_7498]; exact h_step_hyp_49218 x)
      (fun c => by rw [Valuation.comap_apply, h_step_hyp_16782]; exact hw' c)
    rw [Valuation.comap_apply, h_step_hyp_16782] at hr1
    simp only [Valuation.comap_apply, h_step_hyp_16782] at h_step_hyp_30842
    have hr0 : a' (r : L₁) ≠ 0 := by
      intro h0
      have hp : (s.p : L₁) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
      obtain ⟨n, hn⟩ := h_step_hyp_30842 (algebraMap L₁ K' s.p) ((map_ne_zero _).2 hp)
      rw [h_step_hyp_16782, h0, map_zero, map_natCast] at hn
      rcases eq_or_ne n 0 with rfl | core_arithmetic_le_lem_1142
      · rw [zpow_zero] at hn
        exact (ne_of_lt s.lt) hn
      · rw [zero_zpow n core_arithmetic_le_lem_1142] at hn
        exact (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 s.prime.ne_zero) hn
    have hA : ∀ z ∈ Algebra.adjoin (𝓞 L₁) (algebraMap K K' '' O),
        v (ψ' z) ≤ 1 ∧ AbelianHeightsConstantsNs v (ψ ∘ T) (ψ' z) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨o, ho, rfl⟩ := hx
        rw [← RingHom.comp_apply, h_step_hyp_60018]
        exact ⟨(h_step_hyp_49218 o).2 ho, abelian_heights_prop_of_prime_spectrum_lem_38 polynomial_rings_eq_lem_148 hch (fun z hz => (h_step_hyp_49218 z).2 hz) ho⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply (𝓞 L₁) L₁ K', ← RingHom.comp_apply, h_step_hyp_48136.1,
          RingHom.comp_apply]
        exact ⟨by rw [hvc]; exact (hw' _).2 (w'.valuation_le_one c), abelian_heights_prop_lem_540 v _ _⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1), hx.2.add hy.2⟩
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
    have h_le_hyp_518 : Set.range a' = (L₁ : Set ArtinGaloisStruct462) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    refine ⟨ψ'.fieldRange, a' r, ?_, RingHom.mem_fieldRange.2 ⟨algebraMap L₁ K' r, ?_⟩, hr0, hr1, ?_, ?_⟩
    · rw [hrange, h_le_hyp_518]
      exact hS
    · rw [← RingHom.comp_apply, h_step_hyp_48136.1]
      rfl
    · intro x hx hx0
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact h_step_hyp_30842 y fun h => hx0 (by rw [h, map_zero])
    · intro x hx hx1
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨z, hz, t, ht, hvt, polynomial_rings_le_lem_1006⟩ := h_eq_hyp_7502 y hx1
      simp only [Valuation.comap_apply] at hvt
      have matrix_linear_exists_lem_1318 : ψ' t ≠ 0 := fun h => by
        rw [h, map_zero] at hvt
        exact zero_ne_one hvt
      have log_height_le_lem_26 : ψ' y = ψ' z * (ψ' t)⁻¹ := by
        rw [← polynomial_rings_le_lem_1006, map_mul, mul_inv_cancel_right₀ matrix_linear_exists_lem_1318]
      rw [log_height_le_lem_26]
      exact (hA z hz).2.mul ((hA t ht).2.core_arithmetic_eq_lem_90 hvt) (hA z hz).1 (by rw [map_inv₀, hvt, inv_one])
  refine ⟨⟨hvc, fun S => ?_⟩, ⟨((K₀.core_arithmetic_eq_lem_548 L K F a ψ polynomial_rings_eq_lem_148 g 1 T).1).1 artin_galois_eq_lem_1764, fun i => (h_step_hyp_49218 _).2 (hch.mem i),
    fun f hf => ?_⟩⟩
  · obtain ⟨K₁, π, hS, hπ, nat_deg_lt_fld_2, h_step_hyp_15080, h_step_hyp_30842, -⟩ := h_step_hyp_33556 S
    exact ⟨K₁, π, hS, hπ, nat_deg_lt_fld_2, h_step_hyp_15080, h_step_hyp_30842⟩
  · obtain ⟨K₁, -, hS, -, -, -, -, hfr⟩ := h_step_hyp_33556 {f}
    exact hfr f (hS (by simp)) hf

end Arithmetic2.AbelianHeights.CoreArithmeticNs2408
