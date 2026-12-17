module
public import Proofs.General.AuxDefs20
public import Proofs.NumberField.NumberFieldValuationDerivation

noncomputable section
namespace aux_sym_5167.aux_sym_6953.AuxNs4104
open Dual
open scoped NNReal ENNReal
open NumberField IsDedekindDomain AuxNs4886 AuxNs6258

public theorem aux_lem_33445 : auxDef_7297 := by
  intro K₀ L K F _ _ _ _ _ _ a ψ aux_sym_446 g s w O T v h_step_12413 hch aux_sym_2060 hvc cut
  classical
  have h_step_43541 : ∀ x, v (ψ x) ≤ 1 ↔ x ∈ O := fun x => (cut x).symm
  obtain ⟨hfin, aux_sym_10764⟩ := K₀.aux_sym_6226 L K F a ψ aux_sym_446
  have h_step_29544 : ∀ S : Finset F, ∃ (K₁ : Subfield F) (π : aux_sym_7787), (S : Set F) ⊆ K₁ ∧
      algebraMap aux_sym_7787 F π ∈ K₁ ∧ π ≠ 0 ∧ s.v π < 1 ∧ (∀ x ∈ K₁, x ≠ 0 → ∃ n : ℤ, v x = s.v π ^ n) ∧
      ∀ x ∈ K₁, v x ≤ 1 → AuxNs5952 v (ψ ∘ T) x := by
    intro S
    obtain ⟨L₁, hL₁, -, hra, hS⟩ := hfin S ∅
    haveI : FiniteDimensional ℚ L₁ := hL₁
    haveI : NumberField L₁ := ⟨⟩
    let b : L →+* L₁ := a.codRestrict L₁ fun x => hra ⟨x, rfl⟩
    let a' : L₁ →+* aux_sym_7787 := algebraMap L₁ aux_sym_7787
    have hab : a'.comp b = a := RingHom.ext fun _ => rfl
    obtain ⟨⟨K', _, _, _, hK'⟩, aux_sym_3246⟩ := aux_sym_10764 L₁ b a' hab
    obtain ⟨ψ', h_step_42591, h_step_53126, hrange⟩ := aux_sym_3246 K' hK'
    obtain ⟨w', hw'⟩ := aux_lem_32368 s a'
    letI : Algebra L L₁ := b.toAlgebra
    have h_step_25307 : IsAbovePlaceInternal w w' := of_number_field_ring_hom_lem_10 hab h_step_12413 hw'
    have h_step_6579 : ∀ x : K, v (ψ' (algebraMap K K' x)) = v (ψ x) := fun x => by
      rw [← RingHom.comp_apply, h_step_53126]
    have h_step_14786 : ∀ c : L₁, v (ψ' (algebraMap L₁ K' c)) = s.v (a' c) := fun c => by
      rw [← RingHom.comp_apply, h_step_42591.1, RingHom.comp_apply, hvc]
    obtain ⟨r, hr1, h_step_27226, h_step_43002⟩ := AuxNs4170.aux_lem_14390 L K L₁ K' w w' O (v.comap ψ') hch.smooth hch.above hK' h_step_25307
      (fun x => by rw [Valuation.comap_apply, h_step_6579]; exact h_step_43541 x)
      (fun c => by rw [Valuation.comap_apply, h_step_14786]; exact hw' c)
    rw [Valuation.comap_apply, h_step_14786] at hr1
    simp only [Valuation.comap_apply, h_step_14786] at h_step_27226
    have hr0 : a' (r : L₁) ≠ 0 := by
      intro h0
      have hp : (s.p : L₁) ≠ 0 := Nat.cast_ne_zero.2 s.prime.ne_zero
      obtain ⟨n, hn⟩ := h_step_27226 (algebraMap L₁ K' s.p) ((map_ne_zero _).2 hp)
      rw [h_step_14786, h0, map_zero, map_natCast] at hn
      rcases eq_or_ne n 0 with rfl | aux_sym_1930
      · rw [zpow_zero] at hn
        exact (ne_of_lt s.lt) hn
      · rw [zero_zpow n aux_sym_1930] at hn
        exact (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 s.prime.ne_zero) hn
    have hA : ∀ z ∈ Algebra.adjoin (𝓞 L₁) (algebraMap K K' '' O),
        v (ψ' z) ≤ 1 ∧ AuxNs5952 v (ψ ∘ T) (ψ' z) := by
      intro z hz
      induction hz using Algebra.adjoin_induction with
      | mem x hx =>
        obtain ⟨o, ho, rfl⟩ := hx
        rw [← RingHom.comp_apply, h_step_53126]
        exact ⟨(h_step_43541 o).2 ho, of_number_field_ring_hom_lem_12 aux_sym_446 hch (fun z hz => (h_step_43541 z).2 hz) ho⟩
      | algebraMap c =>
        rw [IsScalarTower.algebraMap_apply (𝓞 L₁) L₁ K', ← RingHom.comp_apply, h_step_42591.1,
          RingHom.comp_apply]
        exact ⟨by rw [hvc]; exact (hw' _).2 (w'.valuation_le_one c), alg_hom_of_valuation_nnreal_lem_3 v _ _⟩
      | add x y _ _ hx hy =>
        rw [map_add]
        exact ⟨(Valuation.map_add _ _ _).trans (max_le hx.1 hy.1), hx.2.add hy.2⟩
      | mul x y _ _ hx hy =>
        rw [map_mul]
        exact ⟨by rw [map_mul]; exact mul_le_one' hx.1 hy.1, hx.2.mul hy.2 hx.1 hy.1⟩
    have h_step_1872 : Set.range a' = (L₁ : Set aux_sym_7787) := by
      ext x
      exact ⟨by rintro ⟨y, rfl⟩; exact y.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
    refine ⟨ψ'.fieldRange, a' r, ?_, RingHom.mem_fieldRange.2 ⟨algebraMap L₁ K' r, ?_⟩, hr0, hr1, ?_, ?_⟩
    · rw [hrange, h_step_1872]
      exact hS
    · rw [← RingHom.comp_apply, h_step_42591.1]
      rfl
    · intro x hx hx0
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      exact h_step_27226 y fun h => hx0 (by rw [h, map_zero])
    · intro x hx hx1
      obtain ⟨y, rfl⟩ := RingHom.mem_fieldRange.1 hx
      obtain ⟨z, hz, t, ht, hvt, aux_sym_5826⟩ := h_step_43002 y hx1
      simp only [Valuation.comap_apply] at hvt
      have aux_sym_9449 : ψ' t ≠ 0 := fun h => by
        rw [h, map_zero] at hvt
        exact zero_ne_one hvt
      have aux_sym_2075 : ψ' y = ψ' z * (ψ' t)⁻¹ := by
        rw [← aux_sym_5826, map_mul, mul_inv_cancel_right₀ aux_sym_9449]
      rw [aux_sym_2075]
      exact (hA z hz).2.mul ((hA t ht).2.aux_decl_130 hvt) (hA z hz).1 (by rw [map_inv₀, hvt, inv_one])
  refine ⟨⟨hvc, fun S => ?_⟩, ⟨((K₀.aux_sym_512 L K F a ψ aux_sym_446 g 1 T).1).1 aux_sym_2060, fun i => (h_step_43541 _).2 (hch.mem i),
    fun f hf => ?_⟩⟩
  · obtain ⟨K₁, π, hS, hπ, aux_sym_5293, h_step_13317, h_step_27226, -⟩ := h_step_29544 S
    exact ⟨K₁, π, hS, hπ, aux_sym_5293, h_step_13317, h_step_27226⟩
  · obtain ⟨K₁, -, hS, -, -, -, -, hfr⟩ := h_step_29544 {f}
    exact hfr f (hS (by simp)) hf

end aux_sym_5167.aux_sym_6953.AuxNs4104
