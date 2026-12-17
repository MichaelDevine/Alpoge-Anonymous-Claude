import Mathlib
import Proofs.Scheme.SchemeMvpolyPoly
import Proofs.MvPolynomial.MvpolyMatrixDet231
set_option autoImplicit false

open Matrix Complex MvPolynomial

namespace aux_sym_9078
variable {g : ℕ}

private lemma aux_mem_lem_392 (hL : AuxNs459) (γ : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 γ.1 τ ∈ aux_sym_5808 g := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1]
  exact ((h4 _ (h2 γ).1).2 τ hτ).1

private lemma aux_eq_lem_463 (hL : AuxNs459) (τ : aux_sym_3628 g) : aux_sym_47 (1 : aux_sym_5458 g).1 τ = τ := by
  obtain ⟨h1, -, h3, -⟩ := hL g
  rw [h1]
  have h : aux_sym_345 (1 : aux_sym_5458 g).1 = 1 := by simp [aux_sym_345]
  rw [h]
  exact (h3 τ).1

private lemma aux_eq_lem_3687 (hL : AuxNs459) (a b : aux_sym_5458 g) {τ : aux_sym_3628 g} (hτ : τ ∈ aux_sym_5808 g) :
    aux_sym_47 (a * b).1 τ = aux_sym_47 a.1 (aux_sym_47 b.1 τ) := by
  obtain ⟨h1, h2, -, h4⟩ := hL g
  rw [h1, h1, h1]
  have hm : aux_sym_345 (a * b).1 = aux_sym_345 a.1 * aux_sym_345 b.1 := Matrix.map_mul (f := Int.castRingHom ℚ)
  rw [hm]
  exact ((h4 _ (h2 b).1).2 τ hτ).2.2 _ (h2 a).1

private lemma mem_of_complex_lem_52 {ι : Type*} {𝓕 : Set (aux_sym_3628 g → ℂ)} (T : Set ι)
    (Z : ι → Set (aux_sym_3628 g)) (h : ∀ i ∈ T, aux_sym_223 𝓕 (Z i)) :
    aux_sym_223 𝓕 {τ ∈ aux_sym_5808 g | ∀ i ∈ T, τ ∈ Z i} := by
  choose S hS aux_sym_5944 using h
  refine ⟨⋃ i, ⋃ hi : i ∈ T, S i hi, ?_, ?_⟩
  · simp only [Set.iUnion_subset_iff]
    exact hS
  · ext τ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · rintro ⟨hτ, h_step_10546⟩
      refine ⟨hτ, ?_⟩
      rintro f ⟨i, hi, hf⟩
      have h' := h_step_10546 i hi
      rw [aux_sym_5944 i hi] at h'
      exact h'.2 f hf
    · rintro ⟨hτ, hf⟩
      refine ⟨hτ, fun i hi => ?_⟩
      rw [aux_sym_5944 i hi]
      exact ⟨hτ, fun f hf' => hf f ⟨i, hi, hf'⟩⟩

private lemma finset_eq_lem_81 {α β : Type*} [Nonempty α] (f : α → β)
    (h : (Set.range f).Finite) : ∃ s : Finset α, ∀ a, ∃ b ∈ s, f b = f a := by
  classical
  exact ⟨h.toFinset.image (Function.invFun f),
    fun a => ⟨Function.invFun f (f a), by simp, Function.invFun_eq ⟨a, rfl⟩⟩⟩

end aux_sym_9078

theorem aux_sym_9078.AuxNs2023.subgroup_iff_lem_4 : aux_sym_9078.AuxNs459 → aux_sym_9078.aux_sym_10 → aux_sym_9078.F.aux_sym_5953 → aux_sym_9078.aux_sym_6087 → aux_sym_9078.matrixNormDef → aux_sym_9078.complexDef_527 → aux_sym_9078.auxDef_12942 → ∀ g M 𝒯, AuxNs5727 g M 𝒯 →
    ∀ Γ : Subgroup (aux_sym_5458 g), aux_sym_472 g M ≤ Γ → ∀ W, aux_sym_223 (aux_sym_4531 Γ) W ↔ aux_sym_223 (complexDef_327 M) W ∧ aux_sym_1032 Γ W = W := by
  intro hL2 hA2 h_step_2971 h_step_6398 h_step_32104 h_step_16504 h_step_7516 g M 𝒯 h_step_4813 Γ hΓ W
  obtain ⟨e, he, aux_sym_8343, hfb⟩ := mvpoly_subgroup_le_lem hL2 h_step_6398 hA2 h_step_32104 g M 𝒯 h_step_4813
  obtain ⟨hstab, -, hfin, -, -, -, -, h_step_51211⟩ := hA2 g M 𝒯 h_step_4813
  constructor
  · rintro ⟨T, hT, rfl⟩
    refine ⟨?_, ?_⟩
    · have h_step_10179 : {τ ∈ aux_sym_9078.aux_sym_5808 g | ∀ f ∈ T, f τ = 0} =
          {τ ∈ aux_sym_9078.aux_sym_5808 g | ∀ f ∈ T, τ ∈ {τ ∈ aux_sym_9078.aux_sym_5808 g | f τ ^ e = 0}} := by
        ext τ
        simp only [Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => ⟨hτ, by rw [h f hf]; exact zero_pow he.ne'⟩⟩
        · rintro ⟨hτ, h⟩
          exact ⟨hτ, fun f hf => (pow_eq_zero_iff he.ne').mp (h f hf).2⟩
      rw [h_step_10179]
      refine aux_sym_9078.mem_of_complex_lem_52 T _ fun f hf => ?_
      obtain ⟨k, hk⟩ := hT hf
      exact h_step_16504 g M 𝒯 h_step_4813 (2 * e * k) (fun τ => f τ ^ e) (aux_sym_8343 Γ k f hΓ hk)
    · ext τ
      constructor
      · rintro ⟨γ, hγ, τ', ⟨hτ', h0⟩, rfl⟩
        refine ⟨aux_sym_9078.aux_mem_lem_392 hL2 γ hτ', fun f hf => ?_⟩
        obtain ⟨k, hk⟩ := hT hf
        rw [hk.inv γ hγ τ' hτ', h0 f hf, mul_zero]
      · intro hτ
        exact ⟨1, Γ.one_mem, τ, hτ, (aux_sym_9078.aux_eq_lem_463 hL2 τ).symm⟩
  · rintro ⟨hW, h_step_29940⟩
    have hWs : W ⊆ aux_sym_9078.aux_sym_5808 g := by
      obtain ⟨T, -, rfl⟩ := hW
      exact fun τ hτ => hτ.1
    have := hfin
    obtain ⟨s, hs⟩ := aux_sym_9078.finset_eq_lem_81
      (fun γ : Γ => (QuotientGroup.mk ((γ : aux_sym_9078.aux_sym_5458 g)⁻¹) : aux_sym_9078.aux_sym_5458 g ⧸ aux_sym_9078.aux_sym_472 g M)) (Set.toFinite _)
    refine ⟨{f ∈ aux_sym_9078.aux_sym_4531 Γ | ∀ τ ∈ W, f τ = 0}, fun f hf => hf.1, ?_⟩
    ext τ₀
    refine ⟨fun h => ⟨hWs h, fun f hf => hf.2 τ₀ h⟩, ?_⟩
    rintro ⟨h_step_13602, aux_sym_3246⟩
    by_contra aux_sym_8195
    obtain ⟨-, -, hav⟩ := (h_step_2971 (aux_sym_9078.aux_sym_3628 g) (aux_sym_9078.aux_sym_6119 g M) (aux_sym_9078.aux_sym_5808 g) (aux_sym_9078.aux_sym_9136 M)).1 W hW
    obtain ⟨f, ⟨k, P, hP, -, rfl⟩, h_step_44254, hfE⟩ :=
      hav (s.image fun γ : Γ => aux_sym_9078.aux_sym_47 (γ : aux_sym_9078.aux_sym_5458 g).1 τ₀) (by
        intro τ hτ
        obtain ⟨γ, -, rfl⟩ := Finset.mem_image.mp hτ
        refine ⟨aux_sym_9078.aux_mem_lem_392 hL2 _ h_step_13602, fun h_step_11455 => aux_sym_8195 ?_⟩
        rw [← h_step_29940]
        exact ⟨(γ : aux_sym_9078.aux_sym_5458 g)⁻¹, Γ.inv_mem γ.2, _, h_step_11455, by
          rw [← aux_sym_9078.aux_eq_lem_3687 hL2 _ _ h_step_13602, inv_mul_cancel, aux_sym_9078.aux_eq_lem_463 hL2]⟩)
    obtain ⟨F, hF, h_step_9177⟩ := h_step_7516 g Γ (aux_sym_9078.aux_sym_472 g M) (e * k) _ hfin (hfb k P hP)
    have h_step_5656 : ∀ τ ∈ W, F τ = 0 := fun τ hτ => (h_step_9177 τ (hWs hτ)).mpr ⟨1, Γ.one_mem, by
      rw [aux_sym_9078.aux_eq_lem_463 hL2]
      exact (pow_eq_zero_iff (by omega)).mpr (h_step_44254 τ hτ)⟩
    obtain ⟨γ, hγ, h0⟩ := (h_step_9177 τ₀ h_step_13602).mp (aux_sym_3246 F ⟨hF, h_step_5656⟩)
    have h_step_51736 := (pow_eq_zero_iff (by omega)).mp h0
    obtain ⟨γ', h_step_52156, hq⟩ := hs ⟨γ, hγ⟩
    have ht : γ * (γ' : aux_sym_9078.aux_sym_5458 g)⁻¹ ∈ aux_sym_9078.aux_sym_472 g M := by
      have h' := QuotientGroup.eq.mp hq
      simpa using (aux_sym_9078.aux_sym_472 g M).inv_mem h'
    have hx := aux_sym_9078.aux_mem_lem_392 hL2 γ' h_step_13602
    have h_step_25849 : aux_sym_9078.aux_sym_47 γ.1 τ₀ = aux_sym_9078.aux_sym_47 (γ * (γ' : aux_sym_9078.aux_sym_5458 g)⁻¹).1 (aux_sym_9078.aux_sym_47 (γ' : aux_sym_9078.aux_sym_5458 g).1 τ₀) := by
      rw [← aux_sym_9078.aux_eq_lem_3687 hL2 _ _ h_step_13602, inv_mul_cancel_right]
    obtain ⟨c, hc0, hc⟩ := (hstab _).mp ht _ hx
    have hinv := (h_step_51211 k P hP).inv _ hx _ (aux_sym_9078.aux_mem_lem_392 hL2 _ hx) c hc
    have aux_sym_8036 := hfE _ (Finset.mem_image_of_mem _ h_step_52156)
    beta_reduce at hinv aux_sym_8036
    rw [h_step_25849, hinv] at h_step_51736
    exact aux_sym_8036 ((mul_eq_zero.mp h_step_51736).resolve_left (pow_ne_zero k hc0))

