module
public import Proofs.ConvexMeasure.CorollariesNormIntegral

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane ModularGroup
open scoped MatrixGroups ModularForm ENNReal

private lemma convex_measure_mem_lem_308 (m : ℤ) (A : SL(2, ℤ)) : (T ^ m * A) 1 = A 1 := by
  ext j
  simp

private lemma convex_measure_mem_lem_36 {τ : ℍ}
    (hτ : τ ∉ ⋃ δ : SL(2, ℤ), (fun τ : ℍ => δ • τ) '' (fd \ fdo)) {ρ : SL(2, ℤ)}
    (h : τ ∈ (fun w : ℍ => ρ • w) '' fd) : ρ⁻¹ • τ ∈ fdo := by
  obtain ⟨w, hw, rfl⟩ := h
  have hwo : w ∈ fdo := by
    by_contra hno
    exact hτ (Set.mem_iUnion.mpr ⟨ρ, w, ⟨hw, hno⟩, rfl⟩)
  simpa [smul_smul] using hwo

theorem ncard_abs_le_lem_40 (s : Set SL(2, ℤ))
    (hs : ∀ γ ∈ s, ∀ γ' ∈ s, γ 1 = γ' 1 → γ = γ') (τ : ℍ)
    (hτ : τ ∉ ⋃ δ : SL(2, ℤ), (fun τ : ℍ => δ • τ) '' (fd \ fdo)) :
    {p : s × ℤ | τ ∈ (fun τ : ℍ => (T ^ (-p.2) * (p.1 : SL(2, ℤ))) • τ) '' fd}.encard ≤ 2 := by
  set P := {p : s × ℤ | τ ∈ (fun τ : ℍ => (T ^ (-p.2) * (p.1 : SL(2, ℤ))) • τ) '' fd} with hP
  set f : s × ℤ → SL(2, ℤ) := fun p => T ^ (-p.2) * (p.1 : SL(2, ℤ)) with hf
  rcases P.eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
  · rw [hemp, Set.encard_empty]
    exact zero_le
  have hmaps : f '' P ⊆ {f p₀, -f p₀} := by
    rintro _ ⟨p, hp, rfl⟩
    have h₀ := convex_measure_mem_lem_36 hτ hp₀
    have h₁ := convex_measure_mem_lem_36 hτ hp
    have h₁' : ((f p)⁻¹ * f p₀) • ((f p₀)⁻¹ • τ) ∈ fdo := by
      rw [smul_smul, mul_assoc, mul_inv_cancel, mul_one]
      exact h₁
    rcases eq_one_or_neg_one_of_mem_fdo_mem_fdo h₀ h₁' with h | h
    · left
      exact inv_mul_eq_one.mp h
    · right
      have : f p₀ = -f p := by
        rw [← mul_inv_cancel_left (f p) (f p₀), h]
        simp
      rw [this, neg_neg]
      exact Set.mem_singleton _
  have hinj : Set.InjOn f P := by
    rintro ⟨⟨γ, hγ⟩, n⟩ - ⟨⟨γ', hγ'⟩, n'⟩ - h
    simp only [hf] at h
    have artin_galois_le_lem_3434 : γ 1 = γ' 1 := by
      rw [← convex_measure_mem_lem_308 (-n) γ, h, convex_measure_mem_lem_308]
    obtain rfl := hs γ hγ γ' hγ' artin_galois_le_lem_3434
    have hT : T ^ (-n) = T ^ (-n') := mul_right_cancel h
    have hn : n = n' := by
      have matrix_linear_le_lem_662 := congrArg (fun A : SL(2, ℤ) => A 0 1) hT
      simpa [coe_T_zpow] using matrix_linear_le_lem_662
    subst hn
    rfl
  calc P.encard = (f '' P).encard := hinj.encard_image.symm
    _ ≤ ({f p₀, -f p₀} : Set SL(2, ℤ)).encard := Set.encard_le_encard hmaps
    _ ≤ ({-f p₀} : Set SL(2, ℤ)).encard + 1 := Set.encard_insert_le _ _
    _ = 2 := by rw [Set.encard_singleton]; rfl

end Corollaries
