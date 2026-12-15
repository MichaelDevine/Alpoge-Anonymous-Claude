import Proofs.CoreArithmetic.SmoothCurveMvpolyPolyDeg

noncomputable section

namespace Arithmetic2.SmoothCurve

open MilnorWood

namespace ArtinGaloisNs2738

open Module IntermediateField

theorem convex_measure_le_of_tendsto_lem_36 (a b c : ℤ) (h : ∀ l : ℕ, (l : ℤ) * a ≤ l * b + c) : a ≤ b := by
  by_contra hab
  rw [not_le] at hab
  have hl := h (c.toNat + 1)
  have hc : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  push_cast at hl
  nlinarith

section
variable {k K : Type} [Field k] [PerfectField k] [Field K] [Algebra k K]

theorem norm_abs_exists_lem_16 {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (a : Γ) (m : ℕ) :
    max 1 (a ^ m) = (max 1 a) ^ m := by
  rcases le_total 1 a with h | h
  · rw [max_eq_right h, max_eq_right (one_le_pow₀ h)]
  · rw [max_eq_left h, one_pow, max_eq_left (pow_le_one₀ zero_le h)]

theorem mono (h_eq_hyp_5802 : IsFinrankSubmoduleValIffPred) (h_step_hyp_31830 : IsArtinGaloisExistsPred16 k K) {ψ : K} (hψ : Transcendental k ψ)
    {m M : ℕ} (h : m ≤ M) : IsSubmoduleCoeffWittLtPred k ψ m ≤ IsSubmoduleCoeffWittLtPred k ψ M := by
  have hs := (h_eq_hyp_5802 k K h_step_hyp_31830 ψ hψ).2.2.2.1
  intro f hf
  rw [hs] at hf ⊢
  intro W hW
  exact (hf W hW).trans (pow_le_pow_right₀ (le_max_left _ _) h)

theorem comp (h_eq_hyp_5802 : IsFinrankSubmoduleValIffPred) (h_step_hyp_31830 : IsArtinGaloisExistsPred16 k K) {ψ φ : K} (hψ : Transcendental k ψ)
    (hφ : Transcendental k φ) {m : ℕ} (hm : φ ∈ IsSubmoduleCoeffWittLtPred k ψ m) (l : ℕ) :
    IsSubmoduleCoeffWittLtPred k φ l ≤ IsSubmoduleCoeffWittLtPred k ψ (m * l) := by
  have hs := (h_eq_hyp_5802 k K h_step_hyp_31830 ψ hψ).2.2.2.1
  have ht := (h_eq_hyp_5802 k K h_step_hyp_31830 φ hφ).2.2.2.1
  rw [hs] at hm
  intro f hf
  rw [ht] at hf
  rw [hs]
  intro W hW
  refine (hf W hW).trans ?_
  rw [pow_mul]
  exact pow_le_pow_left₀ zero_le (max_le (one_le_pow₀ (le_max_left _ _)) (hm W hW)) l

theorem artin_galois_eq_lem_824 (h_eq_hyp_5802 : IsFinrankSubmoduleValIffPred) (h_step_hyp_31830 : IsArtinGaloisExistsPred16 k K) {ψ : K} (hψ : Transcendental k ψ)
    {m : ℕ} (hm : 0 < m) (l : ℕ) : IsSubmoduleCoeffWittLtPred k (ψ ^ m) l = IsSubmoduleCoeffWittLtPred k ψ (m * l) := by
  have hs := (h_eq_hyp_5802 k K h_step_hyp_31830 ψ hψ).2.2.2.1
  have ht := (h_eq_hyp_5802 k K h_step_hyp_31830 (ψ ^ m) (hψ.pow hm)).2.2.2.1
  ext f
  rw [hs, ht]
  refine forall_congr' fun W => imp_congr_right fun _ => ?_
  rw [map_pow, norm_abs_exists_lem_16, pow_mul]

theorem fin (e : IsMvpolyPolyDegLtPred4) (hsep : SchemesCurvesNs322) (h_eq_hyp_5802 : IsFinrankSubmoduleValIffPred) (h_step_hyp_31830 : IsArtinGaloisExistsPred16 k K) {ψ : K}
    (hψ : Transcendental k ψ) (m : ℕ) : FiniteDimensional k (IsSubmoduleCoeffWittLtPred k ψ m) := by
  have : FiniteDimensional k⟮ψ⟯ K := (hsep k K h_step_hyp_31830).1 ψ hψ
  obtain ⟨c, hc⟩ := e.slope k K ψ hψ this
  have hd : 0 < finrank k⟮ψ⟯ K := Module.finrank_pos
  set M := c.toNat + m + 1 with hM
  have h1 := hc M
  rw [abs_le] at h1
  have hc' : c ≤ (c.toNat : ℤ) := Int.self_le_toNat c
  have hpos : 0 < finrank k (IsSubmoduleCoeffWittLtPred k ψ M) := by
    have hd' : (1 : ℤ) ≤ finrank k⟮ψ⟯ K := by exact_mod_cast hd
    have : (0 : ℤ) < finrank k (IsSubmoduleCoeffWittLtPred k ψ M) := by
      push_cast [hM] at h1
      nlinarith
    exact_mod_cast this
  have := Module.finite_of_finrank_pos hpos
  exact Submodule.finiteDimensional_of_le (mono h_eq_hyp_5802 h_step_hyp_31830 hψ (by omega : m ≤ M))

end

theorem ideal_exists_of_prime_lem : IsCoreArithmeticEqPred2356 := by
  intro e hsep h_eq_hyp_5802 k K _ _ _ _ h_step_hyp_31830 ψ m hψ
  have h_step_hyp_10642 : FiniteDimensional k⟮ψ⟯ K := (hsep k K h_step_hyp_31830).1 ψ hψ
  obtain ⟨c, hc⟩ := e.slope k K ψ hψ h_step_hyp_10642
  refine ⟨fin e hsep h_eq_hyp_5802 h_step_hyp_31830 hψ m, fun hm => ?_, fun φ h_measurable_hyp_72 hφ => ?_⟩
  · have h_measurable_hyp_84 := hψ.pow hm
    have : FiniteDimensional k⟮ψ ^ m⟯ K := (hsep k K h_step_hyp_31830).1 _ h_measurable_hyp_84
    obtain ⟨c', hc'⟩ := e.slope k K _ h_measurable_hyp_84 this
    have key : ∀ l : ℕ, |((finrank k⟮ψ ^ m⟯ K : ℤ) - m * finrank k⟮ψ⟯ K) * l| ≤ c + c' := by
      intro l
      have h1 := hc (m * l)
      have h2 := hc' l
      rw [artin_galois_eq_lem_824 h_eq_hyp_5802 h_step_hyp_31830 hψ hm l] at h2
      rw [abs_le] at h1 h2 ⊢
      push_cast at h1 h2
      constructor <;> nlinarith
    have a1 := convex_measure_le_of_tendsto_lem_36 (finrank k⟮ψ ^ m⟯ K) (m * finrank k⟮ψ⟯ K) (c + c')
      (fun l => by have := abs_le.mp (key l); nlinarith)
    have a2 := convex_measure_le_of_tendsto_lem_36 (m * finrank k⟮ψ⟯ K) (finrank k⟮ψ ^ m⟯ K) (c + c')
      (fun l => by have := abs_le.mp (key l); nlinarith)
    exact_mod_cast le_antisymm a1 a2
  · have : FiniteDimensional k⟮φ⟯ K := (hsep k K h_step_hyp_31830).1 φ hφ
    obtain ⟨c', hc'⟩ := e.slope k K φ hφ this
    have a := convex_measure_le_of_tendsto_lem_36 (finrank k⟮φ⟯ K) (m * finrank k⟮ψ⟯ K) (c + c') (by
      intro l
      have := fin e hsep h_eq_hyp_5802 h_step_hyp_31830 hψ (m * l)
      have h0 : finrank k (IsSubmoduleCoeffWittLtPred k φ l) ≤ finrank k (IsSubmoduleCoeffWittLtPred k ψ (m * l)) :=
        Submodule.finrank_mono (comp h_eq_hyp_5802 h_step_hyp_31830 hψ hφ h_measurable_hyp_72 l)
      have h_deriv_hyp_28 : (finrank k (IsSubmoduleCoeffWittLtPred k φ l) : ℤ) ≤ finrank k (IsSubmoduleCoeffWittLtPred k ψ (m * l)) := by
        exact_mod_cast h0
      have h1 := hc (m * l)
      have h2 := hc' l
      rw [abs_le] at h1 h2
      push_cast at h1 h2
      nlinarith)
    exact_mod_cast a

end ArtinGaloisNs2738

theorem ArtinGaloisNs2738 : IsCoreArithmeticEqPred2356 := ArtinGaloisNs2738.ideal_exists_of_prime_lem

end Arithmetic2.SmoothCurve
