import Proofs.ArtinGalois.ArtinGaloisNs2112PolynomialRingsMem
import Proofs.ArtinGalois.ArtinGaloisNs2112ArtinGaloisEqPart4

noncomputable section

namespace Arithmetic2.ArtinGaloisNs2112

open Arithmetic2.V.SchemeSetting

namespace CoreArithmeticNs1326

variable {L K : Type} [Field L] [CharZero L] [Field K] [Algebra L K]

theorem convex_measure_exists_of_measurable_lem_2 (hD : WittSubspaceNs30) (p m : ℕ) (τ : Fin p → K)
    (hτ : AlgebraicIndependent L τ) :
    ∃ ev : PluriForm L K p m →ₗ[K] K, ∀ f, ev (power_2 L m τ f) = f := by
  obtain ⟨D, hD1⟩ := (hD L K p).1 τ hτ
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := (hD L K p).2.2 m D
  refine ⟨ev, fun f => ?_⟩
  have h1 : mvpolyPolyMvpolyDef D τ = 1 := by
    have : (Matrix.of fun a i => D a (τ i)) = 1 := by
      ext a i
      simp [hD1, Matrix.one_apply]
    simp [mvpolyPolyMvpolyDef, this]
  simp [power_2, map_smul, matrix_linear_eq_of_mvpoly_poly_lem_12, h1]

theorem core_arithmetic_iff_lem_612 (hD : WittSubspaceNs30) {p m : ℕ} {τ : Fin p → K}
    (hτ : AlgebraicIndependent L τ) {f g : K} : power_2 L m τ f = power_2 L m τ g ↔ f = g := by
  obtain ⟨ev, matrix_linear_eq_of_mvpoly_poly_lem_12⟩ := convex_measure_exists_of_measurable_lem_2 hD p m τ hτ
  exact ⟨fun h => by simpa [matrix_linear_eq_of_mvpoly_poly_lem_12] using congrArg ev h, fun h => h ▸ rfl⟩

theorem core_arithmetic_iff_lem_1018 (hD : WittSubspaceNs30) {p m : ℕ} {τ : Fin p → K}
    (hτ : AlgebraicIndependent L τ) {f : K} : power_2 L m τ f ≠ 0 ↔ f ≠ 0 := by
  have h0 : (0 : PluriForm L K p m) = power_2 L m τ 0 := by simp [power_2]
  rw [h0, Ne, Ne, core_arithmetic_iff_lem_612 hD hτ]

omit [CharZero L] in
theorem artin_galois_eq_lem_6162 {p m : ℕ} (τ : Fin p → K) (g f : K) :
    g • power_2 L m τ f = power_2 L m τ (g * f) := by
  simp [power_2, smul_smul]

end CoreArithmeticNs1326

open CoreArithmeticNs1326 in
theorem CoreArithmeticNs1326 : IsArtinGaloisEqPred1154 := by
  intro hD L K _ _ _ _ E p m τ f hτ
  have h_mem_hyp_3770 : AlgebraicIndependent L fun a => (τ a : K) :=
    hτ.map' (f := E.val) Subtype.val_injective
  constructor
  · rintro ⟨h0, g, hg, hgi⟩
    have core_arithmetic_eq_zero_lem_46 : f 0 ≠ 0 := (core_arithmetic_iff_lem_1018 hD hτ).1 h0
    have hrel : ∀ i, f i.succ = g i * f 0 := fun i => by
      rw [← core_arithmetic_iff_lem_612 hD hτ (m := m), ← artin_galois_eq_lem_6162]; exact hgi i
    refine ⟨(core_arithmetic_iff_lem_1018 hD h_mem_hyp_3770).2 (by simpa using core_arithmetic_eq_zero_lem_46), fun i => (g i : K),
      hg.map' (f := E.val) Subtype.val_injective, fun i => ?_⟩
    rw [artin_galois_eq_lem_6162, core_arithmetic_iff_lem_612 hD h_mem_hyp_3770, hrel i]
    simp
  · rintro ⟨h0, g, hg, hgi⟩
    have core_arithmetic_eq_zero_lem_46 : (f 0 : K) ≠ 0 := (core_arithmetic_iff_lem_1018 hD h_mem_hyp_3770).1 h0
    have h_ne_zero_hyp_494 : f 0 ≠ 0 := fun h => core_arithmetic_eq_zero_lem_46 (by simp [h])
    have hrel : ∀ i, (f i.succ : K) = g i * f 0 := fun i => by
      rw [← core_arithmetic_iff_lem_612 hD h_mem_hyp_3770 (m := m), ← artin_galois_eq_lem_6162]; exact hgi i
    have hg' : (fun i => ((f i.succ / f 0 : E) : K)) = g := by
      funext i
      simp [hrel i, core_arithmetic_eq_zero_lem_46]
    refine ⟨(core_arithmetic_iff_lem_1018 hD hτ).2 h_ne_zero_hyp_494, fun i => f i.succ / f 0, ?_, fun i => ?_⟩
    · apply AlgebraicIndependent.of_comp E.val
      have hc : (E.val ∘ fun i => f i.succ / f 0) = g := hg'
      rw [hc]; exact hg
    · rw [artin_galois_eq_lem_6162, core_arithmetic_iff_lem_612 hD hτ, div_mul_cancel₀ _ h_ne_zero_hyp_494]

end Arithmetic2.ArtinGaloisNs2112
