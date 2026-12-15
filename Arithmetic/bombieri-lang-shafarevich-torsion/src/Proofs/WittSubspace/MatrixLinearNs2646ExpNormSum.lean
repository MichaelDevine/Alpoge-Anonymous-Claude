import Proofs.WittSubspace.MatrixLinearNs2646PolynomialRingsNs1832
import Proofs.MatrixLinear.WittSubspaceNs66MatrixLinearEq

noncomputable section
namespace Arithmetic2.Variants.PointBounds.MatrixLinearNs2646
open MvPolynomial NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66
open Fintype (card)

namespace WittSubspaceNs850

theorem exp_norm_sum_le_lem_6 {N m : ℕ} (hN : 1 ≤ N) (hm : m ≠ 0) (B : ℝ) (a b : Fin N → ℂ)
    (ha : ∀ j, ‖a j‖ ≤ 2 * Real.exp (m * B)) (hb : ∀ j, ‖b j‖ ≤ 1) :
    ‖∑ j, a j * b j‖ ≤ (2 * N * Real.exp B) ^ m := by
  have h1 : ‖∑ j, a j * b j‖ ≤ N * (2 * Real.exp (m * B)) := by
    refine (_root_.norm_sum_le _ _).trans ?_
    calc ∑ j, ‖a j * b j‖ ≤ ∑ _j : Fin N, 2 * Real.exp (m * B) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul]
          calc ‖a j‖ * ‖b j‖ ≤ (2 * Real.exp (m * B)) * 1 :=
                mul_le_mul (ha j) (hb j) (norm_nonneg _) (by positivity)
            _ = 2 * Real.exp (m * B) := mul_one _
      _ = N * (2 * Real.exp (m * B)) := by simp
  have h2 : (2 * N : ℝ) ≤ (2 * N) ^ m := le_self_pow₀ (by norm_cast; omega) hm
  calc ‖∑ j, a j * b j‖ ≤ N * (2 * Real.exp (m * B)) := h1
    _ = (2 * N) * Real.exp B ^ m := by rw [Real.exp_nat_mul]; ring
    _ ≤ (2 * N) ^ m * Real.exp B ^ m := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = (2 * N * Real.exp B) ^ m := (mul_pow _ _ _).symm

end WittSubspaceNs850

open WittSubspaceNs850 in
theorem witt_subspace_exists_lem_160 : WittSubspaceNs850 := by
  intro h_step_hyp_21262 h_zmod_eq_hyp_14 cardDef_78 convexMeasureDef_844 F γ σ E _ _ _ _ _ _ _ _ _ _ s r n N 𝒮 ρ c B R y z q t₀ h_step_hyp_47282 D ω hW hN hy hq hD h_step_hyp_13630 hω
    h_abs_mem_hyp_8 t ϑ hreg b
  obtain ⟨π, hπ⟩ : ∃ π : E →ₗ[F] F, ∀ a, π a = Algebra.trace F E (ω * (algebraMap F E (D : F) * a)) :=
    ⟨Algebra.trace F E ∘ₗ LinearMap.mulLeft F ω ∘ₗ LinearMap.mulLeft F (algebraMap F E (D : F)), fun _ => rfl⟩
  have h_eq_hyp_4440 : (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) = π ∘ z b :=
    funext fun k => (hπ (z b k)).symm
  have h_eq_hyp_6888 := MatrixLinearNs1162.witt_subspace_prop_lem_56 𝒮 (algebraMap F E) hreg
  have h_step_hyp_56586 : 𝒮.IsDerivSumEqZeroPred2 ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (z b) :=
    (hW.2.2.2 E (algebraMap F E ∘ t) (algebraMap F E ϑ) h_eq_hyp_6888 b).1
  refine ⟨h_eq_hyp_4440 ▸ (h_step_hyp_21262 F E γ σ s r 𝒮 ρ π c t ϑ).2 (z b) h_step_hyp_56586, fun I v hI core_arithmetic_eq_lem_15176 l => ?_⟩
  rw [h_eq_hyp_4440] at core_arithmetic_eq_lem_15176 ⊢
  have hIE : 𝒮.mvpolyPolyMvpolyDef (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) I ≠ 0 := by
    rw [MatrixLinearNs1162.matrix_linear_eq_lem_3638]
    exact (map_ne_zero _).2 hI
  obtain ⟨u, hu⟩ := MatrixLinearNs1162.sum_eq_lem_276 𝒮 hIE (z b)
  have h_step_hyp_8128 : ∀ l', 𝒮.polynomialRingsDef_630 c t ϑ (Sum.elim (π ∘ z b) (π ∘ u)) l' =
      π (𝒮.polynomialRingsDef_630 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l') := by
    intro l'
    rw [(h_step_hyp_21262 F E γ σ s r 𝒮 ρ π c t ϑ).1 (Sum.elim (z b) u) l', Sum.comp_elim]
  have hvu : π ∘ u = v := MatrixLinearNs1162.matrix_linear_eq_lem_6414 𝒮 hI (π ∘ z b)
    (fun j => by rw [h_step_hyp_8128, hu j, map_zero]) core_arithmetic_eq_lem_15176
  rw [← hvu, h_step_hyp_8128, hπ]
  set x := algebraMap F E (D : F) *
    𝒮.polynomialRingsDef_630 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l
  obtain ⟨e, f, he, hff, hfi, hx⟩ := h_zmod_eq_hyp_14 F γ σ E s r n N 𝒮 ρ c B y z q t₀ h_step_hyp_47282 D hW hN hy hq hD h_step_hyp_13630 t ϑ hreg b I u
    hI hu l
  refine ⟨fun w hw => cardDef_78 F E w n N x ω e f (fun k j => (he k j).1) (fun k j => hff k j w hw) hω hx,
    fun w hw => ?_⟩
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (Nat.succ_pos n)) hN
  refine convexMeasureDef_844 F E w n x ω (fun k => ∑ j, e k j * algebraMap F E (f k j)) (2 * N * Real.exp B) R (by positivity)
    (fun τ hτ => ⟨fun k => ?_, h_abs_mem_hyp_8 τ⟩) hx
  rw [map_sum]
  simp only [map_mul]
  refine exp_norm_sum_le_lem_6 hN1 (by omega) B _ _ (fun j => (he k j).2 τ) (fun j => ?_)
  have := hfi k j w hw
  rw [← hτ, InfinitePlace.apply] at this
  exact this

end Arithmetic2.Variants.PointBounds.MatrixLinearNs2646
