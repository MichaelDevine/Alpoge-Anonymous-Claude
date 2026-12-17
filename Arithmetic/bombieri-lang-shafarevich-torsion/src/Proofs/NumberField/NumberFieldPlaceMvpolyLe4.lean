import Proofs.NumberField.NumberFieldPlaceMvpoly53
import Proofs.MvPolynomial.MvpolyPolyMatrixEq14

noncomputable section
namespace aux_sym_5167.AuxNs105.AuxNs395.AuxNs6212
open MvPolynomial NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391
open Fintype (card)

namespace AuxNs4835

theorem norm_exp_le_of_complex_lem_40 {N m : ℕ} (hN : 1 ≤ N) (hm : m ≠ 0) (B : ℝ) (a b : Fin N → ℂ)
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

end AuxNs4835

open AuxNs4835 in
theorem aux_lem_26733 : AuxNs4835 := by
  intro h_step_18801 h_step_12015 aux_sym_7634 aux_sym_10283 F γ σ E _ _ _ _ _ _ _ _ _ _ s r n N 𝒮 ρ c B R y z q t₀ h_step_41793 D ω hW hN hy hq hD h_step_12033 hω
    h_step_28782 t ϑ hreg b
  obtain ⟨π, hπ⟩ : ∃ π : E →ₗ[F] F, ∀ a, π a = Algebra.trace F E (ω * (algebraMap F E (D : F) * a)) :=
    ⟨Algebra.trace F E ∘ₗ LinearMap.mulLeft F ω ∘ₗ LinearMap.mulLeft F (algebraMap F E (D : F)), fun _ => rfl⟩
  have h_step_25499 : (fun k => Algebra.trace F E (ω * (algebraMap F E (D : F) * z b k))) = π ∘ z b :=
    funext fun k => (hπ (z b k)).symm
  have h_step_39524 := MvpolyPolyNs38.aux_lem_1757 𝒮 (algebraMap F E) hreg
  have h_step_50088 : 𝒮.mvpolyAevalSumDef_11 ρ (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (z b) :=
    (hW.2.2.2 E (algebraMap F E ∘ t) (algebraMap F E ϑ) h_step_39524 b).1
  refine ⟨h_step_25499 ▸ (h_step_18801 F E γ σ s r 𝒮 ρ π c t ϑ).2 (z b) h_step_50088, fun I v hI aux_sym_6589 l => ?_⟩
  rw [h_step_25499] at aux_sym_6589 ⊢
  have hIE : 𝒮.aux_sym_14 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) I ≠ 0 := by
    rw [MvpolyPolyNs38.aux_eq_lem_4395]
    exact (map_ne_zero _).2 hI
  obtain ⟨u, hu⟩ := MvpolyPolyNs38.aux_lem_3257 𝒮 hIE (z b)
  have h_step_7145 : ∀ l', 𝒮.auxDef_7086 c t ϑ (Sum.elim (π ∘ z b) (π ∘ u)) l' =
      π (𝒮.auxDef_7086 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l') := by
    intro l'
    rw [(h_step_18801 F E γ σ s r 𝒮 ρ π c t ϑ).1 (Sum.elim (z b) u) l', Sum.comp_elim]
  have hvu : π ∘ u = v := MvpolyPolyNs38.aux_eq_lem_7524 𝒮 hI (π ∘ z b)
    (fun j => by rw [h_step_7145, hu j, map_zero]) aux_sym_6589
  rw [← hvu, h_step_7145, hπ]
  set x := algebraMap F E (D : F) *
    𝒮.auxDef_7086 (algebraMap F E ∘ c) (algebraMap F E ∘ t) (algebraMap F E ϑ) (Sum.elim (z b) u) l
  obtain ⟨e, f, he, hff, hfi, hx⟩ := h_step_12015 F γ σ E s r n N 𝒮 ρ c B y z q t₀ h_step_41793 D hW hN hy hq hD h_step_12033 t ϑ hreg b I u
    hI hu l
  refine ⟨fun w hw => aux_sym_7634 F E w n N x ω e f (fun k j => (he k j).1) (fun k j => hff k j w hw) hω hx,
    fun w hw => ?_⟩
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (Nat.succ_pos n)) hN
  refine aux_sym_10283 F E w n x ω (fun k => ∑ j, e k j * algebraMap F E (f k j)) (2 * N * Real.exp B) R (by positivity)
    (fun τ hτ => ⟨fun k => ?_, h_step_28782 τ⟩) hx
  rw [map_sum]
  simp only [map_mul]
  refine norm_exp_le_of_complex_lem_40 hN1 (by omega) B _ _ (fun j => (he k j).2 τ) (fun j => ?_)
  have := hfi k j w hw
  rw [← hτ, InfinitePlace.apply] at this
  exact this

end aux_sym_5167.AuxNs105.AuxNs395.AuxNs6212
