import Proofs.MatrixLinear.LinearRecurrenceNs130Inj220
import Proofs.LinearRecurrence.LinearRecurrenceNs130LinearRecurrenceSeparable

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace Arithmetic2.MilnorWood.LinearRecurrenceNs130
open Genus

theorem core_arithmetic_eq_lem_17884 : IsArtinGaloisEqPred1094 := by
  intro cl convexMeasureDef_662 dl matrix_linear_le_of_matrix_lem_2 core_arithmetic_eq_lem_3926 fr g k d C a u B hk hg hd hF hB hinj ⟨β, n, _, h₂, h₃, h₄⟩
  obtain ⟨-, hC, hp⟩ := hF.choose_spec.2.2 0 (mem_ball_self hF.choose_spec.1)
  have hA := convexMeasureDef_662.1 g _ hC
  let φ : (C 0).ring := ⟨_, (((cl g ℂ _ hC).2.2.2.1 k hg _).2 ⟨a, rfl⟩).1⟩
  let f : (C 0).ring := ⟨(C 0).f (k + 1), Algebra.subset_adjoin ⟨k + 1, rfl⟩⟩
  have hu : MatrixLinearNs1476 φ f (u 0) := hp φ f rfl rfl
  obtain ⟨i, hn, -⟩ := hB.witt_subspace_eq_of_mvpoly_poly_lem_350 convexMeasureDef_662 hA
  obtain ⟨hB₀, hc⟩ := core_arithmetic_mem_lem_1282 convexMeasureDef_662 dl matrix_linear_le_of_matrix_lem_2 hA hB hk hd hu h₂ h₃
  obtain ⟨b, h, hb, h_tendsto_hyp_68⟩ := fr g k d C a u β φ f hk hg hF rfl rfl
  obtain ⟨c, hc₀, hs⟩ := h₄ b hb
  have coeff_ne_zero_of_val_lem : φ - algebraMap ℂ _ β ≠ 0 := fun h₀ => by
    have h : φ.1 = algebraMap ℂ ℂ⸨X⸩ β := congrArg Subtype.val (sub_eq_zero.1 h₀)
    have h' := hu.1.1
    rw [h, deriv_eq_lem_10, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)] at h'
    exact zero_ne_one h'
  have hβ : ∀ x : B →ₐ[ℂ] ℂ, x.comp (Subalgebra.inclusion i) ∈ IsAbsEqZeroPred18 _ B →
      x (Subalgebra.inclusion i φ) = β := fun x hx => by
    have h := hx _ hc
    rw [map_pow, map_sub, AlgHom.commutes] at h
    exact sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1
  exact matrix_linear_mem_of_abs_lem_6 convexMeasureDef_662 core_arithmetic_eq_lem_3926 hA hB₀ i (pow_ne_zero g coeff_ne_zero_of_val_lem) hc fun x hx x' hx' =>
    linear_recurrence_prop_of_separable_lem dl matrix_linear_le_of_matrix_lem_2 i hB₀ hn hk hu (fun z => b (0, z)) h h_tendsto_hyp_68 hc₀ hs (hβ x hx)
      (hinj φ rfl hx hx' ((hβ x hx).trans (hβ x' hx').symm))

end Arithmetic2.MilnorWood.LinearRecurrenceNs130
