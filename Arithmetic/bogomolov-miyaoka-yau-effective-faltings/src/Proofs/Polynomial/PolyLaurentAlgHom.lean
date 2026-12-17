import Proofs.Polynomial.PolyLaurentSubmoduleInjective
import Proofs.Polynomial.PolyLaurentAlgHomEq2

noncomputable section

open Set Filter Topology Metric Polynomial
open scoped LaurentSeries

namespace aux_sym_5167.aux_sym_7962.AuxNs5282
open AuxNs3968

theorem aux_lem_23199 : auxDef_6990 := by
  intro cl aux_sym_8265 dl aux_sym_1028 aux_sym_1860 fr g k d C a u B hk hg hd hF hB hinj ⟨β, n, _, h₂, h₃, h₄⟩
  obtain ⟨-, hC, hp⟩ := hF.choose_spec.2.2 0 (mem_ball_self hF.choose_spec.1)
  have hA := aux_sym_8265.1 g _ hC
  let φ : (C 0).ring := ⟨_, (((cl g ℂ _ hC).2.2.2.1 k hg _).2 ⟨a, rfl⟩).1⟩
  let f : (C 0).ring := ⟨(C 0).f (k + 1), Algebra.subset_adjoin ⟨k + 1, rfl⟩⟩
  have hu : AuxNs3650 φ f (u 0) := hp φ f rfl rfl
  obtain ⟨i, hn, -⟩ := hB.aux_sym_8186 aux_sym_8265 hA
  obtain ⟨hB₀, hc⟩ := alg_hom_complex_mem_of_laurent_lem aux_sym_8265 dl aux_sym_1028 hA hB hk hd hu h₂ h₃
  obtain ⟨b, h, hb, h_step_29025⟩ := fr g k d C a u β φ f hk hg hF rfl rfl
  obtain ⟨c, hc₀, hs⟩ := h₄ b hb
  have aux_sym_8036 : φ - algebraMap ℂ _ β ≠ 0 := fun h₀ => by
    have h : φ.1 = algebraMap ℂ ℂ⸨X⸩ β := congrArg Subtype.val (sub_eq_zero.1 h₀)
    have h' := hu.1.1
    rw [h, laurent_alg_hom_eq_lem_2, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne (by omega)] at h'
    exact zero_ne_one h'
  have hβ : ∀ x : B →ₐ[ℂ] ℂ, x.comp (Subalgebra.inclusion i) ∈ aux_sym_6131 _ B →
      x (Subalgebra.inclusion i φ) = β := fun x hx => by
    have h := hx _ hc
    rw [map_pow, map_sub, AlgHom.commutes] at h
    exact sub_eq_zero.1 (pow_eq_zero_iff'.1 h).1
  exact aux_mem_lem_1673 aux_sym_8265 aux_sym_1860 hA hB₀ i (pow_ne_zero g aux_sym_8036) hc fun x hx x' hx' =>
    eq_of_laurent_alg_hom_lem dl aux_sym_1028 i hB₀ hn hk hu (fun z => b (0, z)) h h_step_29025 hc₀ hs (hβ x hx)
      (hinj φ rfl hx hx' ((hβ x hx).trans (hβ x' hx').symm))

end aux_sym_5167.aux_sym_7962.AuxNs5282
