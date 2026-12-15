import Proofs.ArtinGalois.ArtinGaloisNs2434Lift

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148

open Arithmetic2.CoreArithmeticNs3662 ArtinGaloisNs2434

theorem coprime_eq_lem_48 : IsPolynomialRingsEqPred1224 := by
  intro hL hP hD hS g hg
  have hcop : (2 * g + 1).Coprime (2 * g + 2) := by
    rw [show 2 * g + 2 = 1 + (2 * g + 1) by ring]
    exact Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
  obtain ⟨Ω, F, _, _, _, _, _, c, x, y, P, s, matrix_linear_eq_lem_8968, hgen, matrix_linear_mem_lem_1702, hs, halg⟩ :=
    hS g (2 * g + 1) (2 * g + 2) (by omega) (by omega) hcop (by
      rw [show 2 * g + 1 - 1 = 2 * g by omega, show 2 * g + 2 - 1 = 2 * g + 1 by omega]
      nlinarith)
  have hx0 : ∀ e : Ω, x ≠ algebraMap Ω F e := by
    intro e he
    have h1 := matrix_linear_eq_lem_8968.pole.1
    by_cases he0 : e = 0
    · rw [he, he0, map_zero, P.artin_galois_eq_zero_lem_4] at h1
      omega
    · rw [he, hL.val_fld_270 Ω F P e he0] at h1
      omega
  obtain ⟨D, h_coeff_ne_zero_hyp_14⟩ := hL.val_fld_2444 Ω F x hx0
  let X : Frame Ω F := ⟨x, D, h_coeff_ne_zero_hyp_14⟩
  obtain ⟨θ, h_step_hyp_2692, h_step_hyp_9602, -, -⟩ := (hP Ω F X).2
  obtain ⟨h_finrank_hyp_50, h_step_hyp_36750⟩ := finrank_eq_lem_44 hD Ω matrix_linear_mem_lem_1702
  obtain ⟨h_finite_hyp_10, h_step_hyp_19420⟩ := finrank_le_of_coprime_lem hL hP hD X rfl matrix_linear_eq_lem_8968 hcop (by omega) (by omega)
    (by omega) (by omega) halg
  have det_exists_lem_30 := finrank_le_lem_328 hL hP X θ h_step_hyp_9602
  have h_le_hyp_668 := finrank_eq_lem_290 hL X
  have : FiniteDimensional Ω (X.R 2 0) := hL.val_fld_3990 Ω F _
  have hrn := LinearMap.finrank_range_add_finrank_ker (θ.domRestrict (submoduleDef_242 Ω))
  have hle : Module.finrank Ω (LinearMap.range (θ.domRestrict (submoduleDef_242 Ω))) ≤
      Module.finrank Ω (X.R 2 0) :=
    (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq).le
  have h_sum_hyp_218 := Subspace.dual_finrank_eq (K := Ω) (V := X.R 2 0)
  have h_norm_hyp_92 : genus Ω F = g := by
    omega
  have htop : LinearMap.range (θ.domRestrict (submoduleDef_242 Ω)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [h_sum_hyp_218]
    omega
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, X, s,
    h_norm_hyp_92, matrix_linear_mem_lem_1702, ?_⟩
  intro q hq matrix_linear_exists_of_surj_lem
  by_contra polynomial_rings_eq_lem_1442
  have h_step_hyp_23164 : (⟨q, hq⟩ : X.R 2 0) ≠ 0 := fun h => polynomial_rings_eq_lem_1442 (congrArg Subtype.val h)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual Ω (X.R 2 0), φ ⟨q, hq⟩ ≠ 0 := by
    by_contra h
    exact h_step_hyp_23164 ((Module.forall_dual_apply_eq_zero_iff Ω _).mp fun φ => by_contra fun h' => h ⟨φ, h'⟩)
  obtain ⟨d, hd⟩ : φ ∈ LinearMap.range (θ.domRestrict (submoduleDef_242 Ω)) := htop ▸ Submodule.mem_top
  obtain ⟨hlift, -⟩ := artin_galois_eq_lem_68 hP X ((d : Derivation ℤ Ω Ω), 0)
  have h1 := matrix_linear_exists_of_surj_lem d _ d.2 hlift
  rw [h_step_hyp_2692 d _ hlift ⟨q, hq⟩] at h1
  apply hφ
  rw [← hd]
  exact h1

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs2148
