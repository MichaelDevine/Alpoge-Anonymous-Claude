import Proofs.IntermediateField.IntermediateFieldDerivationFinrankEq2

namespace aux_sym_5167.AuxNs6291.AuxNs4657

open aux_sym_5167.AuxNs6291 AuxNs5362

theorem aux_lem_24669 : auxDef_10399 := by
  intro hL hP hD hS g hg
  have hcop : (2 * g + 1).Coprime (2 * g + 2) := by
    rw [show 2 * g + 2 = 1 + (2 * g + 1) by ring]
    exact Nat.coprime_add_self_right.mpr (Nat.coprime_one_right _)
  obtain ⟨Ω, F, _, _, _, _, _, c, x, y, P, s, aux_sym_7039, hgen, aux_sym_6778, hs, halg⟩ :=
    hS g (2 * g + 1) (2 * g + 2) (by omega) (by omega) hcop (by
      rw [show 2 * g + 1 - 1 = 2 * g by omega, show 2 * g + 2 - 1 = 2 * g + 1 by omega]
      nlinarith)
  have hx0 : ∀ e : Ω, x ≠ algebraMap Ω F e := by
    intro e he
    have h1 := aux_sym_7039.pole.1
    by_cases he0 : e = 0
    · rw [he, he0, map_zero, P.aux_sym_210] at h1
      omega
    · rw [he, hL.fld_124 Ω F P e he0] at h1
      omega
  obtain ⟨D, h_step_14152⟩ := hL.aux_sym_4124 Ω F x hx0
  let X : Frame Ω F := ⟨x, D, h_step_14152⟩
  obtain ⟨θ, h_step_2325, h_step_8447, -, -⟩ := (hP Ω F X).2
  obtain ⟨h_step_42508, h_step_32441⟩ := finrank_eq_of_complex_lem hD Ω aux_sym_6778
  obtain ⟨h_step_2547, h_step_17187⟩ := finrank_le_of_intermediate_field_coprime_lem hL hP hD X rfl aux_sym_7039 hcop (by omega) (by omega)
    (by omega) (by omega) halg
  have aux_sym_5181 := finrank_linear_map_le_lem_4 hL hP X θ h_step_8447
  have h_step_2433 := finrank_eq_lem_74 hL X
  have : FiniteDimensional Ω (X.R 2 0) := hL.fld_1753 Ω F _
  have hrn := LinearMap.finrank_range_add_finrank_ker (θ.domRestrict (derivationSubmoduleComplexDef Ω))
  have hle : Module.finrank Ω (LinearMap.range (θ.domRestrict (derivationSubmoduleComplexDef Ω))) ≤
      Module.finrank Ω (X.R 2 0) :=
    (Submodule.finrank_le _).trans (Subspace.dual_finrank_eq).le
  have h_step_35907 := Subspace.dual_finrank_eq (K := Ω) (V := X.R 2 0)
  have h_step_31969 : aux_sym_2928 Ω F = g := by
    omega
  have htop : LinearMap.range (θ.domRestrict (derivationSubmoduleComplexDef Ω)) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [h_step_35907]
    omega
  refine ⟨Ω, F, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, X, s,
    h_step_31969, aux_sym_6778, ?_⟩
  intro q hq aux_sym_1427
  by_contra aux_sym_2439
  have h_step_20504 : (⟨q, hq⟩ : X.R 2 0) ≠ 0 := fun h => aux_sym_2439 (congrArg Subtype.val h)
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual Ω (X.R 2 0), φ ⟨q, hq⟩ ≠ 0 := by
    by_contra h
    exact h_step_20504 ((Module.forall_dual_apply_eq_zero_iff Ω _).mp fun φ => by_contra fun h' => h ⟨φ, h'⟩)
  obtain ⟨d, hd⟩ : φ ∈ LinearMap.range (θ.domRestrict (derivationSubmoduleComplexDef Ω)) := htop ▸ Submodule.mem_top
  obtain ⟨hlift, -⟩ := eq_of_derivation_lem_3 hP X ((d : Derivation ℤ Ω Ω), 0)
  have h1 := aux_sym_1427 d _ d.2 hlift
  rw [h_step_2325 d _ hlift ⟨q, hq⟩] at h1
  apply hφ
  rw [← hd]
  exact h1

end aux_sym_5167.AuxNs6291.AuxNs4657
