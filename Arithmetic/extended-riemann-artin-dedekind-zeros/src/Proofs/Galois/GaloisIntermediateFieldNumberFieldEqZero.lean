module

public import Proofs.DedekindQuotientConditions
public import Proofs.IntermediateField.IntermediateFieldNumberFieldSubmoduleLe
public import Proofs.Matrix.MatrixTraceSubmoduleIff
public import Proofs.Submodule.TraceSubmoduleLinearMapEq2
public import Proofs.Submodule.TraceFinrankSubmodule
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldEq29
public import Proofs.Galois.GaloisIntermediateFieldNumberField45
public import Proofs.Galois.GaloisNumberFieldPlaceLe11
public import Proofs.Galois.GaloisNumberFieldTraceLe
public import Proofs.NumberField.NumberFieldIdealComplexLe
public import Proofs.Galois.GaloisIntermediateFieldNumberFieldExists
public import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace aux_sym_10207.AuxNs4469

open NumberField

theorem finrank_complex_eq_zero_of_subgroup_lem {G : Type} [Group G] [Fintype G] {H H' : Subgroup G} (h : H ≤ H') :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = subgroup_complex_aux H (fun _ => 1) g - subgroup_complex_aux H' (fun _ => 1) g) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  obtain ⟨W, aux_sym_7635, aux_sym_4725, aux_sym_5959, ρ, hχ, h0⟩ := finrank_complex_eq_zero_of_submodule_lem (linearMapComplexDef_2 (G := G)) (auxDef_12973 H')
    (auxDef_12973 H) (le_of_subgroup_lem_3 h) (fun g => mem_of_subgroup_lem_24 H' g) (fun g => mem_of_subgroup_lem_24 H g)
    (fun y _ hy => mem_of_subgroup_complex_lem H' hy)
  refine ⟨W, aux_sym_7635, aux_sym_4725, aux_sym_5959, ρ, fun g => ?_, h0⟩
  rw [hχ g, eq_of_subgroup_lem_12, eq_of_subgroup_lem_12]

theorem finrank_complex_eq_zero_of_subgroup_lem_2 {G : Type} [Group G] [Fintype G] (H₁ H₂ : Subgroup G) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (_ : FiniteDimensional ℂ W)
      (ρ : Representation ℂ G W),
      (∀ g, ρ.character g = (subgroup_complex_aux (H₁ ⊓ H₂) (fun _ => 1) g + subgroup_complex_aux (H₁ ⊔ H₂) (fun _ => 1) g) -
        (subgroup_complex_aux H₁ (fun _ => 1) g + subgroup_complex_aux H₂ (fun _ => 1) g)) ∧
        Module.finrank ℂ ρ.invariants = 0 := by
  have hU : auxDef_12973 H₁ ⊔ auxDef_12973 H₂ ≤ auxDef_12973 (H₁ ⊓ H₂) :=
    sup_le (le_of_subgroup_lem_3 inf_le_left) (le_of_subgroup_lem_3 inf_le_right)
  have hm : ∀ g, ∀ x ∈ auxDef_12973 H₁ ⊔ auxDef_12973 H₂, linearMapComplexDef_2 g x ∈ auxDef_12973 H₁ ⊔ auxDef_12973 H₂ := by
    intro g x hx
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
    rw [map_add]
    exact Submodule.add_mem_sup (mem_of_subgroup_lem_24 H₁ g a ha) (mem_of_subgroup_lem_24 H₂ g b hb)
  obtain ⟨W, aux_sym_7635, aux_sym_4725, aux_sym_5959, ρ, hχ, h0⟩ := finrank_complex_eq_zero_of_submodule_lem (linearMapComplexDef_2 (G := G))
    (auxDef_12973 H₁ ⊔ auxDef_12973 H₂) (auxDef_12973 (H₁ ⊓ H₂)) hU hm (fun g => mem_of_subgroup_lem_24 _ g)
    (fun y _ hy => Submodule.mem_sup_left (mem_of_subgroup_complex_lem H₁ hy))
  refine ⟨W, aux_sym_7635, aux_sym_4725, aux_sym_5959, ρ, fun g => ?_, h0⟩
  have hs := eq_of_submodule_linear_map_lem_5 (linearMapComplexDef_2 g) (auxDef_12973 H₁) (auxDef_12973 H₂) (mem_of_subgroup_lem_24 H₁ g)
    (mem_of_subgroup_lem_24 H₂ g)
  rw [eq_of_subgroup_lem_28, eq_of_subgroup_lem_12, eq_of_subgroup_lem_12, eq_of_subgroup_lem_12] at hs
  rw [hχ g, eq_of_subgroup_lem_12]
  linear_combination (-1 : ℂ) * hs

section Log

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

theorem eq_of_complex_lem_121 (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    complexSumDef_24 (fun g => φ g - ψ g) s = complexSumDef_24 φ s - complexSumDef_24 ψ s := by
  have e : (fun g => φ g - ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (if b then (1 : ℂ) else -1) *
        (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool, sub_eq_add_neg]
  rw [e, AuxNs135.sum_eq_of_complex_finset_lem_6 Finset.univ (fun b : Bool => if b then (1 : ℂ) else -1)
    (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool, sub_eq_add_neg]

theorem eq_of_complex_lem_590 (φ ψ : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    complexSumDef_24 (fun g => φ g + ψ g) s = complexSumDef_24 φ s + complexSumDef_24 ψ s := by
  have e : (fun g => φ g + ψ g) =
      fun g => ∑ b ∈ (Finset.univ : Finset Bool), (1 : ℂ) * (if b then φ else ψ) g := by
    funext g
    simp [Fintype.sum_bool]
  rw [e, AuxNs135.sum_eq_of_complex_finset_lem_6 Finset.univ (fun _ : Bool => (1 : ℂ)) (fun b => if b then φ else ψ) hs]
  simp [Fintype.sum_bool]

end Log

theorem complex_exp_of_galois_lem {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M]
    [IsGalois ℚ M] [Algebra K M] [IsGalois K M] {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (complexSumDef_24 (K := ℚ) (L := M) (subgroup_complex_aux (algHomSubgroupDef_2 K M) (fun _ => 1)) s) := by
  rw [← AuxNs135.complex_exp_eq_of_galois_lem (L := M) hs]
  congr 1
  exact (AuxNs135.eq_of_galois_complex_lem (M := M) (fun _ : Gal(M/K) => (1 : ℂ)) hs).symm

theorem complex_exp_of_galois_lem_2 {M₀ M : Type} [Field M₀] [NumberField M₀] [Field M] [NumberField M]
    [Algebra M₀ M] [IsGalois ℚ M] (K : IntermediateField ℚ M₀) {s : ℂ} (hs : 1 < s.re) :
    dedekindZeta K s =
      Complex.exp (complexSumDef_24 (K := ℚ) (L := M) (subgroup_complex_aux (intermediateFieldAlgHomSubgroupDef_2 K M) (fun _ => 1)) s) := by
  haveI : IsGalois K M := IsGalois.tower_top_of_isGalois ℚ K M
  rw [complex_exp_of_galois_lem (K := K) (M := M) hs, eq_of_intermediate_field_number_field_lem K]

theorem complex_deriv_lt_of_galois_lem (h : galoisNumberFieldAlgHomDef) {M : Type} [Field M] [NumberField M]
    [IsGalois ℚ M] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ Gal(M/ℚ) W) (h0 : Module.finrank ℂ ρ.invariants = 0) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, 1 < s.re → Complex.exp (complexSumDef_24 (complexDef_448 ρ) s) = f s := by
  obtain ⟨hex, hP⟩ := h ℚ M W ρ
  choose P h_step_22719 using hex
  obtain ⟨f, hf, aux_sym_8200⟩ := hP P h_step_22719
  refine ⟨f, hf, fun s hs => ?_⟩
  have h1 := aux_sym_8200 s hs
  rw [h0, pow_zero, div_one] at h1
  exact (AuxNs135.ideal_complex_of_galois_lem ρ P h_step_22719 hs).unique h1

theorem aux_lem_26267 (h : galoisNumberFieldAlgHomDef) : numberFieldComplexDerivDef_3 := by
  intro K L _ _ _ _ _
  obtain ⟨M, _, _, _, _, _, _, _⟩ := AuxNs1394.aux_lem_2917 K L
  haveI : IsGalois L M := IsGalois.tower_top_of_isGalois K L M
  obtain ⟨W, _, _, _, ρ, hχ, h0⟩ := finrank_complex_eq_zero_of_subgroup_lem (le_of_number_field_lem_54 (K := K) (L := L) (M := M))
  obtain ⟨f, hf, hfe⟩ := complex_deriv_lt_of_galois_lem h ρ h0
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [complex_exp_of_galois_lem (K := L) (M := M) hs, complex_exp_of_galois_lem (K := K) (M := M) hs, ← hfe s hs,
    ← Complex.exp_add]
  congr 1
  have hc : complexDef_448 ρ = fun g => subgroup_complex_aux (algHomSubgroupDef_2 L M) (fun _ => 1) g -
      subgroup_complex_aux (algHomSubgroupDef_2 K M) (fun _ => 1) g := funext fun g => hχ g
  rw [hc, eq_of_complex_lem_121 _ _ hs]
  ring

theorem aux_lem_8253 (h : galoisNumberFieldAlgHomDef) : intermediateFieldNumberFieldComplexDef := by
  intro M₀ _ _ K₁ K₂
  obtain ⟨M, _, _, h_step_26690, _, h_step_43384, _, h_step_35964⟩ := AuxNs1394.aux_lem_2917 ℚ M₀
  clear h_step_35964 h_step_43384 h_step_26690
  obtain ⟨W, _, _, _, ρ, hχ, h0⟩ := finrank_complex_eq_zero_of_subgroup_lem_2 (intermediateFieldAlgHomSubgroupDef_2 K₁ M) (intermediateFieldAlgHomSubgroupDef_2 K₂ M)
  obtain ⟨f, hf, hfe⟩ := complex_deriv_lt_of_galois_lem h ρ h0
  refine ⟨f, hf, fun s hs => ?_⟩
  rw [complex_exp_of_galois_lem_2 (M := M) (K₁ ⊔ K₂) hs, complex_exp_of_galois_lem_2 (M := M) (K₁ ⊓ K₂) hs,
    complex_exp_of_galois_lem_2 (M := M) K₁ hs, complex_exp_of_galois_lem_2 (M := M) K₂ hs, eq_of_intermediate_field_lem_21, eq_of_galois_intermediate_field_lem_2,
    ← hfe s hs, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  have hc : complexDef_448 ρ = fun g =>
      (subgroup_complex_aux (intermediateFieldAlgHomSubgroupDef_2 K₁ M ⊓ intermediateFieldAlgHomSubgroupDef_2 K₂ M) (fun _ => 1) g +
        subgroup_complex_aux (intermediateFieldAlgHomSubgroupDef_2 K₁ M ⊔ intermediateFieldAlgHomSubgroupDef_2 K₂ M) (fun _ => 1) g) -
      (subgroup_complex_aux (intermediateFieldAlgHomSubgroupDef_2 K₁ M) (fun _ => 1) g + subgroup_complex_aux (intermediateFieldAlgHomSubgroupDef_2 K₂ M) (fun _ => 1) g) :=
    funext fun g => hχ g
  rw [hc, eq_of_complex_lem_121 _ _ hs, eq_of_complex_lem_590 _ _ hs, eq_of_complex_lem_590 _ _ hs]
  ring

end aux_sym_10207.AuxNs4469
