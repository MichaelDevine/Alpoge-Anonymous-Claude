import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace PureShimura.MatrixLinearNs2048
open LieAlgebra LieModule LieAlgebra.IsKilling

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

theorem matrix_linear_eq_zero_lem_1482 (h : H) (h3 : ∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆)
    (γ : Weight ℂ H L) : γ h = -1 ∨ γ h = 0 ∨ γ h = 1 := by
  obtain ⟨x, hx, hx0⟩ := γ.exists_ne_zero
  have e := h3 x
  have h_step_hyp_5220 : ⁅(h : L), x⁆ = γ h • x := lie_eq_smul_of_mem_rootSpace (H := H) (α := γ) hx h
  simp only [h_step_hyp_5220, lie_smul, smul_smul] at e
  have e1 := sub_eq_zero.mpr e
  rw [← sub_smul] at e1
  have e2 := (smul_eq_zero.mp e1).resolve_right hx0
  have matrix_linear_eq_lem_9940 : γ h * (γ h + 1) * (γ h - 1) = 0 := by linear_combination e2
  rcases mul_eq_zero.mp matrix_linear_eq_lem_9940 with h1 | h1
  · rcases mul_eq_zero.mp h1 with h2 | h2
    · exact Or.inr (Or.inl h2)
    · exact Or.inl (by linear_combination h2)
  · exact Or.inr (Or.inr (by linear_combination h1))

theorem matrix_linear_eq_zero_lem_1298 (a b : ℂ) (ha : a = -1 ∨ a = 0 ∨ a = 1) (hb : b = -1 ∨ b = 0 ∨ b = 1)
    (h1 : 3 * a + b = -1 ∨ 3 * a + b = 0 ∨ 3 * a + b = 1)
    (h2 : 3 * a + 2 * b = -1 ∨ 3 * a + 2 * b = 0 ∨ 3 * a + 2 * b = 1) : a = 0 ∧ b = 0 := by
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> (try norm_num at h1) <;> (try norm_num at h2) <;> (try norm_num)

theorem matrix_linear_eq_zero_lem_1670 (α : Weight ℂ H L) (hα : α.IsNonZero) : α ∈ H.root :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hα⟩

theorem matrix_linear_le_lem_1200 (h : H) (h3 : ∀ y : L, ⁅(h : L), ⁅(h : L), ⁅(h : L), y⁆⁆⁆ = ⁅(h : L), y⁆)
    (hinj : ∀ z : L, (∀ y : L, ⁅z, ⁅(h : L), y⁆⁆ = 0) → z = 0)
    (α β : Weight ℂ H L) (hα : α.IsNonZero) : chainLength α β ≤ 2 := by
  by_contra hlt
  rw [not_le] at hlt
  have h_step_hyp_3590 : chainLength α (chainTop α β) = chainLength α β :=
    chainLength_of_eq_zsmul_add α β (chainTop α β) (chainTopCoeff α β : ℤ) (coe_chainTop α β)
  have hγt : chainTopCoeff α (chainTop α β) = 0 := by
    have := chainTopCoeff_of_eq_zsmul_add α β hα (chainTop α β) _ (coe_chainTop α β)
    omega
  have zmodDef_48 : (chainTop α β) (coroot α) = (chainLength α β : ℂ) := by
    rw [apply_coroot_eq_cast' α (chainTop α β), hγt, h_step_hyp_3590]
    push_cast; ring
  have hγ : (chainTop α β).IsNonZero := by
    intro hz
    have h0 : (chainTop α β) (coroot α) = 0 := congr_fun hz (coroot α)
    rw [h0] at zmodDef_48
    have : (chainLength α β : ℂ) = 0 := zmodDef_48.symm
    norm_cast at this
    omega
  let h_step_hyp_27438 : H.root := ⟨α, matrix_linear_eq_zero_lem_1670 α hα⟩
  let h_step_hyp_32914 : H.root := ⟨chainTop α β, matrix_linear_eq_zero_lem_1670 _ hγ⟩
  have e1 := (rootSystem H).algebraMap_pairingIn ℤ h_step_hyp_32914 h_step_hyp_27438
  rw [rootSystem_pairing_apply, algebraMap_int_eq, eq_intCast] at e1
  have hpi : (rootSystem H).pairingIn ℤ h_step_hyp_32914 h_step_hyp_27438 = chainLength α β := by
    exact_mod_cast e1.trans zmodDef_48
  have hmem := (rootSystem H).pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed h_step_hyp_32914 h_step_hyp_27438
  rw [hpi] at hmem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have h_eq_hyp_9622 : (rootSystem H).pairingIn ℤ h_step_hyp_32914 h_step_hyp_27438 = 3 := by rw [hpi]; omega
  letI : (rootSystem H).EmbeddedG2 := RootPairing.EmbeddedG2.ofPairingInThree (rootSystem H) h_step_hyp_32914 h_step_hyp_27438 h_eq_hyp_9622
  have core_arithmetic_eq_lem_15176 : ∀ i : H.root, ((rootSystem H).root i) h = -1 ∨ ((rootSystem H).root i) h = 0 ∨
      ((rootSystem H).root i) h = 1 := fun i => matrix_linear_eq_zero_lem_1482 h h3 i.1
  have matrix_linear_eq_lem_9940 : ((rootSystem H).root (RootPairing.EmbeddedG2.threeShortAddLong (rootSystem H))) h =
      3 * ((rootSystem H).root (RootPairing.EmbeddedG2.short (rootSystem H))) h +
        ((rootSystem H).root (RootPairing.EmbeddedG2.long (rootSystem H))) h := by
    have := congrArg (fun f : Module.Dual ℂ H => f h)
      (RootPairing.EmbeddedG2.threeShortAddLongRoot_eq (rootSystem H))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    exact this
  have matrix_linear_eq_lem_662 : ((rootSystem H).root (RootPairing.EmbeddedG2.threeShortAddTwoLong (rootSystem H))) h =
      3 * ((rootSystem H).root (RootPairing.EmbeddedG2.short (rootSystem H))) h +
        2 * ((rootSystem H).root (RootPairing.EmbeddedG2.long (rootSystem H))) h := by
    have := congrArg (fun f : Module.Dual ℂ H => f h)
      (RootPairing.EmbeddedG2.threeShortAddTwoLongRoot_eq (rootSystem H))
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at this
    exact this
  have h1 := core_arithmetic_eq_lem_15176 (RootPairing.EmbeddedG2.threeShortAddLong (rootSystem H))
  have h2 := core_arithmetic_eq_lem_15176 (RootPairing.EmbeddedG2.threeShortAddTwoLong (rootSystem H))
  rw [matrix_linear_eq_lem_9940] at h1
  rw [matrix_linear_eq_lem_662] at h2
  obtain ⟨ha0, polynomial_rings_eq_lem_496⟩ := matrix_linear_eq_zero_lem_1298 _ _ (core_arithmetic_eq_lem_15176 _) (core_arithmetic_eq_lem_15176 _) h1 h2
  have h_mem_hyp_2074 : ∀ x ∈ Submodule.span ℤ {RootPairing.EmbeddedG2.longRoot (rootSystem H),
      RootPairing.EmbeddedG2.shortRoot (rootSystem H)}, x h = 0 := by
    intro x hs
    induction hs using Submodule.span_induction with
    | mem y hy =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
      rcases hy with rfl | rfl
      · exact polynomial_rings_eq_lem_496
      · exact ha0
    | zero => simp
    | add y w _ _ hy hw => simp [hy, hw]
    | smul n y _ hy => simp [hy]
  have core_arithmetic_eq_lem_7230 : ∀ x ∈ RootPairing.EmbeddedG2.allRoots (rootSystem H), x h = 0 := fun x hx =>
    h_mem_hyp_2074 x (RootPairing.EmbeddedG2.mem_span_of_mem_allRoots (rootSystem H) hx)
  have h_log_height_hyp_10 : α h = 0 := ha0
  obtain ⟨z, hz, h_step_hyp_21172⟩ := α.exists_ne_zero
  apply h_step_hyp_21172
  apply hinj
  have key : ∀ (χ : H → ℂ), ∀ y ∈ genWeightSpace L χ, ⁅z, ⁅(h : L), y⁆⁆ = 0 := by
    intro χ y hy
    by_cases hχ : genWeightSpace L χ = ⊥
    · rw [hχ] at hy
      rw [(LieSubmodule.mem_bot y).mp hy]; simp
    let δ : Weight ℂ H L := ⟨χ, hχ⟩
    have h_step_hyp_254 : ⁅(h : L), y⁆ = χ h • y := lie_eq_smul_of_mem_rootSpace (H := H) (α := χ) hy h
    rw [h_step_hyp_254, lie_smul]
    by_cases h_le_hyp_12518 : χ h = 0
    · rw [h_le_hyp_12518, zero_smul]
    have hδ : δ.IsNonZero := fun hz' => h_le_hyp_12518 (congr_fun hz' h)
    suffices h_step_hyp_41664 : ⁅z, y⁆ = 0 by rw [h_step_hyp_41664, smul_zero]
    have hzy := lie_mem_genWeightSpace_of_mem_genWeightSpace hz hy
    by_cases hε : genWeightSpace L ((α : H → ℂ) + χ) = ⊥
    · rw [hε] at hzy; exact (LieSubmodule.mem_bot _).mp hzy
    exfalso
    let ε : Weight ℂ H L := ⟨(α : H → ℂ) + χ, hε⟩
    have h_matrix_eq_hyp_6 : ε h ≠ 0 := by
      show (α : H → ℂ) h + χ h ≠ 0
      rw [h_log_height_hyp_10, zero_add]; exact h_le_hyp_12518
    have hε0 : ε.IsNonZero := fun hz' => h_matrix_eq_hyp_6 (congr_fun hz' h)
    let h_step_hyp_32790 : H.root := ⟨δ, matrix_linear_eq_zero_lem_1670 δ hδ⟩
    let h_step_hyp_27706 : H.root := ⟨ε, matrix_linear_eq_zero_lem_1670 ε hε0⟩
    have hnot : ∀ i : H.root, (i.1 : H → ℂ) h ≠ 0 →
        (rootSystem H).root i ∉ RootPairing.EmbeddedG2.allRoots (rootSystem H) :=
      fun i hi hm => hi (core_arithmetic_eq_lem_7230 _ hm)
    obtain ⟨⟨p1, -⟩, -⟩ := (RootPairing.EmbeddedG2.isOrthogonal_short_and_long (rootSystem H) (hnot h_step_hyp_32790 h_le_hyp_12518))
    obtain ⟨⟨p2, -⟩, -⟩ := (RootPairing.EmbeddedG2.isOrthogonal_short_and_long (rootSystem H) (hnot h_step_hyp_27706 h_matrix_eq_hyp_6))
    have witt_subspace_eq_lem_336 : δ (coroot α) = 0 := p1
    have core_arithmetic_exists_lem_182 : ε (coroot α) = 0 := p2
    have matrix_linear_ne_zero_lem_334 : ε (coroot α) = α (coroot α) + δ (coroot α) := rfl
    rw [matrix_linear_ne_zero_lem_334, witt_subspace_eq_lem_336, root_apply_coroot hα] at core_arithmetic_exists_lem_182
    norm_num at core_arithmetic_exists_lem_182
  intro y
  have hy : y ∈ (⊤ : LieSubmodule ℂ H L) := LieSubmodule.mem_top y
  rw [← iSup_genWeightSpace_eq_top ℂ H L] at hy
  induction hy using LieSubmodule.iSup_induction' with
  | mem χ y hy => exact key χ y hy
  | zero => simp
  | add y₁ y₂ _ _ h₁ h₂ => rw [lie_add, lie_add, h₁, h₂, add_zero]

end

end PureShimura.MatrixLinearNs2048
