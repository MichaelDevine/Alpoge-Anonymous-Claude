import Mathlib
import Proofs.MatrixLinear.MatrixLinearNs2372ToC
import Proofs.MatrixLinear.MatrixLinearNs2372TensorLiouville4
import Proofs.MatrixLinear.MatrixLinearNs2372MatrixEq766
import Proofs.CoreArithmetic.MatrixLinearNs2372CoreArithmeticEqPart2
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleAbsEq
import Proofs.MatrixLinear.MatrixLinearNs2372SubmoduleLe82
set_option autoImplicit false

noncomputable section
namespace MatrixLinearNs2372
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {g : ℕ}

private def IsAbsExistsPred348 (t : AbelianHeightsNs14 g ℚ) : Set (ArtinGaloisNs1088 g) :=
  {τ | τ ∈ absDef_314 g ∧ ∀ A : AbelianHeightsNs14 g ℚ, PolynomialRingsNs660 A → A * t = t * A → artinGaloisDef_132 τ * toR A = toR A * artinGaloisDef_132 τ}

private lemma polynomial_rings_exists_lem_780 (t : AbelianHeightsNs14 g ℚ) (ht : PolynomialRingsNs660 t) : ∃ 𝔠 : Lie g, ∀ τ ∈ IsAbsExistsPred348 t,
    ArtinGaloisNs1668 𝔠 τ ∧ artinGaloisDef_132 τ ∈ matrixLinearDef_666 𝔠 ∧ matrixLinearDef_666 𝔠 ⊓ norm_sum_le_lem τ = ⊥ := by
  obtain ⟨hinf, ⟨𝔰, h_step_hyp_50682, h_step_hyp_61134⟩, -, hz, -⟩ := abs_mem_lem_390 g
  obtain ⟨h_step_hyp_37630, h_step_hyp_43440, h_step_hyp_39038⟩ := hz {t}
  obtain ⟨h_step_hyp_9966, -, h_step_hyp_27164⟩ := hz {B | PolynomialRingsNs660 B ∧ B * t = t * B}
  refine ⟨sInf {h_step_hyp_37630, h_step_hyp_9966, 𝔰}, fun τ hτ => ?_⟩
  have hmem : ∀ A, A ∈ sInf ({h_step_hyp_37630, h_step_hyp_9966, 𝔰} : Set (Lie g)) → PolynomialRingsNs660 A ∧ A * t = t * A := by
    intro A hA
    rw [← SetLike.mem_coe, LieSubalgebra.coe_sInf] at hA
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.iInter_iInter_eq_or_left,
      Set.iInter_iInter_eq_left, Set.mem_inter_iff, SetLike.mem_coe] at hA
    exact ⟨(h_step_hyp_50682 A).1 hA.2.2, (h_step_hyp_43440 A).1 hA.1 t rfl⟩
  have hcomm : ∀ Y ∈ matrixLinearDef_666 (sInf ({h_step_hyp_37630, h_step_hyp_9966, 𝔰} : Set (Lie g))), artinGaloisDef_132 τ * Y = Y * artinGaloisDef_132 τ := by
    intro Y hY
    have hle : matrixLinearDef_666 (sInf ({h_step_hyp_37630, h_step_hyp_9966, 𝔰} : Set (Lie g))) ≤
        LinearMap.ker (LinearMap.mulLeft ℝ (artinGaloisDef_132 τ) - LinearMap.mulRight ℝ (artinGaloisDef_132 τ)) := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨A, hA, rfl⟩
      obtain ⟨hAs, h_le_hyp_8720⟩ := hmem A hA
      simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply, sub_eq_zero]
      exact hτ.2 A hAs h_le_hyp_8720
    have := hle hY
    simpa only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, sub_eq_zero] using this
  have matrix_eq_zero_lem_168 := ((matrix_linear_eq_lem_7998 g).1 τ hτ.1)
  refine ⟨⟨hτ.1, fun A hA => (hmem A hA).1, fun A hA => ?_⟩, ?_, ?_⟩
  · have h := hcomm (toR A) (Submodule.subset_span ⟨A, hA, rfl⟩)
    rw [h, sub_self]
    exact Submodule.zero_mem _
  · rw [hinf, Submodule.mem_iInf]
    intro 𝔥
    rw [Submodule.mem_iInf]
    intro h_iff_hyp_74
    rcases h_iff_hyp_74 with h | h | h
    · rw [h, h_step_hyp_39038]
      intro B hB
      rw [Set.mem_singleton_iff.mp hB]
      exact hτ.2 t ht rfl
    · rw [h, h_step_hyp_27164]
      exact fun B hB => hτ.2 B hB.1 hB.2
    · rw [Set.mem_singleton_iff.mp h, h_step_hyp_61134]
      exact matrix_eq_zero_lem_168.2.1
  · refine eq_bot_iff.mpr fun Y hY => ?_
    obtain ⟨h_exists_hyp_348, h_step_hyp_52078⟩ := Submodule.mem_inf.mp hY
    have hsum : artinGaloisDef_132 τ * Y + Y * artinGaloisDef_132 τ = 0 := by
      simpa only [norm_sum_le_lem, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.mulLeft_apply,
        LinearMap.mulRight_apply] using h_step_hyp_52078
    rw [← hcomm Y h_exists_hyp_348, ← two_smul ℝ] at hsum
    have h0 : artinGaloisDef_132 τ * Y = 0 := (smul_eq_zero.mp hsum).resolve_left two_ne_zero
    have : Y = 0 := calc
      Y = -(artinGaloisDef_132 τ * artinGaloisDef_132 τ) * Y := by rw [matrix_eq_zero_lem_168.1, neg_neg, Matrix.one_mul]
      _ = -(artinGaloisDef_132 τ * (artinGaloisDef_132 τ * Y)) := by rw [neg_mul, Matrix.mul_assoc]
      _ = 0 := by rw [h0, Matrix.mul_zero, neg_zero]
    rw [this]
    exact Submodule.zero_mem _

theorem abs_mem_lem_90 : IsAbsEqZeroPred16 := by
  intro g
  refine ⟨?_, ?_⟩
  · have hsub : {τ : ArtinGaloisNs1088 g | CombinatoricsGraphNs366 τ} ⊆ ⋃ t : AbelianHeightsNs14 g ℚ, {τ | PolynomialRingsNs660 t ∧ τ ∈ IsAbsExistsPred348 t} := by
      rintro τ ⟨hs, t, ht, hτ⟩
      exact Set.mem_iUnion.mpr ⟨t, ht, hs, hτ⟩
    have : Countable (AbelianHeightsNs14 g ℚ) :=
      inferInstanceAs (Countable (Fin g ⊕ Fin g → Fin g ⊕ Fin g → ℚ))
    refine Set.Countable.mono hsub (Set.countable_iUnion fun t => Set.Subsingleton.countable ?_)
    rintro τ ⟨ht, hτ⟩ τ' ⟨-, hτ'⟩
    obtain ⟨𝔠, h_step_hyp_984⟩ := polynomial_rings_exists_lem_780 t ht
    obtain ⟨h_step_hyp_32212, hcx, hbot⟩ := h_step_hyp_984 τ hτ
    obtain ⟨h_mem_hyp_1298, h_le_hyp_1882, -⟩ := (matrix_linear_eq_lem_10910 g τ).2.2.2 hτ.1
    obtain ⟨-, -, -, h4, -⟩ := matrix_linear_mem_lem_1424 g 𝔠 τ h_step_hyp_32212
    have h_subset_hyp_102 : submoduleAbsDef 𝔠 τ ⊆ submoduleAbsDef ⊥ τ := (h4 ⊥ h_mem_hyp_1298).1.mpr (by rw [hbot]; exact bot_le)
    have hmem : τ' ∈ submoduleAbsDef 𝔠 τ := ⟨hτ'.1, Submodule.sub_mem _ (h_step_hyp_984 τ' hτ').2.1 hcx⟩
    have := h_subset_hyp_102 hmem
    rw [h_le_hyp_1882, Set.mem_singleton_iff] at this
    exact this.symm
  · rintro τ ⟨hs, t, ht, hτ⟩
    obtain ⟨𝔠, h_step_hyp_984⟩ := polynomial_rings_exists_lem_780 t ht
    obtain ⟨-, hcx, hbot⟩ := h_step_hyp_984 τ ⟨hs, hτ⟩
    have hmt : submoduleDef_14 τ ≤ 𝔠 := ((abs_mem_lem_390 g).2.2.2.2 τ hs).2 𝔠 hcx
    have hrs : matrixLinearDef_666 (submoduleDef_14 τ) ≤ matrixLinearDef_666 𝔠 :=
      Submodule.span_mono (Set.image_mono (SetLike.coe_subset_coe.mpr hmt))
    have heq : matrixLinearDef_666 (submoduleDef_14 τ) ⊓ norm_sum_le_lem τ = ⊥ := eq_bot_iff.mpr (hbot ▸ inf_le_inf_right _ hrs)
    unfold sd finrankDef_12
    rw [Submodule.finrank_eq_zero.mpr heq, Nat.zero_div]

end MatrixLinearNs2372
