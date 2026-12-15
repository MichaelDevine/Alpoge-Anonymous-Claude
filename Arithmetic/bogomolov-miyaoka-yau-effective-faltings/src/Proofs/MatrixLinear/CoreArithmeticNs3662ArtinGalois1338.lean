import Proofs.ArtinGalois.CoreArithmeticNs3662SubmoduleStruct8
import Proofs.MatrixLinear.CoreArithmeticNs3662LocalMatrixLinearEqPart2

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662

open Module
open scoped NNReal

namespace MatrixLinearNs2132

variable {L Ω V : Type} [Field L] [Field Ω] [Algebra L Ω] [AddCommGroup V] [Module Ω V] {t : Ω}

theorem artin_galois_prop_lem_1338 (hI : MatrixLinearLocalNs12 (integrable_integral_eq_of_tendsto_lem (L := L) (t := t))) (ν : ArtinGaloisDefsNs6 L t → V → ℝ≥0) :
    submoduleDef_78 ν (⊥ : Submodule Ω V) = 0 := by
  have : IsEmpty (Fin (finrank Ω (⊥ : Submodule Ω V))) := by rw [finrank_bot]; infer_instance
  have core_arithmetic_eq_lem_15176 : ∀ b, convex_measure_eq_lem_7024 Ω (ν b) (ArtinGaloisStruct12 (⊥ : Submodule Ω V)) = 1 := fun b => by
    simp only [convex_measure_eq_lem_7024, Finset.univ_eq_empty, Finset.prod_empty, ciInf_const]
  unfold submoduleDef_78
  simp only [core_arithmetic_eq_lem_15176, matrix_linear_eq_zero_lem_146]
  exact hI.mvpoly_poly_eq_lem_20

theorem matrix_linear_eq_zero_lem_796 (hI : MatrixLinearLocalNs12 (integrable_integral_eq_of_tendsto_lem (L := L) (t := t))) :
    integrable_integral_eq_of_tendsto_lem (fun _ : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 1) = 0 := by
  simp only [matrix_linear_eq_zero_lem_146]
  exact hI.mvpoly_poly_eq_lem_20

end MatrixLinearNs2132

open MatrixLinearNs2132 in
theorem matrix_linear_eq_lem_13224 : IsArtinGaloisEqPred288 := by
  intro _ hM hS _ hP _ hL L Ω _ _ _ t hb V V' V'' _ _ _ _ _ _ ν A B hAB
  have hI := (hM L Ω t hb).val_fld_2324
  have hA : MatrixLinearLocalNs ν A := hS L Ω t hb V V V ν (A ⊔ B) A hAB le_sup_left
  have hB : MatrixLinearLocalNs ν B := hS L Ω t hb V V V ν (A ⊔ B) B hAB le_sup_right
  obtain ⟨hW, h_tot_deg_le_hyp⟩ := hP L Ω t hb V V V ν ν A B hA hB
  set μ : ArtinGaloisDefsNs6 L t → V × V → ℝ≥0 := fun b p => ν b p.1 ⊔ ν b p.2
  let f : V × V →ₗ[Ω] V := LinearMap.coprod LinearMap.id LinearMap.id
  have hf : ∀ p : V × V, f p = p.1 + p.2 := fun p => by simp [f]
  have mvpoly_poly_coeff_eq_lem_106 : (A.prod B).map f = A ⊔ B := by
    rw [LinearMap.map_coprod_prod, Submodule.map_id, Submodule.map_id]
  have h_step_hyp_37360 : ConvexMeasureNs18 (fun _ : ArtinGaloisDefsNs6 L t => matrixLinearDef_900 1) := by simp only [matrix_linear_eq_zero_lem_146]; exact matrix_linear_eq_zero_lem_1228
  have hsum : ∀ b, ∀ v ∈ A.prod B, ν b (f v) ≤ 1 * μ b v := by
    rintro b ⟨x, y⟩ core_arithmetic_eq_lem_15176
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp core_arithmetic_eq_lem_15176
    obtain ⟨r, e, hs, hon⟩ := hAB.1 b
    rw [one_mul, hf]
    exact hon.log_le_lem_14 (hs ▸ Submodule.mem_sup_left hx) (hs ▸ Submodule.mem_sup_right hy)
  have h1 := hL L Ω t hb (V × V) V V'' μ ν f (A.prod B) (fun _ => 1) hW (mvpoly_poly_coeff_eq_lem_106 ▸ hAB)
    (fun _ => one_pos) h_step_hyp_37360 hsum
  set K := A.prod B ⊓ LinearMap.ker f
  have hKW : MatrixLinearLocalNs μ K := hS L Ω t hb (V × V) V V μ (A.prod B) K hW inf_le_left
  have h_step_hyp_25910 : K.map (LinearMap.fst Ω V V) = A ⊓ B := by
    ext x
    constructor
    · rintro ⟨⟨x', y⟩, core_arithmetic_eq_lem_15176, rfl⟩
      obtain ⟨core_arithmetic_eq_lem_15176, hk⟩ := Submodule.mem_inf.mp core_arithmetic_eq_lem_15176
      obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp core_arithmetic_eq_lem_15176
      have hxy : x' = -y := eq_neg_of_add_eq_zero_left (by rw [LinearMap.mem_ker, hf] at hk; exact hk)
      refine Submodule.mem_inf.mpr ⟨hx, ?_⟩
      simp only [LinearMap.fst_apply]
      rw [hxy]
      exact B.neg_mem hy
    · intro hx
      obtain ⟨hxA, hxB⟩ := Submodule.mem_inf.mp hx
      refine ⟨(x, -x), Submodule.mem_inf.mpr ⟨Submodule.mem_prod.mpr ⟨hxA, B.neg_mem hxB⟩, ?_⟩, rfl⟩
      rw [LinearMap.mem_ker, hf, add_neg_cancel]
  have h_step_hyp_11714 : K ⊓ LinearMap.ker (LinearMap.fst Ω V V) = ⊥ := by
    rw [eq_bot_iff]
    rintro ⟨x, y⟩ core_arithmetic_eq_lem_15176
    obtain ⟨core_arithmetic_eq_lem_15176, h0⟩ := Submodule.mem_inf.mp core_arithmetic_eq_lem_15176
    have hk := (Submodule.mem_inf.mp core_arithmetic_eq_lem_15176).2
    rw [LinearMap.mem_ker, hf] at hk
    rw [LinearMap.mem_ker, LinearMap.fst_apply] at h0
    simp only at hk h0
    subst h0
    rw [zero_add] at hk
    subst hk
    exact Submodule.zero_mem _
  have hfst : ∀ b, ∀ v ∈ K, ν b (LinearMap.fst Ω V V v) ≤ 1 * μ b v := fun b v _ => by
    rw [one_mul]
    exact le_sup_left
  have h2 := hL L Ω t hb (V × V) V V'' μ ν (LinearMap.fst Ω V V) K (fun _ => 1) hKW
    (h_step_hyp_25910 ▸ hS L Ω t hb V V V ν (A ⊔ B) (A ⊓ B) hAB inf_le_sup) (fun _ => one_pos) h_step_hyp_37360 hfst
  rw [mvpoly_poly_coeff_eq_lem_106, matrix_linear_eq_zero_lem_796 hI, mul_zero, add_zero] at h1
  rw [h_step_hyp_25910, h_step_hyp_11714, artin_galois_prop_lem_1338 hI, matrix_linear_eq_zero_lem_796 hI, mul_zero, add_zero, sub_zero] at h2
  linarith

end Arithmetic2.CoreArithmeticNs3662
