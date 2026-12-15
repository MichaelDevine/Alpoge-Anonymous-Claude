import Proofs.MatrixLinear.HeightDiffDerivSum
import Proofs.CoreArithmetic.CoreArithmeticNs3662ValuesLogIff4

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.Height

open Module MatrixLinearNs86
open scoped NNReal Classical

namespace CoreArithmeticNs2612

variable {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] [MatrixLinearNs232 Ω F]

theorem core_arithmetic_prop_lem_82 (hI : ArtinGaloisStruct230) (X : Frame Ω F) (x : Place Ω F) (n j : ℤ) {f : F}
    (hf : f ∈ X.R n (-Finsupp.single x j)) : x.suppSumProdDef (j - n * X.K x) f := by
  rw [Frame.R, hI Ω F] at hf
  have := hf x
  simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
    Finsupp.single_eq_same] at this
  exact x.sum_mem_lem_1812 (by omega) this

theorem core_arithmetic_iff_lem_118 (hI : ArtinGaloisStruct230) (hK : IsMatrixLinearIffPred34) (X : Frame Ω F) (x : Place Ω F)
    (hz : x.nat_deg_exists_lem x.polynomial_rings_exists_lem_18 = 1) (n j : ℤ) (f : F) :
    f ∈ X.R n (-Finsupp.single x (j + 1)) ↔
      f ∈ X.R n (-Finsupp.single x j) ∧ coeff_eq_lem_6 X n x.polynomial_rings_exists_lem_18 x j f = 0 := by
  obtain ⟨-, -, -, -, IsSumExistsPred28, -, -, -, h_le_hyp_15258, -⟩ := hK Ω F X x x.polynomial_rings_exists_lem_18 hz
  have hx : ∀ m : ℤ, f ∈ X.R n (-Finsupp.single x m) ↔
      x.suppSumProdDef (m - n * X.K x) f ∧ ∀ P, P ≠ x → P.suppSumProdDef (-(n * X.K P)) f := by
    intro m
    rw [Frame.R, hI Ω F]
    constructor
    · intro h
      refine ⟨?_, fun P hP => ?_⟩
      · have := h x
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same] at this
        exact x.sum_mem_lem_1812 (by omega) this
      · have := h P
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Ne.symm hP, ↓reduceIte] at this
        exact P.sum_mem_lem_1812 (by omega) this
    · rintro ⟨h1, h2⟩ P
      by_cases hP : P = x
      · subst hP
        simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_eq_same]
        exact P.sum_mem_lem_1812 (by omega) h1
      · simp only [Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply, smul_eq_mul,
          Finsupp.single_apply, Ne.symm hP, ↓reduceIte]
        exact P.sum_mem_lem_1812 (by omega) (h2 P hP)
  rw [hx, hx, h_le_hyp_15258, h_le_hyp_15258, IsSumExistsPred28, IsSumExistsPred28]
  unfold coeff_eq_lem_6
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun l hl => h1 l (by omega), h2⟩, h1 j (by omega)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun l hl => ?_, h2⟩
    rcases lt_or_eq_of_le (Int.lt_add_one_iff.mp hl) with hl | rfl
    · exact h1 l hl
    · exact h3

end CoreArithmeticNs2612

theorem core_arithmetic_eq_lem_1038 : IsMatrixLinearEqPred1876 := by
  intro hC hA hB hK hL L Ω F _ _ _ _ _ _ t ht hg C x h hh n hn j coeff_ne_zero_of_val_lem
  obtain ⟨μ, hμ, hs, rfl⟩ := hh
  have hz : x.nat_deg_exists_lem x.polynomial_rings_exists_lem_18 = 1 := x.matrix_linear_exists_lem_1188 hC.val_fld_3306
  have hM := hA.mean L Ω t ht
  have hD := hA.degree L Ω t ht F F F
  obtain ⟨matrix_linear_le_lem_250, supp_deg_mem_lem, -⟩ := hK Ω F C.X x x.polynomial_rings_exists_lem_18 hz
  let l : F →ₗ[Ω] Ω :=
    { toFun := fun q => coeff_eq_lem_6 C.X n x.polynomial_rings_exists_lem_18 x j q
      map_add' := fun f g => by simp only [coeff_eq_lem_6, add_div]; exact matrix_linear_le_lem_250 _ _ _
      map_smul' := fun c f => by simp only [coeff_eq_lem_6, smul_div_assoc, RingHom.id_apply]; exact supp_deg_mem_lem _ _ _ }
  set W := C.X.R n (-Finsupp.single x (j : ℤ)) with h_eq_hyp_5796
  have h_prod_ne_zero_hyp_6 : W ≤ C.X.R n 0 := artin_galois_le_lem_3462 hC.val_fld_2362 (Finsupp.le_def.mpr fun P => by
    simp only [Finsupp.add_apply, Finsupp.neg_apply, add_zero,
      Finsupp.single_apply]
    split_ifs <;> omega)
  have det_exists_lem_30 : W ⊓ LinearMap.ker l = C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) := by
    ext f
    rw [CoreArithmeticNs2612.core_arithmetic_iff_lem_118 hC.val_fld_2362 hK C.X x hz]
    rfl
  have h_step_hyp_57442 : MatrixLinearLocalNs (C.ν n) W := hD.sub _ _ _ (hB L Ω F t ht hg C n hn).1 h_prod_ne_zero_hyp_6
  have hex : ∃ v ∈ W, l v ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_and, not_not] at hcon
    apply coeff_ne_zero_of_val_lem
    rw [← det_exists_lem_30]
    exact inf_eq_left.mpr fun v core_arithmetic_eq_lem_15176 => hcon v core_arithmetic_eq_lem_15176
  have hμ0 : ∀ b, μ b ≠ 0 := fun b hb => by
    obtain ⟨s, -, -, h1⟩ := (hμ b).unit
    rw [hb] at h1
    simp at h1
  set m : ℤ := n + j with hm
  have hφ : ∀ b, μ b ^ m ≠ 0 := fun b => zpow_ne_zero _ (hμ0 b)
  have h_step_hyp_37360 : ConvexMeasureNs18 fun b => matrixLinearDef_900 (μ b ^ m) := by
    have := hM.map₂ (fun a _ => (m : ℝ) * a) _ _ (by simp) hs hs
    simpa [log_iff_lem_4] using this
  have key := ((hL L Ω t ht F (C.ν n) W l (fun b => μ b ^ m) h_step_hyp_57442 hex hφ).2 h_step_hyp_37360).1
    fun b v core_arithmetic_eq_lem_15176 => (hμ b).upper n (by omega) j v (h_prod_ne_zero_hyp_6 core_arithmetic_eq_lem_15176) (CoreArithmeticNs2612.core_arithmetic_prop_lem_82 hC.val_fld_2362 C.X x n j core_arithmetic_eq_lem_15176)
  have h_eq_hyp_8354 : (integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (μ b ^ m)) = m * integrable_integral_eq_of_tendsto_lem fun b => matrixLinearDef_900 (μ b) := by
    rw [← hM.val_fld_2324.smul (m : ℝ) _ hs]
    congr 1
    funext b
    simp [log_iff_lem_4]
  rw [det_exists_lem_30, h_eq_hyp_8354] at key
  unfold matrix_linear_le_lem_12
  rw [hm] at key
  push_cast at key
  linarith

end Arithmetic2.CoreArithmeticNs3662.Height
