import Proofs.ArtinGalois.PairBirational
import Proofs.MatrixLinear.CoreArithmeticNs3662MatrixLinearLe

namespace Arithmetic2.CoreArithmeticNs3662.Pair.ArtinGaloisNs486

open Module

variable {k F : Type} [Field k] [Field F] [Algebra k F] [MatrixLinearNs232 k F]
  (L : IntermediateField k F) [MatrixLinearNs232 k L] [FiniteDimensional L F]

theorem val_iff_lem_112 (hL : LinearRecurrenceNs64) (D : SchemesCurvesNs8 k F) (hD : ∀ Q, 0 ≤ D Q) :
    ∃ E₀ : SchemesCurvesNs8 k L, 0 ≤ E₀.deg_ne_lem ∧
      (∀ P : Place k L, ∃ Q : Place k F, Q.IsPolynomialRingsLePred L = P ∧ 0 < Q.matrix_linear_ne_zero_lem_412 L ∧
        D Q < (Q.matrix_linear_ne_zero_lem_412 L : ℤ) * (E₀ P + 1)) ∧
      (finrank L F : ℤ) * E₀.deg_ne_lem ≤ D.deg_ne_lem := by
  classical
  choose S h_mem_hyp_2668 h_log_sum_mem_hyp_26 using fun P : Place k L => hL.val_fld_6272 k L F P
  have hpos : 0 < finrank L F := Module.finrank_pos
  have artin_galois_exists_of_submodule_matrix_lem : ∀ P : Place k L, ∃ Q ∈ S P, 0 < Q.matrix_linear_ne_zero_lem_412 L ∧
      ∀ Q' ∈ S P, 0 < Q'.matrix_linear_ne_zero_lem_412 L → D Q / (Q.matrix_linear_ne_zero_lem_412 L : ℤ) ≤ D Q' / (Q'.matrix_linear_ne_zero_lem_412 L : ℤ) := by
    intro P
    have coeff_ne_zero_of_val_lem : ((S P).filter fun Q => 0 < Q.matrix_linear_ne_zero_lem_412 L).Nonempty := by
      obtain ⟨Q, hQ, h_ne_zero_hyp_604⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := S P)
        (f := fun Q => Q.matrix_linear_ne_zero_lem_412 L) (by rw [h_log_sum_mem_hyp_26 P]; omega)
      exact ⟨Q, Finset.mem_filter.mpr ⟨hQ, Nat.pos_of_ne_zero h_ne_zero_hyp_604⟩⟩
    obtain ⟨Q, hQ, h_step_hyp_31656⟩ := Finset.exists_min_image _ (fun Q => D Q / (Q.matrix_linear_ne_zero_lem_412 L : ℤ)) coeff_ne_zero_of_val_lem
    rw [Finset.mem_filter] at hQ
    exact ⟨Q, hQ.1, hQ.2, fun Q' hQ' h' => h_step_hyp_31656 Q' (Finset.mem_filter.mpr ⟨hQ', h'⟩)⟩
  choose CoreArithmeticNs2378 h_step_hyp_12250 h_step_hyp_3554 h_step_hyp_14268 using artin_galois_exists_of_submodule_matrix_lem
  set φ : Place k L → ℤ := fun P => D (CoreArithmeticNs2378 P) / ((CoreArithmeticNs2378 P).matrix_linear_ne_zero_lem_412 L : ℤ) with hφ
  have h_le_hyp_2284 : ∀ P, 0 ≤ φ P := fun P => Int.ediv_nonneg (hD _) (Int.natCast_nonneg _)
  have h_step_hyp_61478 : ∀ Q : Place k F, (Q.matrix_linear_ne_zero_lem_412 L : ℤ) * φ (Q.IsPolynomialRingsLePred L) ≤ D Q := by
    intro Q
    have h_lt_hyp_898 : Q ∈ S (Q.IsPolynomialRingsLePred L) := (h_mem_hyp_2668 _ Q).mp rfl
    rcases Nat.eq_zero_or_pos (Q.matrix_linear_ne_zero_lem_412 L) with h0 | h0
    · simp [h0, hD Q]
    · calc (Q.matrix_linear_ne_zero_lem_412 L : ℤ) * φ (Q.IsPolynomialRingsLePred L) ≤ (Q.matrix_linear_ne_zero_lem_412 L : ℤ) * (D Q / (Q.matrix_linear_ne_zero_lem_412 L : ℤ)) :=
            mul_le_mul_of_nonneg_left (h_step_hyp_14268 _ Q h_lt_hyp_898 h0) (Int.natCast_nonneg _)
        _ ≤ D Q := Int.mul_ediv_self_le (by omega)
  set B : Finset (Place k L) := D.support.image fun Q => Q.IsPolynomialRingsLePred L with hB
  have hsupp : ∀ P, φ P ≠ 0 → P ∈ B := by
    intro P hP
    have hQ : D (CoreArithmeticNs2378 P) ≠ 0 := fun h => hP (by simp [hφ, h])
    exact Finset.mem_image.mpr ⟨CoreArithmeticNs2378 P, Finsupp.mem_support_iff.mpr hQ, (h_mem_hyp_2668 P (CoreArithmeticNs2378 P)).mpr (h_step_hyp_12250 P)⟩
  have IsPolyCoeffNatDegLePred6 : SchemesCurvesNs8.deg_ne_lem (Finsupp.onFinset B φ hsupp : SchemesCurvesNs8 k L) = ∑ P ∈ B, φ P := by
    unfold SchemesCurvesNs8.deg_ne_lem
    exact Finsupp.onFinset_sum _ fun _ => rfl
  refine ⟨Finsupp.onFinset B φ hsupp, ?_, ?_, ?_⟩
  · rw [IsPolyCoeffNatDegLePred6]
    exact Finset.sum_nonneg fun P _ => h_le_hyp_2284 P
  · intro P
    refine ⟨CoreArithmeticNs2378 P, (h_mem_hyp_2668 P (CoreArithmeticNs2378 P)).mpr (h_step_hyp_12250 P), h_step_hyp_3554 P, ?_⟩
    rw [Finsupp.onFinset_apply, mul_comm]
    exact Int.lt_ediv_add_one_mul_self _ (by exact_mod_cast h_step_hyp_3554 P)
  · rw [IsPolyCoeffNatDegLePred6, Finset.mul_sum]
    calc ∑ P ∈ B, (finrank L F : ℤ) * φ P
        = ∑ P ∈ B, ∑ Q ∈ S P, (Q.matrix_linear_ne_zero_lem_412 L : ℤ) * φ P := by
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [← h_log_sum_mem_hyp_26 P, Nat.cast_sum, Finset.sum_mul]
      _ ≤ ∑ P ∈ B, ∑ Q ∈ S P, D Q := by
          refine Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun Q hQ => ?_
          have hb : Q.IsPolynomialRingsLePred L = P := (h_mem_hyp_2668 P Q).mpr hQ
          exact hb ▸ h_step_hyp_61478 Q
      _ = ∑ P ∈ B, ∑ Q ∈ D.support with Q.IsPolynomialRingsLePred L = P, D Q := by
          refine Finset.sum_congr rfl fun P _ => (Finset.sum_subset ?_ ?_).symm
          · intro Q hQ
            rw [Finset.mem_filter] at hQ
            exact (h_mem_hyp_2668 P Q).mp hQ.2
          · intro Q h_lt_hyp_898 h_nat_deg_hyp_20
            by_contra h
            exact h_nat_deg_hyp_20 (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr h, (h_mem_hyp_2668 P Q).mpr h_lt_hyp_898⟩)
      _ = ∑ Q ∈ D.support, D Q :=
          Finset.sum_fiberwise_of_maps_to (fun Q hQ => Finset.mem_image_of_mem _ hQ) _
      _ = D.deg_ne_lem := rfl

theorem finrank_le_of_submodule_lem_22 (hL : LinearRecurrenceNs64) (D : SchemesCurvesNs8 k F) (E₀ : SchemesCurvesNs8 k L)
    (hE : ∀ P : Place k L, ∃ Q : Place k F, Q.IsPolynomialRingsLePred L = P ∧ 0 < Q.matrix_linear_ne_zero_lem_412 L ∧
      D Q < (Q.matrix_linear_ne_zero_lem_412 L : ℤ) * (E₀ P + 1))
    (V : Submodule k F) (h_subset_hyp_122 : ∀ v ∈ V, v ∈ L) (h_step_hyp_26468 : V ≤ matrixDef_200 k D) :
    finrank k V ≤ finrank k (matrixDef_200 k E₀) := by
  have hmem : ∀ v (core_arithmetic_eq_lem_15176 : v ∈ V), (⟨v, h_subset_hyp_122 v core_arithmetic_eq_lem_15176⟩ : L) ∈ matrixDef_200 k E₀ := by
    intro v core_arithmetic_eq_lem_15176
    rw [hL.val_fld_2362 k L]
    intro P
    by_cases h0 : v = 0
    · subst h0
      exact Or.inl rfl
    obtain ⟨Q, hQP, h_lt_hyp_742, val_fld_6416⟩ := hE P
    have h_ne_zero_hyp_1860 : (⟨v, h_subset_hyp_122 v core_arithmetic_eq_lem_15176⟩ : L) ≠ 0 := fun h => h0 (congrArg Subtype.val h)
    have h_step_hyp_30152 := hL.val_fld_3882 k L F Q _ h_ne_zero_hyp_1860
    have h_ideal_eq_hyp_44 := (hL.val_fld_2362 k F D v).mp (h_step_hyp_26468 core_arithmetic_eq_lem_15176) Q
    rw [Place.matrix_linear_iff_lem_570 _ h0] at h_ideal_eq_hyp_44
    change Q.nat_deg_exists_lem v = _ at h_step_hyp_30152
    rw [hQP] at h_step_hyp_30152
    refine Or.inr ?_
    have hlt : (Q.matrix_linear_ne_zero_lem_412 L : ℤ) * (-(E₀ P) - 1) < (Q.matrix_linear_ne_zero_lem_412 L : ℤ) * P.nat_deg_exists_lem ⟨v, h_subset_hyp_122 v core_arithmetic_eq_lem_15176⟩ := by
      rw [← h_step_hyp_30152]; linarith
    have := lt_of_mul_lt_mul_left hlt (Int.natCast_nonneg _)
    omega
  have := hL.val_fld_3990 k L E₀
  let f : V →ₗ[k] matrixDef_200 k E₀ :=
    { toFun := fun v => ⟨⟨v.1, h_subset_hyp_122 v.1 v.2⟩, hmem v.1 v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := f) fun a b h => ?_
  exact Subtype.ext (congrArg (fun x : matrixDef_200 k E₀ => ((x : L) : F)) h)

end Arithmetic2.CoreArithmeticNs3662.Pair.ArtinGaloisNs486
