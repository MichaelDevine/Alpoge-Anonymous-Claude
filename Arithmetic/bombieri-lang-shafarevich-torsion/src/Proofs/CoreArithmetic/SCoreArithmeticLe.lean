import Mathlib
import Proofs.ArtinGalois.SMatrixLinearLe

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace TensorLiouvilleNs66.S

theorem core_arithmetic_le_lem_4600 (a b k : ℕ∞) (c : ℕ) (h1 : ¬ ((c : ℕ∞) + 1 ≤ a + b))
    (h2 : k ≤ a + b + 2 * (c : ℕ∞)) : k ≤ 3 * (c : ℕ∞) := by
  have h3 : a + b ≤ (c : ℕ∞) :=
    (ENat.lt_add_one_iff (by simp)).mp (lt_of_not_ge h1)
  calc k ≤ a + b + 2 * (c : ℕ∞) := h2
    _ ≤ (c : ℕ∞) + 2 * (c : ℕ∞) := add_le_add h3 le_rfl
    _ = 3 * (c : ℕ∞) := by ring

theorem matrix_linear_eq_lem_704 : TensorLiouvilleNs66.S.WittSubspaceWeightNs6 := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h_step_hyp_31958 _ _ _ _ _ _ _ h_step_hyp_56638 h_step_hyp_45216 h_step_hyp_15822 val_fld_2704 h_norm_le_hyp_38 h_step_hyp_7288
    C F _ _ _ _ _ D hD ι _ _ t P Q R h_step_hyp_24056 hQR h_sum_eq_zero_hyp
  by_cases h1 : (Fintype.card ι : ℕ∞) + 1 ≤ artinGaloisDef_56 C (Set.range t) + artinGaloisDef_56 C (Set.range (mvpolyPolyDef_302 Q R))
  · exact Or.inl h1
  · right
    obtain ⟨K, _, _, _, t', l, s, r, CoreArithmeticNs3580, h_step_hyp_3012, hrk, ht, hx⟩ :=
      h_step_hyp_31958 C F D hD ι t P Q R h_step_hyp_24056 hQR h_sum_eq_zero_hyp
    have h_step_hyp_19598 : artinGaloisDef_56 C (Set.univ : Set K) ≤ 3 * (Fintype.card ι : ℕ∞) :=
      core_arithmetic_le_lem_4600 _ _ _ _ h1 hrk
    have h_mem_hyp_2074 := h_step_hyp_56638 C K ι t' l s r CoreArithmeticNs3580 h_step_hyp_3012
    obtain ⟨i, k, hik, θ, hθ, hu⟩ :=
      h_norm_le_hyp_38 C ι (submoduleDef C t' l s r) (h_step_hyp_45216 C K ι t' l s r CoreArithmeticNs3580 h_step_hyp_3012) (h_step_hyp_15822 C K ι t' l s r CoreArithmeticNs3580 h_step_hyp_3012 h_step_hyp_19598)
        (val_fld_2704 C K ι t' l s r CoreArithmeticNs3580 h_step_hyp_3012 h_mem_hyp_2074)
    obtain ⟨h_step_hyp_12864, h_le_hyp_3278⟩ := h_step_hyp_7288 C K ι t' l s r CoreArithmeticNs3580 h_step_hyp_3012 h_mem_hyp_2074 i k hik θ hθ hu
    refine ⟨i, k, hik, ?_, (hx i k).trans h_le_hyp_3278⟩
    rw [← ht i k]
    exact h_step_hyp_12864

end TensorLiouvilleNs66.S
