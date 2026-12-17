import Proofs.NumberField.NumberFieldPlaceFinrankLe85
import Proofs.NumberField.NumberFieldPolyMatrixLe13
import Proofs.NumberField.NumberFieldPolyFinrankLe32
import Proofs.NumberField.NumberFieldPolyFinrankLe30
import Proofs.NumberField.NumberFieldPolyFinrankLe29

noncomputable section

namespace aux_sym_4781.aux_sym_5681.aux_sym_309

open NumberField Module
open AuxNs4956 (auxDef_2466 NumberFieldPolyFinrankStruct poly_exists_of_number_field_finrank_lem)

theorem poly_exists_of_number_field_finrank_lem_2 (F : Type) [Field F] [NumberField F] (d : ℕ) (hd : finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      NumberFieldPolyFinrankStruct F d θ f Δ co :=
  poly_exists_of_number_field_finrank_lem F d hd

theorem number_field_finrank_ne_zero_lem_9 (d : ℕ) : ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 →
      ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ aux_sym_5167.aux_sym_349.aux_sym_2211 y ≤ aux_sym_5167.aux_sym_17 m + C * aux_sym_5167.aux_sym_349.aux_sym_7133 F := by
  refine ⟨2 * d * auxDef_2466 d + d, fun F _ _ hd x m hm => ?_⟩
  obtain ⟨θ, _, Δ, co, hT⟩ := poly_exists_of_number_field_finrank_lem_2 F d hd
  have hθ : aux_sym_5167.aux_sym_349.aux_sym_2211 θ ≤ auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
      hT.aux_sym_2870
  have h_step_50283 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set z : 𝓞 F := ∑ a : Fin d, (co x a / (Δ * m)) • θ ^ (a : ℕ)
  refine ⟨x - m * z, ⟨z, by ring⟩, ?_⟩
  have key : (x - m * z) * Δ = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    simp_rw [Int.emod_def, sub_smul, Finset.sum_sub_distrib, ← hT.aux_sym_684 x]
    simp only [z, sub_mul, Finset.mul_sum, Finset.sum_mul, zsmul_eq_mul, Int.cast_mul]
    rw [mul_comm x]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
  have h_step_12338 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      aux_sym_5167.aux_sym_349.aux_sym_2211 ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ aux_sym_5167.aux_sym_17 Δ + aux_sym_5167.aux_sym_17 m + d * aux_sym_5167.aux_sym_349.aux_sym_2211 θ := by
    intro a _
    have hr : aux_sym_5167.aux_sym_17 (co x a % (Δ * m)) ≤ aux_sym_5167.aux_sym_17 (Δ * m) := by
      refine aux_le_lem_1073 ?_
      rw [abs_of_nonneg (by exact_mod_cast Int.emod_nonneg _ h_step_50283)]
      exact_mod_cast (Int.emod_lt _ h_step_50283).le
    have aux_sym_5406 : (a : ℝ) * aux_sym_5167.aux_sym_349.aux_sym_2211 θ ≤ d * aux_sym_5167.aux_sym_349.aux_sym_2211 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (aux_le_lem_8466 θ)
    linarith [aux_le_lem_1212 (co x a % (Δ * m)) (θ ^ (a : ℕ)), aux_le_lem_3195 Δ m,
      aux_sym_4781.AuxNs3872.aux_le_lem_2234 θ a]
  have hsum := card_sum_le_lem_12 _ _ (by positivity [aux_le_lem_8631 Δ, aux_le_lem_8631 m, aux_le_lem_8466 θ]) h_step_12338
  rw [← key, Finset.card_univ, Fintype.card_fin] at hsum
  have aux_sym_2075 := aux_sym_4781.AuxNs3872.finrank_le_lem_19 (x - (m : 𝓞 F) * z) (Δ : 𝓞 F)
    (Int.cast_ne_zero.mpr hT.ne_zero)
  rw [hd, aux_sym_4781.AuxNs3872.aux_sym_3995] at aux_sym_2075
  have hΔ : aux_sym_5167.aux_sym_17 Δ ≤ auxDef_2466 d * aux_sym_5167.aux_sym_349.aux_sym_7133 F :=
      hT.fld_2940
  have hD : 1 ≤ aux_sym_5167.aux_sym_349.aux_sym_7133 F := aux_le_lem_4573
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [aux_le_lem_8631 Δ, mul_le_mul_of_nonneg_left hΔ aux_sym_6653, mul_le_mul_of_nonneg_left hθ aux_sym_6653]

end aux_sym_4781.aux_sym_5681.aux_sym_309
