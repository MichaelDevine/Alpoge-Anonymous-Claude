import Proofs.WittSubspace.WittSubspaceNs60LogLe1324
import Proofs.MatrixLinear.MatrixLinearNs2016DetCardLe
import Proofs.CombinatoricsGraph.MatrixLinearNs2016DiscrAbsLe
import Proofs.MatrixLinear.MatrixLinearNs2016DiscrAbsLe
import Proofs.CoreArithmetic.MatrixLinearNs2016DiscrAbsLe

noncomputable section

namespace ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60

open NumberField Module
open MatrixLinearNs2016 (wittSubspaceDef_212 PolyStruct4 poly_exists_of_finrank_lem)

theorem poly_exists_of_finrank_lem_2 (F : Type) [Field F] [NumberField F] (d : ℕ) (hd : finrank ℚ F = d) :
    ∃ (θ : 𝓞 F) (f : Polynomial ℤ) (Δ : ℤ) (co : 𝓞 F →+ (Fin d → ℤ)),
      PolyStruct4 F d θ f Δ co :=
  poly_exists_of_finrank_lem F d hd

theorem combinatorics_graph_le_of_finrank_lem_4 (d : ℕ) : ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F = d → ∀ (x : 𝓞 F) (m : ℤ), m ≠ 0 →
      ∃ y : 𝓞 F, (m : 𝓞 F) ∣ x - y ∧ Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 y ≤ Arithmetic2.artinGaloisDef m + C * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := by
  refine ⟨2 * d * wittSubspaceDef_212 d + d, fun F _ _ hd x m hm => ?_⟩
  obtain ⟨θ, _, Δ, co, hT⟩ := poly_exists_of_finrank_lem_2 F d hd
  have hθ : Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 θ ≤ wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F :=
      hT.witt_subspace_le_of_inf_place_exp_lem_6
  have h_ne_zero_hyp_1882 : Δ * m ≠ 0 := mul_ne_zero hT.ne_zero hm
  set z : 𝓞 F := ∑ a : Fin d, (co x a / (Δ * m)) • θ ^ (a : ℕ)
  refine ⟨x - m * z, ⟨z, by ring⟩, ?_⟩
  have key : (x - m * z) * Δ = ∑ a : Fin d, (co x a % (Δ * m)) • θ ^ (a : ℕ) := by
    simp_rw [Int.emod_def, sub_smul, Finset.sum_sub_distrib, ← hT.supp_sum_mem_lem_2 x]
    simp only [z, sub_mul, Finset.mul_sum, Finset.sum_mul, zsmul_eq_mul, Int.cast_mul]
    rw [mul_comm x]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by ring)
  have h_abs_hyp_36 : ∀ a ∈ (Finset.univ : Finset (Fin d)),
      Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 ((co x a % (Δ * m)) • θ ^ (a : ℕ)) ≤ Arithmetic2.artinGaloisDef Δ + Arithmetic2.artinGaloisDef m + d * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 θ := by
    intro a _
    have hr : Arithmetic2.artinGaloisDef (co x a % (Δ * m)) ≤ Arithmetic2.artinGaloisDef (Δ * m) := by
      refine log_abs_le_lem_16 ?_
      rw [abs_of_nonneg (by exact_mod_cast Int.emod_nonneg _ h_ne_zero_hyp_1882)]
      exact_mod_cast (Int.emod_lt _ h_ne_zero_hyp_1882).le
    have deriv_coeff_nat_deg_le_lem_6 : (a : ℝ) * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 θ ≤ d * Arithmetic2.WittSubspaceNs70.logHeightFinrankDef_2 θ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast a.isLt.le) (log_height_ne_zero_lem_4 θ)
    linarith [witt_subspace_le_lem_138 (co x a % (Δ * m)) (θ ^ (a : ℕ)), log_abs_le_lem_66 Δ m,
      ExplicitBounds.WittSubspaceComplexNs.abs_le_lem_486 θ a]
  have hsum := card_sum_le_lem_26 _ _ (by positivity [log_le_lem_1324 Δ, log_le_lem_1324 m, log_height_ne_zero_lem_4 θ]) h_abs_hyp_36
  rw [← key, Finset.card_univ, Fintype.card_fin] at hsum
  have log_height_le_lem_26 := ExplicitBounds.WittSubspaceComplexNs.finrank_le_lem_80 (x - (m : 𝓞 F) * z) (Δ : 𝓞 F)
    (Int.cast_ne_zero.mpr hT.ne_zero)
  rw [hd, ExplicitBounds.WittSubspaceComplexNs.combinatorics_graph_eq_lem_2140] at log_height_le_lem_26
  have hΔ : Arithmetic2.artinGaloisDef Δ ≤ wittSubspaceDef_212 d * Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F :=
      hT.prop_fld_2354
  have hD : 1 ≤ Arithmetic2.WittSubspaceNs70.discrLogAbsDef_6 F := discr_abs_le_lem_18
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  nlinarith [log_le_lem_1324 Δ, mul_le_mul_of_nonneg_left hΔ core_arithmetic_exists_lem_828, mul_le_mul_of_nonneg_left hθ core_arithmetic_exists_lem_828]

end ExplicitBounds.WittSubspaceNs612.WittSubspaceNs60
