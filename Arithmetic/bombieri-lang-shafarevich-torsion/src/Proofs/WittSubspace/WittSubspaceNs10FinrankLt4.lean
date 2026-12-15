import Proofs.WittSubspace.WittSubspaceNs10InfPlaceIdeal

open scoped NNReal BigOperators nonZeroDivisors
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville NumberField WittSubspaceNs70

namespace WittSubspaceNs842

lemma finrank_lt_lem_4 (F : Type) [Field F] [NumberField F] : 0 < finrankExpDef_2 F := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  unfold finrankExpDef_2
  positivity

lemma inf_place_exp_prop_of_ideal_norm_ideal_lem {F : Type} [Field F] [NumberField F] (u : 𝓞 F) :
    ((FractionalIdeal.absNorm (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) : ℚ) : ℝ) ≤
      ∏ w : InfinitePlace F, Real.exp (logNorm u) ^ w.mult := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  rw [FractionalIdeal.absNorm_span_singleton, Finset.prod_pow_eq_pow_sum, ← Real.exp_nat_mul,
    InfinitePlace.sum_mult_eq, logNorm, mul_div_cancel₀ _ hd.ne', artinGaloisDef,
    Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _)), ← Algebra.coe_norm_int]
  push_cast
  exact le_max_right _ _

end WittSubspaceNs842

theorem witt_subspace_ne_zero_lem_82 : ∀ (_ : InfPlaceIdealNormIdealStruct6), ExpStruct26 := by
  intro h F _ _ u hu
  have huF : (u : F) ≠ 0 := by exact_mod_cast hu
  obtain ⟨x, hx, hxw⟩ := h F (FractionalIdeal.spanSingleton (𝓞 F)⁰ (u : F)) (fun _ => Real.exp (logNorm u))
    (by rwa [Ne, FractionalIdeal.spanSingleton_eq_zero_iff]) (fun _ => Real.exp_pos _) (WittSubspaceNs842.inf_place_exp_prop_of_ideal_norm_ideal_lem u)
  obtain ⟨v, rfl⟩ := (FractionalIdeal.mem_spanSingleton (𝓞 F)⁰).mp hx
  have hcast : ((u * v : 𝓞 F) : F) = v • (u : F) := by
    rw [Algebra.smul_def]; push_cast; ring
  refine ⟨v, ?_, fun w => by rw [hcast]; exact hxw w⟩
  rintro rfl
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace F))
  have h1 := (hxw w).1
  rw [zero_smul, map_zero] at h1
  exact absurd h1 (not_le.mpr (mul_pos (WittSubspaceNs842.finrank_lt_lem_4 F) (Real.exp_pos _)))

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
