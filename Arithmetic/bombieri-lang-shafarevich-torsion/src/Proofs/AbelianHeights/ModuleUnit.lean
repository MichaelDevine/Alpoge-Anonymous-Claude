import Proofs.MatrixLinear.CanonicalHeightsSubmodule172
import Proofs.WittSubspace.WittSubspaceNs768PolynomialRings664
import Proofs.ArtinGalois.ArtinGaloisNs2550Den
import Proofs.WittSubspace.ArtinGaloisNs3042FinPlaceAbs
set_option autoImplicit false

open Module
theorem CanonicalHeights.P.val (he : CanonicalHeights.wittDef) : CanonicalHeights.IsFinrankLogAbsExistsPred := by
  intro F D fd hD
  have : NumberField F := ⟨⟩
  have hI : CanonicalHeights.P.WittSubspaceNs768.CoreArithmeticNs930 F := fun _ n _ h => CanonicalHeights.P.ArtinGaloisNs2550.combinatorics_graph_le_of_fin_place_lem_2 n h
  have hL : CanonicalHeights.P.WittSubspaceNs768.CoreArithmeticNs1650 F := fun _ _ h => ArtinGaloisNs3042.fin_place_log_finite_of_inf_place_lem h
  refine ⟨fun p v h => ?_, fun z m z0 P v core_arithmetic_eq_lem_15176 => ?_⟩
  · obtain ⟨a, π, h_eq_hyp_8246, h_step_hyp_35446, b⟩ := CanonicalHeights.P.WittSubspaceNs768.val (algebraMap F CanonicalHeights.Q) hI hL hD h
    exact ⟨fun z m => a ⟨z, m⟩, π, π.2, fun e => h_eq_hyp_8246 (Subtype.ext e), h_step_hyp_35446, fun z m z0 => b ⟨z, m⟩ fun e => z0 (congrArg Subtype.val e)⟩
  · have k := CanonicalHeights.P.WittSubspaceNs768.core_arithmetic_eq_lem_14220 (algebraMap F CanonicalHeights.Q) hI hL (z := ⟨z, m⟩) (fun e => z0 (congrArg Subtype.val e)) P v core_arithmetic_eq_lem_15176
    have n0 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast finrank_pos
    have e : ![1, z] = algebraMap F CanonicalHeights.Q ∘ ![1, ⟨z, m⟩] := funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    refine k.trans ?_
    rw [e, he (Fin 2) F _ _, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    exact (mul_div_cancel₀ _ n0.ne').ge.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hD) (div_nonneg (Height.logHeight_nonneg _) n0.le))
