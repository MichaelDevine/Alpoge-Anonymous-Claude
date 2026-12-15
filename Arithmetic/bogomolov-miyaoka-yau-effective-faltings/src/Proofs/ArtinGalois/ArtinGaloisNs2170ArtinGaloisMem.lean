module
public import Proofs.ArtinGalois.ArtinGaloisNs2170ArtinGaloisEqPart5

@[expose] public section

noncomputable section

open ArtinGaloisNs1868.V IntermediateField
open scoped WithZero

namespace ArtinGaloisNs2170

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [CoreArithmeticNs2252 k F]

theorem artin_galois_mem_of_sum_lem_10 {x : F} (hx : IsDerivCoeffExistsPred2 k x) (D : CoreArithmeticNs1746 k F) {α : CoreArithmeticNs226 k F → F}
    (hα : α ∈ submoduleDef_132 k F)
    (h0 : ∀ h ∈ matrixDef_200 (submoduleSuppDef k x - D), ∑ᶠ P : CoreArithmeticNs226 k F, combinatoricsGraphDef_30 k x P (α P * h) = 0) :
    ∃ f : F, (α - fun _ => f) ∈ MatrixLinearNs2008 D := by
  classical
  obtain ⟨ω, hω, hres⟩ := artin_galois_prop_of_sum_lem_64 hx
  set W := submoduleSuppDef k x
  by_contra coeff_ne_zero_of_val_lem
  let α' : submoduleDef_132 k F := ⟨α, hα⟩
  have hα' : α' ∉ IsSubmoduleIffPred36 D := fun h => coeff_ne_zero_of_val_lem (submodule_exists_lem_2.1 h)
  obtain ⟨η, hη, mvpoly_poly_coeff_eq_lem_106⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hα' inferInstance
  have h_eq_hyp_2760 : η ∈ (IsSubmoduleIffPred36 D).dualAnnihilator :=
    (Submodule.mem_dualAnnihilator _).2 fun β hβ => by
      have := Submodule.mem_map_of_mem (f := η) hβ
      rwa [mvpoly_poly_coeff_eq_lem_106, Submodule.mem_bot] at this
  let ω' : Module.Dual k (submoduleDef_132 k F) := ω ∘ₗ (submoduleDef_132 k F).subtype.restrictScalars k
  have m : ∀ E, ω' ∈ (IsSubmoduleIffPred36 E).dualAnnihilator ↔ E ≤ W := fun E => artin_galois_eq_zero_lem_260.trans
    ((and_iff_right hω.const).trans
      (Iff.trans ⟨fun a β b => a ⟨β, _, b⟩ b, fun a β => a β⟩ (hω.kill E)))
  obtain ⟨P⟩ : Nonempty (CoreArithmeticNs226 k F) := inferInstance
  have n : ω' ≠ 0 := fun z => by simpa using (m (W + IsConvexMeasureExistsPred2 P)).1 (z ▸ zero_mem _) P
  obtain ⟨f, hf⟩ := artin_galois_exists_lem_858 ((m (D ⊓ W)).2 inf_le_right)
    (Submodule.dualAnnihilator_anti
      (Submodule.comap_mono (sup_le_sup_right (artin_galois_le_lem_3802 (inf_le_left (a := D))) _)) h_eq_hyp_2760) n
  have h_le_hyp_8228 : f ∈ matrixDef_200 (W - D) := by
    rcases eq_or_ne f 0 with rfl | linear_recurrence_eq_lem_96
    · exact zero_mem _
    have := artin_galois_mem_lem_986 (hf ▸ h_eq_hyp_2760) ((artin_galois_iff_lem_658 (D := val_iff_lem_160 k f) (inv_ne_zero linear_recurrence_eq_lem_96)).2 (by
      rw [← witt_subspace_ne_zero_lem_262 (inv_ne_zero linear_recurrence_eq_lem_96) linear_recurrence_eq_lem_96, inv_mul_cancel₀ linear_recurrence_eq_lem_96, artin_galois_iff_lem_718.2 ⟨1, map_one _⟩]))
    rw [show IsCoreArithmeticEqPred2478 (IsCoreArithmeticEqPred2478 ω' f) f⁻¹ = ω' from LinearMap.ext fun β => by simp [artin_galois_iff_lem_446, linear_recurrence_eq_lem_96], m] at this
    rw [artin_galois_iff_lem_658 linear_recurrence_eq_lem_96, ← add_sub_assoc, sub_nonneg, add_comm]
    exact sub_le_iff_le_add.1 this
  apply hη
  rw [← hf, artin_galois_iff_lem_446]
  change ω (f • α) = 0
  rw [hres _ ((submoduleDef_132 k F).smul_mem f hα)]
  simpa [mul_comm] using h0 f h_le_hyp_8228

end ArtinGaloisNs2170
