module
public import Proofs.AbelianHeights.ConvexMeasureNs62DetEqMatrix
public import Proofs.AbelianHeights.ConvexMeasureNs62AbelianHeightsExists

@[expose] public section

namespace Corollaries.ConvexMeasureNs62

open AbcStatement IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] [NumberField F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type}
  [Field L] [NumberField L]

theorem det_le_of_finrank_matrix_lem {B : ℕ → ℕ} (hB : FinrankStruct136 B) (f : Frame W p L)
    (hΔ : W.Δ ≠ 0) (abs_eq_lem_1044 : IsAbelianHeightsExistsPred52 W) {d : ℕ} (hd : finrank ℚ F ≤ d) (a b : F →+* L)
    {X₀ : Matrix (Fin 2) (Fin 2) ℤ} (h_step_hyp_40824 : CoreArithmeticNs3616 X₀ (f.τ a) (f.τ b))
    (hgen : ∀ X, CoreArithmeticNs3616 X (f.τ a) (f.τ b) → ∃ k : ℤ, X = k • X₀) :
    X₀.det ≤ B (60 * d ^ 2) := by
  obtain ⟨P, h_step_hyp_30152, hstab⟩ := det_eq_of_matrix_lem_16 f hΔ a b h_step_hyp_40824 hgen
  rcases le_or_gt X₀.det 0 with hle | hlt
  · exact hle.trans (Int.natCast_nonneg _)
  have hP : 0 < addOrderOf P := by exact_mod_cast h_step_hyp_30152 ▸ hlt
  set matrixDef_514 : IntermediateField ℚ L := a.toRatAlgHom.fieldRange
  set AlgClosureLoc6 : IntermediateField ℚ L := b.toRatAlgHom.fieldRange
  set K : IntermediateField ℚ L := matrixDef_514 ⊔ AlgClosureLoc6
  have h_iff_hyp_24 : ∀ y, a y ∈ K := fun y => le_sup_left (a := matrixDef_514) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have h_step_hyp_38104 : ∀ y, b y ∈ K := fun y => le_sup_right (b := AlgClosureLoc6) (AlgHom.mem_fieldRange.2 ⟨y, rfl⟩)
  have h_sum_le_hyp_20 : finrank ℚ matrixDef_514 = finrank ℚ F := (AlgHom.equivFieldRange _).toLinearEquiv.finrank_eq.symm
  have h_step_hyp_38314 : finrank ℚ AlgClosureLoc6 = finrank ℚ F := (AlgHom.equivFieldRange _).toLinearEquiv.finrank_eq.symm
  have IsPolyCoeffNatDegLePred6 : finrank ℚ K ≤ 60 * d ^ 2 := by
    refine (IntermediateField.finrank_sup_le matrixDef_514 AlgClosureLoc6).trans ?_
    rw [h_sum_le_hyp_20, h_step_hyp_38314]
    calc finrank ℚ F * finrank ℚ F ≤ d * d := Nat.mul_le_mul hd hd
      _ ≤ 60 * d ^ 2 := by nlinarith
  let f' : F →+* K := a.codRestrict K h_iff_hyp_24
  let κ : K →+* ℂ := f.ι.comp (algebraMap K L)
  have hf : κ.comp f' = f.ι.comp a := RingHom.ext fun _ => rfl
  have hbound := abelian_heights_le_of_finrank_lem hB hΔ abs_eq_lem_1044 (f.ι.comp a) f' κ hf IsPolyCoeffNatDegLePred6 P hP
    fun τ h hτ => hstab τ h (fun y => hτ ⟨a y, h_iff_hyp_24 y⟩) (fun y => hτ ⟨b y, h_step_hyp_38104 y⟩)
  rw [← h_step_hyp_30152]
  exact_mod_cast hbound

end Corollaries.ConvexMeasureNs62
