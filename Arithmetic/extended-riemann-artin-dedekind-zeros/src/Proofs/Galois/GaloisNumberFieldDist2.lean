module

public import Proofs.Galois.GaloisNumberFieldDist10
public import Proofs.Metric.DistNnrealFinset12
public import Proofs.Galois.GaloisNumberFieldDist14

@[expose] public section

noncomputable section

namespace aux_sym_10207.AuxNs1824

open aux_sym_4249 aux_sym_4249.aux_sym_10020 aux_sym_4249.aux_sym_1256 aux_sym_9833.Field aux_sym_10207.AuxNs1824.aux_sym_223
open scoped NNReal NumberField

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : AuxStruct6 L} {p : aux_sym_360 L} {ι : Type}
  {ℓ : ι → h.W.M.F × h.W.M.F} {A : ℝ≥0} {ρ o : ℝ}

namespace AuxStruct10

theorem drop (U : AuxStruct10 h p ℓ A ρ o) {γ : ℝ}
    (hγ : 2 * (U.r' + 1) * √(U.e + 2 * U.κ) + U.κ + U.r' * √(2 * (U.e + U.κ)) +
      A * U.θ * (10 * ρ + 5 * U.θ) ≤ A * γ) :
    ∀ y u : h.W.M.F, (y, u) ∈ aux_decl_482 h.toExt ℓ o → ∀ z w : h.W.M.F, aux_sym_270 h.toExt ρ z →
      aux_sym_270 h.toExt ρ w → AuxNs2807 h.toExt {u} {z, w} →
        |U.s.auxDef_274.b z (U.s.auxDef_274.aux_sym_344 (A • (u ⊞₂ w))) - U.s.auxDef_274.b z (U.s.auxDef_274.aux_sym_344 (A • w))| ≤ A * γ := by
  intro y u h_step_241 z w hz hw hap
  obtain ⟨i, u₁, z₁, w₁, J, aux_sym_5952, hzJ, h_step_54908, hu₁, hz₁, hw₁, hnz, h_step_36821, hdu, h_step_13830, heq⟩ :=
    AuxNs4092.aux_lem_16621 U h_step_241 hz hw hap
  obtain ⟨z₂, h_step_48718, h_step_48813, h_step_18160, h_step_24935⟩ := aux_lem_29105 h.toExt hz₁ hzJ U.fld_2680
  obtain ⟨w₂, h_step_49689, h_step_17243, h_step_38669, h_step_54001⟩ := aux_lem_29105 h.toExt hw₁ h_step_54908 U.fld_2680
  have hρ : 0 ≤ ρ := (aux_sym_10020.aux_sym_6881 _).trans hnz
  have hθ : 0 ≤ U.θ := U.fld_2680.le
  have hA : (1 : ℝ) ≤ A := by exact_mod_cast U.aux_sym_10029
  have h_step_590 := U.aux_sym_4136
  have hmono : ρ + U.θ ≤ A * (ρ + U.θ) := le_mul_of_one_le_left (by linarith) hA
  have h_step_47455 : aux_sym_2804 z₂ ≤ ρ + U.θ := by
    have := dist_triangle z₂ z₁ 0
    rw [dist_comm] at h_step_24935
    change dist z₁ 0 ≤ ρ at hnz
    change dist z₂ 0 ≤ ρ + U.θ
    linarith
  have h_step_12311 : aux_sym_2804 w₂ ≤ ρ + U.θ := by
    have := dist_triangle w₂ w₁ 0
    rw [dist_comm] at h_step_54001
    change dist w₁ 0 ≤ ρ at h_step_36821
    change dist w₂ 0 ≤ ρ + U.θ
    linarith
  have h_step_44986 : z₂ ∈ finsetDef_49 h.toExt U.r' := ⟨h_step_48718, h_step_48813, by linarith, J, aux_sym_5952, h_step_18160⟩
  have h_step_34643 : A • w₂ ∈ finsetDef_49 h.toExt U.r' := by
    obtain ⟨a, ha⟩ := h_step_17243
    refine ⟨AuxNs6320.of_nnreal_lem_359 h_step_49689 A, ⟨A * a, ha.smul A⟩, ?_, J, aux_sym_5952, AuxNs4092.of_nnreal_finset_lem_9 A h_step_38669⟩
    rw [aux_sym_10020.aux_eq_lem_14871]
    exact (mul_le_mul_of_nonneg_left h_step_12311 A.2).trans h_step_590
  have h_step_22970 : auxDef_1821 ((auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2) := by
    obtain ⟨h_step_43800, -⟩ := U.aux_sym_5172
    have h0 : auxDef_1821 (A • (auxDef_8594 h.toExt).φ (U.aux_sym_3989 i).2) := (h_step_43800 _ (U.mem i).2.1).1
    unfold auxDef_1821 at h0 ⊢
    rw [aux_sym_6440.aux_sym_1080] at h0
    exact (mul_eq_zero.1 h0).resolve_left (ne_of_gt (show (0 : ℝ) < A by linarith))
  have key := AuxNs4092.le_of_dist_nnreal_lem_2 (AuxNs281.auxDef_6411 (h.aux_sym_7739 p)) U.s.aux_lem_10371 U.aux_sym_940 U.aux_sym_5172 U.adm
    (U.mem i).2.1 h_step_22970 hu₁ hz₁ hw₁ h_step_44986 h_step_49689 h_step_34643 hdu h_step_24935 h_step_54001 h_step_13830 hnz h_step_36821 U.aux_sym_2272 U.fld_2906
  rw [heq]
  have aux_sym_9549 : A * U.θ * (6 * ρ + 4 * U.θ) ≤ A * U.θ * (10 * ρ + 5 * U.θ) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg A.2 hθ)
  linarith

end AuxStruct10

end aux_sym_10207.AuxNs1824
