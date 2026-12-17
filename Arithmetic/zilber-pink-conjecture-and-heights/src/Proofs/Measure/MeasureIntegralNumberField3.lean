import Proofs.Measure.MeasureIntegralNumberField4

open MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs263.Box
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_10020 NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 aux_sym_5167.aux_sym_10058.AuxNs4887

namespace AuxNs5509

def integralDef_2 (A : AuxStruct6) (P : A.aux_sym_7730) (y z : A.M.F) : ℝ :=
  ∫ p, |p.1 - p.2| ∂aux_sym_6440.aux_decl_825 (A.auxDef_6224 P (y ⊞₂ z)) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z)

theorem dist_le_lem_185 (A : AuxStruct6) (P : A.aux_sym_7730) {y z : A.M.F} {R : ℕ} (hy : aux_sym_10033.AuxNs2652 y R) (hz : aux_sym_10033.AuxNs2652 z R) :
    dist (A.auxDef_6224 P (y ⊞₂ z)) (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z) ^ 2 ≤ 4 * R * integralDef_2 A P y z ∧
      aux_sym_6129 (A.auxDef_6224 P y) (A.auxDef_6224 P z) - aux_sym_6129 y z ≤ 2 * R * integralDef_2 A P y z := by
  have my : AuxNs3783 y 1 R := aux_iff_lem_984.2 hy
  have aux_sym_7331 : AuxNs3783 z 1 R := aux_iff_lem_984.2 hz
  have h_step_17590 : AuxNs3783 (y ⊞₂ z) 1 ((R + R : ℕ) : ℝ) := by
    rw [Nat.cast_add]; exact my.box one_pos aux_sym_7331
  have m₁ : AuxNs3783 (A.auxDef_6224 P (y ⊞₂ z)) 1 ((R + R : ℕ) : ℝ) :=
    aux_iff_lem_984.2 (A.aux_lem_9393 P (aux_iff_lem_984.1 h_step_17590))
  have m₂ : AuxNs3783 (A.auxDef_6224 P y ⊞₂ A.auxDef_6224 P z) 1 ((R : ℝ) + R) :=
    (aux_iff_lem_984.2 (A.aux_lem_9393 P hy)).box one_pos (aux_iff_lem_984.2 (A.aux_lem_9393 P hz))
  rw [Nat.cast_add] at m₁
  obtain ⟨h₁, h₂⟩ := aux_sym_6440.integral_dist_le_lem_3 m₁.aux_sym_7862 m₂.aux_sym_7862
  rw [aux_eq_lem_15214, A.aux_eq_lem_7953 P, A.aux_eq_lem_7953 P, A.aux_eq_lem_7953 P, aux_eq_lem_15214] at h₂
  unfold integralDef_2
  constructor <;> linarith

end AuxNs5509

open AuxNs5509 in
theorem aux_lem_24066 (l1 : AuxNs3374) : AuxNs5509 := by
  intro A y z R _ aux_sym_10730 aux_sym_403 hy hz
  have h_step_1807 := fun (P : Nat.Primes) (s : Finset (A.AuxStruct4 →+* AuxNs265 P)) => l1 A y z R P s aux_sym_10730 aux_sym_403 hy hz
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  refine ⟨⟨fun P => sq_nonneg _, fun P s => ?_⟩, ⟨fun P => sub_nonneg.2 (A.aux_le_lem_2150 P y z), fun P s => ?_⟩⟩
  · calc ∑ τ ∈ s, dist (A.auxDef_6224 ⟨P, τ⟩ (y ⊞₂ z)) (A.auxDef_6224 ⟨P, τ⟩ y ⊞₂ A.auxDef_6224 ⟨P, τ⟩ z) ^ 2
        ≤ ∑ τ ∈ s, 4 * R * integralDef_2 A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (dist_le_lem_185 A ⟨P, τ⟩ hy hz).1
      _ = 4 * R * ∑ τ ∈ s, integralDef_2 A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * R * (A.dim * (2 * A.B.aux_sym_139 P y z)) := mul_le_mul_of_nonneg_left (h_step_1807 P s) (by positivity)
      _ = A.dim * (8 * R * A.B.aux_sym_139 P y z) := by ring
  · calc ∑ τ ∈ s, (aux_sym_6129 (A.auxDef_6224 ⟨P, τ⟩ y) (A.auxDef_6224 ⟨P, τ⟩ z) - aux_sym_6129 y z)
        ≤ ∑ τ ∈ s, 2 * R * integralDef_2 A ⟨P, τ⟩ y z := Finset.sum_le_sum fun τ _ => (dist_le_lem_185 A ⟨P, τ⟩ hy hz).2
      _ = 2 * R * ∑ τ ∈ s, integralDef_2 A ⟨P, τ⟩ y z := (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * R * (A.dim * (2 * A.B.aux_sym_139 P y z)) := mul_le_mul_of_nonneg_left (h_step_1807 P s) (by positivity)
      _ = A.dim * (4 * R * A.B.aux_sym_139 P y z) := by ring

end aux_sym_5167.aux_sym_10058.AuxNs263.Box
