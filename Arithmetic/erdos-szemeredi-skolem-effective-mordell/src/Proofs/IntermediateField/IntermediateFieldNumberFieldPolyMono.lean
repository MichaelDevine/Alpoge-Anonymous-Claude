module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation64
public import Proofs.IntermediateField.IntermediateFieldNumberFieldDerivation74
public import Proofs.NumberField.NumberFieldDerivationPolyEq2

@[expose] public section

noncomputable section
namespace AuxNs3019.AuxNs6255
open NumberField Module Polynomial IntermediateField aux_sym_5167.V aux_sym_5167.V.aux_sym_7037 aux_sym_4157

section Bounds

private lemma aux_mono_lem_6 : Monotone auxDef_9090 := fun a b h => by
  unfold auxDef_9090
  exact Nat.pow_le_pow_left (by omega) 4

private lemma aux_le_lem_8875 (x : ℕ) : x + 1 ≤ auxDef_9090 x := by
  unfold auxDef_9090
  calc x + 1 ≤ 4 * (x + 1) := by omega
    _ = (4 * (x + 1)) ^ 1 := (pow_one _).symm
    _ ≤ (4 * (x + 1)) ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)

private lemma aux_le_lem_5912 (g : ℕ) :
    aux_sym_9263 g (auxDef_621 g) ≤ auxDef_9090^[4] (g + 1) := by
  have h4 : auxDef_9090^[4] (g + 1) =
      auxDef_9090 (auxDef_9090 (auxDef_9090 (auxDef_9090 (g + 1)))) := by
    simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  obtain ⟨R, hR⟩ : ∃ R, R = auxDef_9090 (auxDef_9090 (g + 1)) := ⟨_, rfl⟩
  rw [h4, ← hR]
  have hs1 : auxDef_9090 g ≤ auxDef_9090 (g + 1) := aux_mono_lem_6 (by omega)
  have h_step_2664 : auxDef_9090 g ≤ R := by
    rw [hR]
    exact hs1.trans ((Nat.le_succ _).trans (aux_le_lem_8875 _))
  have hrR : auxDef_9090 (auxDef_9090 g) ≤ R := by
    rw [hR]
    exact aux_mono_lem_6 hs1
  have h_step_52882 : g + 2 ≤ R := by
    rw [hR]
    exact (aux_le_lem_8875 (g + 1)).trans ((Nat.le_succ _).trans (aux_le_lem_8875 _))
  have hR1 : 1 ≤ R := by omega
  have h_step_49090 : R ≤ R ^ 3 := by
    calc R = R ^ 1 := (pow_one R).symm
      _ ≤ R ^ 3 := Nat.pow_le_pow_right hR1 (by norm_num)
  have hc : auxDef_621 g ≤ R ^ 3 := by
    unfold auxDef_621
    calc auxDef_9090 (auxDef_9090 g) * auxDef_9090 g * (g + 2) ≤ R * R * R :=
          Nat.mul_le_mul (Nat.mul_le_mul hrR h_step_2664) h_step_52882
      _ = R ^ 3 := by ring
  unfold aux_sym_9263
  have hx : g + auxDef_621 g + 1 ≤ 3 * R ^ 3 := by omega
  have aux_sym_5406 : (R : ℕ) ^ 15 ≤ (R + 1) ^ 16 :=
    (Nat.pow_le_pow_left (Nat.le_succ R) 15).trans (Nat.pow_le_pow_right (by omega) (by norm_num))
  calc 100 * (g + auxDef_621 g + 1) ^ 5 ≤ 100 * (3 * R ^ 3) ^ 5 :=
        Nat.mul_le_mul le_rfl (Nat.pow_le_pow_left hx 5)
    _ = 24300 * R ^ 15 := by ring
    _ ≤ 4 ^ 20 * (R + 1) ^ 16 := Nat.mul_le_mul (by norm_num) aux_sym_5406
    _ = (4 * (4 * (R + 1)) ^ 4) ^ 4 := by ring
    _ ≤ (4 * ((4 * (R + 1)) ^ 4 + 1)) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    _ = auxDef_9090 (auxDef_9090 R) := by unfold auxDef_9090; ring

end Bounds

section AuxNs6858
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

private lemma aux_lem_21971 {t y f : K} {g g' : ℕ} {H H' : ℝ} (h : aux_sym_96 F t y g H f) (hg : g ≤ g')
    (hH : H ≤ H') : aux_sym_96 F t y g' H' f := by
  obtain ⟨A, B, hB, hA, h_step_14542, h_step_17840, h_step_4549, he⟩ := h
  exact ⟨A, B, hB, ⟨hA.1.trans hg, fun i => (hA.2 i).trans hg⟩, h_step_14542.trans hg,
    fun i j => (h_step_17840 i j).trans hH, fun j => (h_step_4549 j).trans hH, he⟩

private lemma aux_le_lem_986 (P : F[X][X]) : 0 ≤ aux_decl_136 P :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

end AuxNs6858

theorem aux_lem_16597 : auxDef_9688 := by
  intro hinv F K _ _ _ _ P t y f D g H hP hD aux_sym_8921 hH hf m
  have h_step_8519 : 0 ≤ H := (aux_le_lem_986 P).trans hH
  have aux_sym_6565 := log_of_number_field_derivation_lem hD h_step_8519 hf (of_number_field_derivation_lem_4 hinv hP hD aux_sym_8921 hH) m
  have hle := aux_le_lem_5912 g
  refine aux_lem_21971 aux_sym_6565 (Nat.mul_le_mul_right _ hle) ?_
  have aux_sym_5417 : 0 ≤ Real.log ((m : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  have hle' : (aux_sym_9263 g (auxDef_621 g) : ℝ) ≤ (auxDef_9090^[4] (g + 1) : ℕ) := by
    exact_mod_cast hle
  gcongr

end AuxNs3019.AuxNs6255
