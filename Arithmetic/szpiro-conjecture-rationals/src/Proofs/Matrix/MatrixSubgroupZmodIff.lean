module
public import Proofs.Weierstrass.WeierstrassPolyPowerSeries7

public import Proofs.Weierstrass.WeierstrassMvpolyLinIndep

@[expose] public section

namespace AuxNs3019

open CongruenceSubgroup Matrix
open scoped MatrixGroups

private lemma aux_iff_lem_752 (N : ℕ) (g : SL(2, ℤ)) : g ∈ Gamma0 N ↔ (N : ℤ) ∣ g 1 0 := by
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma matrix_eq_lem_96 (N : ℕ) :
    ((aux_sym_9510 N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (N : ℤ), 1] := rfl

private lemma matrix_eq_lem_52 (N n : ℕ) :
    ((aux_sym_9510 N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; (N : ℤ) * n, 1] := by
  induction n with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ]
    change ((aux_sym_9510 N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
      ((aux_sym_9510 N : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [ih, matrix_eq_lem_96]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    ring

private lemma aux_eq_lem_15200 (N n : ℕ) (g : SL(2, ℤ)) :
    (aux_sym_9510 N ^ n * g) 1 0 = (N : ℤ) * n * g 0 0 + g 1 0 := by
  change (((aux_sym_9510 N ^ n : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
    (g : Matrix (Fin 2) (Fin 2) ℤ)) 1 0 = _
  rw [matrix_eq_lem_52]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma mem_of_zmod_prime_lem (N p : ℕ) [Fact p.Prime] (g : SL(2, ℤ)) (hg : g ∈ Gamma0 N)
    (ha : ((g 0 0 : ℤ) : ZMod p) ≠ 0) : ∃ n : ℕ, aux_sym_9510 N ^ n * g ∈ Gamma0 (p * N) := by
  obtain ⟨c, hc⟩ := (aux_iff_lem_752 N g).1 hg
  set n : ℕ := (-(c : ZMod p) * ((g 0 0 : ℤ) : ZMod p)⁻¹).val with hn
  have hk : (p : ℤ) ∣ (n : ℤ) * g 0 0 + c := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hn, ZMod.natCast_zmod_val, inv_mul_cancel_right₀ ha, neg_add_cancel]
  refine ⟨n, ?_⟩
  rw [aux_iff_lem_752, aux_eq_lem_15200, hc]
  obtain ⟨m, hm⟩ := hk
  exact ⟨m, by push_cast; linear_combination (N : ℤ) * hm⟩

private lemma aux_mem_lem_2138 (M : ℕ) : ModularGroup.T ∈ Gamma0 M := by
  rw [aux_iff_lem_752, ModularGroup.coe_T]
  simp

private lemma zmod_ne_zero_of_prime_lem_3 (p : ℕ) [Fact p.Prime] (g : SL(2, ℤ))
    (ha : ((g 0 0 : ℤ) : ZMod p) = 0) : (((ModularGroup.T * g) 0 0 : ℤ) : ZMod p) ≠ 0 := by
  have aux_sym_6395 : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    have := g.det_coe
    rwa [Matrix.det_fin_two] at this
  have hcast := congrArg (Int.cast : ℤ → ZMod p) aux_sym_6395
  change (((((ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) *
    (g : Matrix (Fin 2) (Fin 2) ℤ)) 0 0 : ℤ) : ZMod p) ≠ 0
  rw [ModularGroup.coe_T]
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.empty_val', Matrix.cons_val_fin_one, one_mul]
  intro h
  push_cast at h hcast
  rw [ha, zero_add] at h
  rw [ha, h] at hcast
  simp at hcast

theorem aux_lem_2295 : subgroupPrimeDef_3 := by
  intro N p hp
  have := Fact.mk hp
  apply le_antisymm
  · refine sup_le ?_ ?_
    · intro g hg
      rw [aux_iff_lem_752] at hg ⊢
      exact dvd_trans ⟨p, by push_cast; ring⟩ hg
    · rw [Subgroup.zpowers_le, aux_iff_lem_752, matrix_eq_lem_96]
      simp
  · intro g hg
    set H := Gamma0 (p * N) ⊔ Subgroup.zpowers (aux_sym_9510 N)
    have aux_sym_6589 : ∀ n : ℕ, aux_sym_9510 N ^ n ∈ H := fun n =>
      Subgroup.mem_sup_right (Subgroup.npow_mem_zpowers _ n)
    have hG : ∀ x ∈ Gamma0 (p * N), x ∈ H := fun x hx => Subgroup.mem_sup_left hx
    by_cases ha : ((g 0 0 : ℤ) : ZMod p) = 0
    · have h_step_7668 : ModularGroup.T * g ∈ Gamma0 N :=
        (Gamma0 N).mul_mem (aux_mem_lem_2138 N) hg
      obtain ⟨n, hn⟩ := mem_of_zmod_prime_lem N p _ h_step_7668 (zmod_ne_zero_of_prime_lem_3 p g ha)
      have hg' : g = ModularGroup.T⁻¹ *
          ((aux_sym_9510 N ^ n)⁻¹ * (aux_sym_9510 N ^ n * (ModularGroup.T * g))) := by group
      rw [hg']
      exact H.mul_mem (H.inv_mem (hG _ (aux_mem_lem_2138 _)))
        (H.mul_mem (H.inv_mem (aux_sym_6589 n)) (hG _ hn))
    · obtain ⟨n, hn⟩ := mem_of_zmod_prime_lem N p g hg ha
      have hg' : g = (aux_sym_9510 N ^ n)⁻¹ * (aux_sym_9510 N ^ n * g) := by group
      rw [hg']
      exact H.mul_mem (H.inv_mem (aux_sym_6589 n)) (hG _ hn)

end AuxNs3019
