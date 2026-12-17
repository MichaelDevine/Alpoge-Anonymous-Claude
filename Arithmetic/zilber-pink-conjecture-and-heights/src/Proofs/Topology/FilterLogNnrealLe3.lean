import Proofs.Topology.FilterNnrealSumLe
import Proofs.Finset.ExpLogNnreal
import Proofs.Topology.PrimeFilterNnrealLe
import Proofs.Topology.PrimeFilterNnrealLe2
import Proofs.Metric.DistNnrealFinsetLe4
import Proofs.Topology.FilterLogNnreal
import Proofs.Prime.PrimeLogFinsetLe

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs5582
open aux_sym_4249 aux_sym_4249.AuxNs1028 aux_sym_4249.AuxNs1028.AuxNs5013 aux_sym_10020

theorem aux_lem_5631 {M n : ℕ} {c₀ J t : ℝ} (hM : c₀ ≤ M) (hT : 10 ^ 6 * ((aux_sym_5687 M n : ℝ) + 1) ^ 3 ≤ t)
    (hK : t ^ aux_sym_5477 M n ≤ J) (aux_sym_5417 : Real.log J ≤ t) :
    aux_sym_6058 n (aux_sym_2422 M n) (aux_sym_4221 M n) c₀ J t ∧ ∀ k ≤ aux_sym_5477 M n, t ^ k ≤ J := by
  have m0 : (0 : ℝ) ≤ aux_sym_5687 M n := Nat.cast_nonneg _
  have m1 : (n : ℝ) ≤ aux_sym_5687 M n := Nat.cast_le.2 (le_trans (le_max_left n 10) (le_max_left _ _))
  have aux_sym_9946 : (M : ℝ) ≤ aux_sym_5687 M n := Nat.cast_le.2 (le_max_right _ _)
  have aux_sym_8728 : (aux_sym_5687 M n : ℝ) + 1 ≤ ((aux_sym_5687 M n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
  have lin : 10 ^ 6 * ((aux_sym_5687 M n : ℝ) + 1) ≤ t := by linarith
  have h_step_24029 : (20 : ℝ) ≤ t := by linarith
  have aux_sym_9569 : ∀ k ≤ aux_sym_5477 M n, t ^ k ≤ J := fun k hk => (pow_le_pow_right₀ (by linarith) hk).trans hK
  have hC : t ^ aux_sym_4221 M n ≤ J := aux_sym_9569 _ (by unfold aux_sym_5477; omega)
  have one : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (by linarith)).2 (by linarith [Real.exp_one_lt_d9])
  have aux_sym_9729 : (aux_sym_4221 M n : ℝ) ≤ t :=
    calc (aux_sym_4221 M n : ℝ) ≤ aux_sym_4221 M n * Real.log t := le_mul_of_one_le_right (Nat.cast_nonneg _) one
      _ = Real.log (t ^ aux_sym_4221 M n) := (Real.log_pow _ _).symm
      _ ≤ Real.log J := Real.log_le_log (by positivity) hC
      _ ≤ t := aux_sym_5417
  have pos : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
  refine ⟨⟨aux_sym_5417, h_step_24029.trans (by simpa using aux_sym_9569 1 (by unfold aux_sym_5477; omega)), by unfold aux_sym_2422; omega,
    ⟨aux_sym_9729, by linarith, by nlinarith⟩, hC, aux_sym_9569 _ (by unfold aux_sym_5477; omega)⟩, aux_sym_9569⟩

theorem aux_lem_26094 {A : aux_sym_279} (d : AuxNs273 A) {c₀ : ℝ} {M n : ℕ} {J t : ℝ} (hc : d.aux_decl_646 c₀) (hM : c₀ ≤ M)
    (hT : 10 ^ 6 * ((aux_sym_5687 M n : ℝ) + 1) ^ 3 ≤ t) (hK : t ^ aux_sym_5477 M n ≤ J) (aux_sym_5417 : Real.log J ≤ t) (𝔖 : Finset ℝ)
    (h𝔖 : ∀ z ∈ 𝔖, t ^ 2 ≤ z ∧ z ≤ 2 * J) (card : 100 * (n : ℝ) * 𝔖.card ≤ t ^ 3) :
    ∃ S : AuxNs1460 d n, aux_sym_25 S (aux_sym_2422 M n) J t ∧ aux_sym_6058 n (aux_sym_2422 M n) (aux_sym_4221 M n) S.c₀ J t ∧ S.sizes = 𝔖 ∧ S.c₀ = c₀ := by
  obtain ⟨hB, aux_sym_9569⟩ := aux_lem_5631 hM hT hK aux_sym_5417
  have m1 : n ≤ aux_sym_5687 M n := le_trans (le_max_left n 10) (le_max_left _ _)
  have aux_sym_1112 : 10 ≤ aux_sym_5687 M n := le_trans (le_max_right n 10) (le_max_left _ _)
  have aux_sym_3185 : (2 : ℝ) ≤ (aux_sym_5687 M n : ℝ) := by exact_mod_cast (show 2 ≤ aux_sym_5687 M n by omega)
  have aux_sym_8362 : c₀ ≤ (aux_sym_5687 M n : ℝ) := hM.trans (Nat.cast_le.2 (le_max_right _ _))
  have h_step_24029 : (20 : ℝ) ≤ t := by linarith [hB.fld_360.2.1, Nat.cast_nonneg (α := ℝ) n]
  have lifts := aux_sym_5167.aux_sym_2357.of_log_lem_18 d hc (b := aux_sym_2422 M n) (c := aux_sym_3954 n) le_rfl m1 aux_sym_1112 aux_sym_3185 aux_sym_8362 le_rfl le_rfl hT
    (aux_sym_9569 _ (by unfold aux_sym_5477; omega)) aux_sym_5417
  have small : 3 * aux_sym_36 t < 1 - 1 / 2 := by
    have : aux_sym_36 t ≤ (20 : ℝ)⁻¹ ^ 2 := pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) h_step_24029) 2
    linarith
  obtain ⟨ζ, ζ', aux_sym_7346, aux_sym_5309⟩ := aux_le_lem_4128 (θ := 1 / 2) le_rfl (by norm_num) (by linarith [hB.fld_723])
    (by linarith) small (aux_sym_9569 _ (by unfold aux_sym_5477; omega)) (by linarith [hB.aux_sym_1946]) lifts
  obtain ⟨S, num, sizes, e, -⟩ := AuxNs1686.aux_lem_8001 (aux_sym_5167.E.AuxNs1686.aux_sym_8188.aux_lem_21513 aux_sym_5167.E.AuxNs1686.aux_sym_8188.aux_lem_6472)
    (AuxNs1686.aux_lem_17485 AuxNs1686.aux_lem_33444) (AuxNs1686.aux_lem_27320 aux_sym_5167.E.AuxNs1686.aux_lem_24853) AuxNs1686.aux_lem_21140 AuxNs1686.AuxNs3910.aux_lem_3709
    ⟨aux_sym_2422 M n, aux_sym_4221 M n, c₀, J, t, hc, hB, ζ, ζ', aux_sym_7346, aux_sym_5309⟩ 𝔖 h𝔖 card
  exact ⟨S, num, by rw [e]; exact hB, sizes, e⟩

end aux_sym_5167.E.AuxNs5582
