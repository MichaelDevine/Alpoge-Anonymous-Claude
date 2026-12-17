module

public import Proofs.Topology.FrequentlyFilterFinset2
public import Proofs.Topology.FilterFinsetSumEq5
public import Proofs.Topology.FilterDistFinset3
public import Proofs.Topology.FilterExpFinset4
import Proofs.Topology.FilterFinsetSumEq4
import Proofs.Finset.LogFinsetCard46
import Proofs.Finset.FinsetCardSumEq19

@[expose] public section

open Finset Filter Topology

namespace aux_sym_4249

namespace AuxNs1051

def AuxNs1833 (u J : ℕ) (D : (aux_sym_7379 → Fin (2 ^ u)) → ℚ) : Prop :=
  ∃ R : Fin J → (aux_sym_7379 → Fin (2 ^ u)) → ℚ, D = ∑ j, R j ∧ ∀ j, ∃ p ≤ u,
    AuxNs451 (R j) (aux_decl_662 auxDef_8380 fun i => Fin (2 ^ ![p, p, u - p, u - p] i))

theorem aux_lem_31066 (h : ¬ AuxNs665) {δ : ℝ} (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (C₀ : ℕ) :
    ∀ᶠ u : ℕ in atTop, ∃ (L : Fin 3 → (aux_sym_7379 → Fin (2 ^ u)) → ℚ) (J : ℕ), 0 < J ∧
      (J : ℝ) ≤ 2 ^ (δ * u) ∧
      AuxNs1833 u J (L 0) ∧ AuxStruct11 L (1 / 2 ^ (C₀ * u)) (2 ^ (8 * u)) := by
  filter_upwards [not_frequently.1 fun H => h (AuxNs5991.aux_lem_560 ⟨δ, C₀ + 5, hδ.1, H⟩),
    eventually_ge_atTop 2] with u hu hu2
  push_neg at hu
  obtain ⟨J, aux_sym_5952, hR⟩ := hu
  have h_step_8379 : (J : ℝ) ≤ 2 ^ u := aux_sym_5952.trans <| by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (mul_le_of_le_one_left u.cast_nonneg hδ.2)
  obtain ⟨L, t, h_step_14704, hS⟩ := sum_eq_lem_357 hu2 h_step_8379 hR
  rcases Nat.eq_zero_or_pos J with rfl | h_step_35628
  · exact ⟨L, 1, one_pos,
      by exact_mod_cast Real.one_le_rpow one_le_two (mul_nonneg hδ.1.le u.cast_nonneg),
      ⟨fun _ => 0, by simpa using h_step_14704, fun _ => ⟨0, u.zero_le, AuxNs6664.aux_sym_256.aux_sym_81⟩⟩, hS⟩
  · exact ⟨L, J, h_step_35628, aux_sym_5952, ⟨_, h_step_14704, fun j => ⟨(t j).p, (t j).hp,
      (AuxNs451.smul _ _).trans (aux_lem_17399 (t j)).aux_sym_81⟩⟩, hS⟩

private theorem aux_lem_14557 {Q : Type} [Fintype Q] {a q : ℕ} (h : a ∣ q) (T : (aux_sym_7379 → Q) → ℚ) :
    AuxNs2818 ((q : ℚ) • T) ((a : ℚ) • T) := by
  obtain ⟨c, rfl⟩ := h
  simpa [smul_smul, mul_comm] using AuxNs2818.aux_lem_3160 (c : ℤ) ((a : ℚ) • T)

theorem log_sum_le_lem_20 {u J : ℕ} (aux_sym_5952 : 0 < J) (L : Fin 3 → (aux_sym_7379 → Fin (2 ^ u)) → ℚ)
    (hL : AuxNs1833 u J (L 0)) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ (k : ℕ) (τ : Fin 3 → ℕ), τ 0 ≤ k →
      ∃ (R : Fin (u * k + 1) → (aux_sym_7379 → Fin k → Fin (2 ^ u)) → ℚ) (sz : Fin (u * k + 1) → Fin 4 → ℕ),
        aux_decl_1013 L k τ = ∑ P, R P ∧ ∀ P, (∀ i, 0 < sz P i) ∧
          AuxNs3608 (H ^ k) (R P) (aux_decl_662 auxDef_8380 fun i => Fin (sz P i)) ∧
          ∑ z, |(R P z : ℝ)| ≤ H ^ k ∧
          ∑ i, Real.log (sz P i) ≤
            (2 * u * k + 2 * u * (k - τ 0) + 3 * k) * Real.log 2 + 3 * k * Real.log J := by
  obtain ⟨R₀, hR₀, hp⟩ := hL
  choose p hpu h_step_11635 using hp
  choose H a ha0 h_step_52633 h_step_20675 using fun j => (h_step_11635 j).aux_exists_lem_72
  choose b aux_sym_989 hb using fun c => aux_lem_3193 (L c)
  obtain ⟨q, hqa, hqb, aux_sym_2439⟩ : ∃ q : ℕ, (∀ j, a j ∣ q) ∧ (∀ c, b c ∣ q) ∧ 0 < q :=
    ⟨_, fun j => (dvd_prod_of_mem a (mem_univ j)).mul_right _,
      fun c => (dvd_prod_of_mem b (mem_univ c)).mul_left _,
      Nat.mul_pos (prod_pos fun j _ => ha0 j) (prod_pos fun c _ => aux_sym_989 c)⟩
  set B : ℝ := ∑ o, ∑ c, ∑ z, |(aux_decl_365 L R₀ c o z : ℝ)|
  have hB0 : 0 ≤ B := by positivity
  refine ⟨q + B, le_add_of_le_of_nonneg (by exact_mod_cast aux_sym_2439) hB0, fun k τ hτ =>
    ⟨fun P => ∑ ν : Fin k → Option (Fin J),
      if ∑ i, (ν i).elim 0 p = (P : ℕ) then aux_decl_435 L R₀ τ ν else 0,
    fun P i => ((J + 1) ^ k) ^ ![1, 1, 1, 0] i * 2 ^ (![min (P : ℕ) (u * τ 0),
      min (P : ℕ) (u * τ 0), u * τ 0 - P, u * τ 0 - P] i + u * (k - τ 0) * ![1, 1, 2, 0] i),
    ?_, fun P => ⟨fun i => by positivity,
      ⟨q ^ k, pow_pos aux_sym_2439 k, by push_cast; gcongr; linarith, ?_⟩, ?_, log_sum_le_lem_75 aux_sym_5952 hτ P⟩⟩⟩
  · rw [sum_eq_lem_575 hR₀ τ, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    rw [Fintype.sum_eq_single ⟨∑ i, (ν i).elim 0 p, (sum_le_card_nsmul _ _ u
      fun i _ => by cases ν i <;> simp [hpu]).trans_lt (by simp [mul_comm])⟩ fun P hP =>
      ite_eq_right_iff.2 fun h => (hP (Fin.ext h.symm)).elim]
    simp
  · push_cast
    simpa only [eq_of_option_lem_83, smul_sum, smul_ite, smul_zero] using option_sum_eq_of_card_lem (k := k)
      (L := (q : ℚ) • L) (R := (q : ℚ) • R₀) (Fintype.card_fin _)
      (fun c => (aux_lem_14557 (hqb c) (L c)).aux_decl_440 (hb c)) hpu
      (fun j => (aux_lem_14557 (hqa j) (R₀ j)).trans (h_step_20675 j)) τ P
  · refine (sum_le_sum fun z _ => ?_).trans (sum_comm.trans_le ((option_sum_le_lem_2 τ).trans
      (pow_le_pow_left₀ hB0 (by linarith) k)))
    simp only [Finset.sum_apply, Rat.cast_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun ν _ => by split_ifs <;> simp)

theorem card_lem_55 {g : ℕ} {Q Λ : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] [Fintype Λ]
    [DecidableEq Λ] (R : AuxNs2966 g → (aux_sym_7379 → Q) → ℚ) (sz : AuxNs2966 g → Fin 4 → ℕ) (aux_sym_2965 : ∀ s i, 0 < sz s i)
    {H : ℝ} (hR : ∀ s, AuxNs3608 H (R s) (aux_decl_662 auxDef_8380 fun i => Fin (sz s i))) (π : AuxNs4045 g → Λ)
    (hm : aux_sym_340 g → Λ) :
    AuxNs3608 (H ^ g ^ 2) (push hm (aux_decl_423 R))
      (aux_decl_662 (E := AuxNs2966 g × Fin 4 ⊕ aux_sym_340 g)
        (Sum.elim (fun w b => π (auxDef_7949 w.1 (auxDef_8380 w.2 b))) fun e b => cond b (hm e) (π (auxDef_172 e)))
        fun w => Fin (Sum.elim (fun w => sz w.1 w.2) (fun _ => Fintype.card Q) w)) := by
  choose q aux_sym_2439 h_step_370 hq using hR
  refine ⟨∏ s, q s, prod_pos fun s _ => aux_sym_2439 s, ?_, ?_⟩ <;> push_cast
  · exact (prod_le_prod₀ (fun s _ => by positivity) fun s _ => h_step_370 s).trans_eq (by simp)
  · have hz := card_lem_133 auxDef_8380 (fun s => (q s : ℚ) • R s) sz aux_sym_2965 hq π hm
    simp only [prod_eq_lem_70] at hz
    exact hz

end AuxNs1051

end aux_sym_4249
