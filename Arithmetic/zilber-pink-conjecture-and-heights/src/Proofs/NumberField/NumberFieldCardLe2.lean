module
public import Proofs.NumberField.NumberFieldZmodFinset
public import Proofs.NumberField.NumberFieldCardSum2

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace aux_sym_9833.Field
open aux_sym_4249 aux_sym_4249.aux_sym_1256

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace AuxNs6046
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : AuxNs6046 b c)

theorem aux_le_lem_1849 {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : aux_sym_1797 → (Fin (G.n + 1) → aux_sym_8728 D m), AuxNs2909 E ∧
      aux_sym_297 (fun ω => ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ zmodDef_268 b m (G.auxDef_4538 k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) := by
  have hB : (0 : ℝ) < G.B₀ := by exact_mod_cast G.aux_lt_lem_1205
  have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨E, hE, -⟩ := aux_lem_9289 (Fin (G.n + 1) → aux_sym_8728 D m) (AuxNs325.aux_lem_10750 ())
    refine ⟨E, hE, ?_⟩
    rw [AuxNs325.aux_eq_zero_lem_490 fun ω ⟨j, _, aux_sym_8036⟩ => aux_sym_8036 (funext fun i => isEmptyElim i)]
    positivity
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  by_cases h_step_9677 : m ≤ G.B₀
  · obtain ⟨F, hF, h_step_46593⟩ := NumberFieldCardNs.card_le_lem_269 G G.Z (NumberFieldCardNs.aux_lem_27480 G) m h_step_9677 h_step_9677
    have aux_sym_8976 : ∀ j < k, G.auxDef_4538 k j = NumberFieldCardNs.aux_sym_2394 G G.Z j := fun j hj => by
      unfold auxDef_4538 NumberFieldCardNs.aux_sym_2394
      rw [ite_eq_left hj, ite_eq_left (lt_of_lt_of_le hj hk)]
    have htop : k < G.n → G.auxDef_4538 k G.n = NumberFieldCardNs.aux_sym_2394 G G.Z G.n := fun aux_sym_11025 => by
      unfold auxDef_4538 NumberFieldCardNs.aux_sym_2394
      rw [ite_eq_right (by omega), ite_eq_right (lt_irrefl _)]
      funext ω
      simp [aux_sym_7269, auxDef_10203]
    have hchain : ∀ j, k < j → j < G.n →
        aux_sym_297 (fun ω => G.auxDef_4538 k j ω ≠ NumberFieldCardNs.aux_sym_2394 G G.Z j ω +
          (fun _ => ((G.s : ℕ) : 𝓞 L)) j * G.auxDef_4538 k (j + 1) ω) ≤ (Fintype.card D : ℝ) / G.u := by
      intro j hkj hjn
      have e1 : G.auxDef_4538 k j = G.aux_sym_7269 j := by unfold auxDef_4538; rw [ite_eq_right (by omega)]
      have e2 : G.auxDef_4538 k (j + 1) = G.aux_sym_7269 (j + 1) := by unfold auxDef_4538; rw [ite_eq_right (by omega)]
      have aux_sym_7858 : NumberFieldCardNs.aux_sym_2394 G G.Z j = fun ω => aux_sym_1850 b (G.X j ω) := by
        unfold NumberFieldCardNs.aux_sym_2394; rw [ite_eq_left hjn]
      rw [e1, e2, aux_sym_7858]
      exact G.aux_le_lem_6784 hjn
    obtain ⟨E, hE, h_step_42209⟩ := ZmodFinsetNs9.sum_le_lem_102 b G.n k (fun _ => ((G.s : ℕ) : 𝓞 L)) hk
      (NumberFieldCardNs.aux_sym_2394 G G.Z) (G.auxDef_4538 k) hF _ h_step_46593 (by positivity) aux_sym_8976 htop hchain
    refine ⟨E, hE, le_trans h_step_42209 ?_⟩
    rw [NumberFieldCardNs.sum_lt_lem_21]
    have hx : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.B₀ := by positivity
    have hy : (0 : ℝ) ≤ Fintype.card D / (G.u : ℝ) := by positivity
    have hn : (0 : ℝ) ≤ G.n := by positivity
    have e : (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u) =
        2 * ((G.n : ℝ) + 1) * (Fintype.card D * (m : ℝ) / G.B₀) + ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hn hx, mul_nonneg hn hy]
  · obtain ⟨E, hE, -⟩ := aux_lem_9289 (Fin (G.n + 1) → aux_sym_8728 D m) (AuxNs325.aux_lem_10750 ())
    refine ⟨E, hE, le_trans (AuxNs325.aux_sym_607 _) ?_⟩
    have h1 : (1 : ℝ) ≤ m / G.B₀ := by
      rw [le_div_iff₀ hB, one_mul]
      exact_mod_cast (not_le.mp h_step_9677).le
    have hn : (0 : ℝ) ≤ G.n := by positivity
    have h2 : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ + ((G.n : ℝ) + 1) / G.u := by
      have : (0 : ℝ) ≤ ((G.n : ℝ) + 1) / G.u := by positivity
      rw [mul_div_assoc]
      nlinarith
    exact le_trans h2 (le_mul_of_one_le_left (by linarith) hd)

theorem aux_le_lem_3146 {c₀ : ℤ} (hc : c₀ = 0 ∨ c₀ = 1) {k : ℕ} (hk : k ≤ G.n) (m : ℕ) [NeZero m] :
    ∃ E : aux_sym_1797 → (Fin (G.n + 1) → aux_sym_8728 D m), AuxNs2909 E ∧
      aux_sym_297 (fun ω => ∃ j : Fin (G.n + 1), (j : ℕ) ≠ k ∧ E ω j ≠ zmodDef_268 b m (G.auxDef_2327 c₀ k j ω)) ≤
        (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.aux_sym_447 + ((G.n : ℝ) + 1) / G.u) := by
  have hB : (0 : ℝ) < G.B₀ := by exact_mod_cast G.aux_lt_lem_1205
  have hQ : (0 : ℝ) < G.aux_sym_447 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne G.aux_sym_447)
  have hu0 : (0 : ℝ) < G.u := by exact_mod_cast pow_pos G.q₀.2.pos _
  rcases isEmpty_or_nonempty D with hD | hD
  · obtain ⟨E, hE, -⟩ := aux_lem_9289 (Fin (G.n + 1) → aux_sym_8728 D m) (AuxNs325.aux_lem_10750 ())
    refine ⟨E, hE, ?_⟩
    rw [AuxNs325.aux_eq_zero_lem_490 fun ω ⟨j, _, aux_sym_8036⟩ => aux_sym_8036 (funext fun i => isEmptyElim i)]
    positivity
  have hd : (1 : ℝ) ≤ Fintype.card D := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) ≤ G.n := by positivity
  by_cases hm : m ≤ G.B₀ ∧ m ≤ G.aux_sym_447
  · obtain ⟨F, hF, h_step_46593⟩ :=
      NumberFieldCardNs.card_le_lem_269 G G.R (NumberFieldCardNs.aux_lem_19088 G) m hm.1 hm.2
    have aux_sym_8976 : ∀ j < k, G.auxDef_2327 c₀ k j = NumberFieldCardNs.aux_sym_2394 G G.R j := fun j hj => by
      unfold auxDef_2327 NumberFieldCardNs.aux_sym_2394
      rw [ite_eq_left hj, ite_eq_left (lt_of_lt_of_le hj hk)]
    have htop : k < G.n → G.auxDef_2327 c₀ k G.n = NumberFieldCardNs.aux_sym_2394 G G.R G.n := fun aux_sym_11025 => by
      unfold auxDef_2327 NumberFieldCardNs.aux_sym_2394
      rw [ite_eq_right (by omega), ite_eq_left rfl, ite_eq_right (lt_irrefl _)]
    have hchain : ∀ j, k < j → j < G.n →
        aux_sym_297 (fun ω => G.auxDef_2327 c₀ k j ω ≠ NumberFieldCardNs.aux_sym_2394 G G.R j ω +
          (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) j * G.auxDef_2327 c₀ k (j + 1) ω) ≤
            1 / (G.u : ℝ) := by
      intro j hkj hjn
      have e1 : G.auxDef_2327 c₀ k j = G.small (G.aux_sym_6888 c₀) j := by
        unfold auxDef_2327; rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      have aux_sym_7858 : ∀ ω, NumberFieldCardNs.aux_sym_2394 G G.R j ω = aux_sym_1850 b (G.X j ω) := fun ω => by
        unfold NumberFieldCardNs.aux_sym_2394; rw [ite_eq_left hjn]
      have e2 : ∀ ω, (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) j * G.auxDef_2327 c₀ k (j + 1) ω =
          G.π j * G.small (G.aux_sym_6888 c₀) (j + 1) ω := fun ω => by
        by_cases hj1 : j + 1 = G.n
        · have hs : G.small (G.aux_sym_6888 c₀) (j + 1) = G.aux_sym_6888 c₀ := by
            unfold small
            rw [show G.n - (j + 1) = 0 by omega]
            rfl
          have hh : G.auxDef_2327 c₀ k (j + 1) = fun ω => aux_sym_1850 b (G.R ω) := by
            unfold auxDef_2327; rw [ite_eq_right (by omega), ite_eq_left hj1]
          simp only [ite_eq_left hj1, hs, hh, aux_sym_6888, mul_assoc]
        · have hh : G.auxDef_2327 c₀ k (j + 1) = G.small (G.aux_sym_6888 c₀) (j + 1) := by
            unfold auxDef_2327; rw [ite_eq_right (by omega), ite_eq_right hj1]
          simp only [ite_eq_right hj1, hh, mul_one]
      refine le_trans (le_of_eq (AuxNs325.aux_eq_lem_4678 fun ω => ?_)) (G.aux_le_lem_5651 hc hjn)
      rw [e1, aux_sym_7858 ω, e2 ω]
    obtain ⟨E, hE, h_step_42209⟩ := ZmodFinsetNs9.sum_le_lem_102 b G.n k
      (fun i => G.π i * (if i + 1 = G.n then (c₀ : 𝓞 L) else 1)) hk
      (NumberFieldCardNs.aux_sym_2394 G G.R) (G.auxDef_2327 c₀ k) hF _ h_step_46593 (by positivity) aux_sym_8976 htop hchain
    refine ⟨E, hE, le_trans h_step_42209 ?_⟩
    rw [NumberFieldCardNs.sum_lt_lem_21]
    have hx : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.B₀ := by positivity
    have hz : (0 : ℝ) ≤ Fintype.card D * (m : ℝ) / G.aux_sym_447 := by positivity
    have hy : (G.n : ℝ) * (1 / G.u) ≤ ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) :=
      mul_le_mul (by linarith) (div_le_div_of_nonneg_right hd hu0.le) (by positivity) (by positivity)
    have e : (Fintype.card D : ℝ) * (2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.aux_sym_447 + ((G.n : ℝ) + 1) / G.u) =
        2 * ((G.n : ℝ) + 1) * (Fintype.card D * (m : ℝ) / G.B₀) + 2 * (Fintype.card D * (m : ℝ) / G.aux_sym_447) +
          ((G.n : ℝ) + 1) * (Fintype.card D / (G.u : ℝ)) := by
      ring
    rw [e]
    nlinarith [mul_nonneg hn hx]
  · obtain ⟨E, hE, -⟩ := aux_lem_9289 (Fin (G.n + 1) → aux_sym_8728 D m) (AuxNs325.aux_lem_10750 ())
    refine ⟨E, hE, le_trans (AuxNs325.aux_sym_607 _) ?_⟩
    have h0 : (0 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ := by positivity
    have h_step_51736 : (0 : ℝ) ≤ 2 * m / G.aux_sym_447 := by positivity
    have h_step_41587 : (0 : ℝ) ≤ ((G.n : ℝ) + 1) / G.u := by positivity
    have h2 : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ + 2 * m / G.aux_sym_447 + ((G.n : ℝ) + 1) / G.u := by
      rcases not_and_or.mp hm with h | h
      · have h1 : (1 : ℝ) ≤ m / G.B₀ := by
          rw [le_div_iff₀ hB, one_mul]
          exact_mod_cast (not_le.mp h).le
        have : (1 : ℝ) ≤ 2 * ((G.n : ℝ) + 1) * m / G.B₀ := by
          rw [mul_div_assoc]
          nlinarith
        linarith
      · have h1 : (1 : ℝ) ≤ m / G.aux_sym_447 := by
          rw [le_div_iff₀ hQ, one_mul]
          exact_mod_cast (not_le.mp h).le
        have : (1 : ℝ) ≤ 2 * m / G.aux_sym_447 := by
          rw [mul_div_assoc]
          linarith
        linarith
    exact le_trans h2 (le_mul_of_one_le_left (by linarith) hd)

end AuxNs6046
end aux_sym_9833.Field
