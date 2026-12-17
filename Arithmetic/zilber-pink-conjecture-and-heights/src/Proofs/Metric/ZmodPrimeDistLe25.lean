module
public import Proofs.ZMod.ZmodPrimeNnreal43
public import Proofs.Measure.MeasureZmodDistLe78
public import Proofs.Metric.ZmodDistLogLe16

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256

theorem AuxNs5480.dist_le_lem_249 {p n H N' H' : ℕ} [Fact p.Prime] (hH : 2 ≤ H) (hN : 2 ≤ N') (hHp : H ≤ p) {v : ℤ}
    (aux_sym_6589 : |v| ≤ H') (hv' : |v + p - H| ≤ 2 * H') (h_step_47210 : H' ≤ H) (hQ : p ^ (n + 1) ≤ H * N')
    {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} (h_step_53101 : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997)) {τ : ℝ} (h_step_13602 : 0 ≤ τ) (hτ₁ : τ ≤ 1)
    (L : AuxNs5480 p n H N' v h_step_36706 h_step_26997 τ) {K : Type} [Field K] (W : AuxStruct53 K) :
    dist (aux_sym_9505 W (auxDef_13368 H N' v)) (aux_sym_9505 W (aux_sym_352 L.E₁ L.R)) ≤ 2 * aux_sym_406 τ (2 * Real.log (H * N') + 2) ∧
      dist (aux_sym_9505 W (auxDef_13368 H N' (v + p)))
        (aux_sym_9505 W (aux_sym_352 (fun o => L.E₁ o + (p : ZMod (p ^ (n + 1))) * L.E₂ o) L.R')) ≤
          2 * aux_sym_406 τ (2 * Real.log (H * N') + 2) ∧
      dist (aux_sym_9505 W (aux_sym_9859 (finsetDef_12 H N'))) (aux_sym_9505 W fun o => (L.E₁ o, h_step_26997 o, L.R o, L.R' o)) ≤
        2 * aux_sym_406 τ (2 * Real.log (H * N') + 2) := by
  have h_step_53502 : (H' : ℤ) ≤ H := by exact_mod_cast h_step_47210
  have h_step_8519 : (0 : ℤ) ≤ H := by positivity
  have aux_sym_2871 : (0 : ℤ) ≤ H' := by positivity
  have hc : p ^ (n + 1) * auxDef_13054 p n H N' ≤ H * N' := Nat.mul_div_le (H * N') (p ^ (n + 1))
  have hv1 : |v| ≤ 3 * (H : ℤ) := by linarith
  have aux_sym_3543 : |v + (p : ℤ)| ≤ 3 * (H : ℤ) := by
    obtain ⟨a, b⟩ := abs_le.mp hv'
    rw [abs_le]
    constructor <;> linarith
  refine ⟨?_, ?_, ?_⟩
  · exact dist_log_le_of_zmod_lem_15 W hH hN (aux_lem_5531 H N' v) (finset_mem_lem_13 hH hN hv1) (E := L.E₁) (R := L.R)
      (AuxNs325.aux_sym_9630 L.aux_sym_4795.1 (AuxNs325.aux_lem_10750 ()) fun t _ => (t.1, t.2.2.1)) hc h_step_13602 L.dec
  · exact dist_log_le_of_zmod_lem_15 W hH hN (aux_lem_5531 H N' (v + p)) (finset_mem_lem_13 hH hN aux_sym_3543)
      (E := fun o => L.E₁ o + (p : ZMod (p ^ (n + 1))) * L.E₂ o) (R := L.R')
      (AuxNs325.aux_sym_9630 L.aux_sym_4795.1 (AuxNs325.aux_lem_10750 ()) fun t _ => (t.1 + (p : ZMod (p ^ (n + 1))) * t.2.1, t.2.2.2)) hc h_step_13602
      L.aux_sym_10547
  · obtain ⟨f, g, hf, hg⟩ := L.top
    have hT : Loc (aux_sym_9859 (finsetDef_12 H N')) := ⟨finsetDef_12 H N', by
      intro x y h
      exact funext fun m => h m m.2⟩
    have hX : Loc fun o => (L.E₁ o, h_step_26997 o, L.R o, L.R' o) :=
      AuxNs325.aux_sym_9630 L.aux_sym_4795.1 h_step_53101.1 fun t e => (t.1, e.2, t.2.2.1, t.2.2.2)
    have hM : 1 ≤ H * N' := by nlinarith
    have aux_sym_5417 : ∀ k : ℕ, k ≤ 3 * (H * N') * (H * N') → Real.log k ≤ 2 * Real.log (H * N') + 2 := by
      intro k hk
      have := log_le_lem_392 hM hk
      push_cast at this
      exact this
    refine dist_le_of_log_finset_lem_2 W hT hX f g Finset.univ Finset.univ (fun _ => Finset.mem_univ _)
      (fun _ => Finset.mem_univ _) h_step_13602 hf hg (aux_sym_5417 _ ?_) (aux_sym_5417 _ ?_)
    · rw [Finset.card_univ, card_eq_lem_91 hH hN]
      calc H * (N' * N') = (H * N') * N' := by ring
        _ ≤ (H * N') * (H * N') := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left N' (by omega))
        _ ≤ 3 * (H * N') * (H * N') := (by rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num))
    · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, ZMod.card, ZMod.card,
        Fintype.card_fin]
      have hpn : p ^ n ≤ p ^ (n + 1) := Nat.pow_le_pow_right (Nat.pos_of_ne_zero (NeZero.ne p)) (Nat.le_succ n)
      have h1 : p ^ n * auxDef_13054 p n H N' ≤ H * N' := (Nat.mul_le_mul_right _ hpn).trans hc
      have h2 := Nat.mul_le_mul hc h1
      calc p ^ (n + 1) * (p ^ n * (auxDef_13054 p n H N' * auxDef_13054 p n H N'))
          = (p ^ (n + 1) * auxDef_13054 p n H N') * (p ^ n * auxDef_13054 p n H N') := by ring
        _ ≤ (H * N') * (H * N') := h2
        _ ≤ 3 * (H * N') * (H * N') := (by rw [mul_assoc 3]; exact Nat.le_mul_of_pos_left _ (by norm_num))

end aux_sym_9833
