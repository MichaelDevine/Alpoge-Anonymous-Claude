import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119

set_option autoImplicit false
noncomputable section
namespace AuxNs2186.AuxNs4817.C
open IntermediateField Set Submodule AuxNs2186.C
open aux_sym_9017 (Box)
open Fintype (card)

theorem aux_sym_373 {n d m B t : ℕ} (aux_sym_9577 : 0 < B) (t0 : 0 < t) (h : d ≤ n) (h' : m ≤ (d + 3) * B) : 2 * (1 + (n + 1) * (2 * (t + (2 * t + 1) * m * d + 1) + 1)) ≤ 32 * (n + 3) ^ 3 * B * t := by
  obtain ⟨X, hX⟩ : ∃ X, X = (n + 3) * B * (n + 3) * t := ⟨_, rfl⟩
  have a : t ≤ X := hX ▸ Nat.le_mul_of_pos_left t (by positivity)
  have b : (2 * t + 1) * m * d ≤ 3 * X := (Nat.mul_le_mul (Nat.mul_le_mul (show 2 * t + 1 ≤ 3 * t by omega) (h'.trans (Nat.mul_le_mul_right B (Nat.add_le_add_right h 3))))
    (show d ≤ n + 3 by omega)).trans_eq (by rw [hX]; ring)
  have c : (n + 1) * (2 * (t + (2 * t + 1) * m * d + 1) + 1) ≤ (n + 3) * (11 * X) := Nat.mul_le_mul (by omega) (by omega)
  have e : 0 < (n + 3) * X := Nat.mul_pos (by omega) (by omega)
  rw [show 32 * (n + 3) ^ 3 * B * t = 32 * ((n + 3) * X) by rw [hX]; ring]
  rw [show (n + 3) * (11 * X) = 11 * ((n + 3) * X) by ring] at c
  omega

theorem aux_sym_62 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_1193 : aux_sym_9017.auxDef_3595) (aux_sym_10069 : AuxNs2186.C.auxDef_4962) (aux_sym_9460 : AuxNs2186.C.algHomDef_81) (fib : AuxNs2186.C.auxDef_11671) (aux_sym_5818 : AuxNs2186.C.auxDef_7142) (aux_sym_7325 : AuxNs2186.C.auxDef_8112) : AuxNs2186.C.aux_sym_605 := by
  intro k K M _ _ _ _ _ _ _ _ σ _ _ z D y E aux_sym_403 ty aux_sym_9634 _ μ l F _ _ _ _ aux_sym_8277 aux_sym_3824 m0 aux_sym_4494 lw d B t w N aux_sym_10862 aux_sym_7125 aux_sym_9054 aux_sym_9577 hp aux_sym_6643 wt aux_sym_3409
  have mul := fun c c' => ((aux_sym_10069 k K M σ z D y E aux_sym_403 ty aux_sym_9634 μ l aux_sym_4494 lw).1 c c').2
  replace aux_sym_9460 := fun (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] => aux_sym_9460 k K M σ z D y E aux_sym_403 ty aux_sym_9634 μ l F aux_sym_8277 aux_sym_3824 m0 aux_sym_4494 lw
  have mono : ∀ c c', c ≤ c' → AuxNs402 D μ y c ≤ AuxNs402 D μ y c' := fun c c' h => span_mono fun f ⟨a, p, q⟩ => ⟨a, p.trans h, q⟩
  have aux_sym_9569 : ∀ c j, AuxNs402 D μ y c ^ (j + 1) ≤ AuxNs402 D μ y ((j + 1) * c) := fun c j => by
    induction j with
    | zero => rw [zero_add, pow_one, one_mul]
    | succ j ih =>
      rw [pow_succ, add_one_mul (j + 1)]
      exact (mul_le_mul' ih le_rfl).trans (mul _ _)
  have up : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] (U U' : Submodule k M) N, U ≤ U' → Box k F (U : Set M) N → Box k F (U' : Set M) N :=
    fun F _ _ _ _ U U' N h b => ((aux_sym_1193 k F M U N).2 b).2.1 1 one_ne_zero _ fun u m => (one_mul u).symm ▸ h m
  have sc : ∀ (F : Type) [Field F] [Algebra k F] [Algebra F M] [IsScalarTower k F M] (c c' N N' j : ℕ), 0 < j → N' ≤ j * N → j * c ≤ c' → Box k F (AuxNs402 D μ y c : Set M) N →
      Box k F (AuxNs402 D μ y c' : Set M) N' := fun F _ _ _ _ c c' N N' j aux_sym_3336 h h' b => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero aux_sym_3336.ne'
    exact up F _ _ N' ((aux_sym_9569 c j).trans (mono _ _ h')) (((aux_sym_1193 k F M _ N).2 b).1 _ N' h)
  have t0 : 0 < t := Nat.pos_of_ne_zero fun e => by rw [e, zero_mul] at wt; omega
  obtain ⟨c1, c2⟩ := aux_sym_9460 F (2 * t) w aux_sym_6643 (sc F w _ N _ (2 * t) (by omega) (by rw [mul_assoc]; omega) le_rfl aux_sym_3409)
  rcases d with _ | d
  · have : Algebra.IsAlgebraic F M := trdeg_eq_zero_iff.1 (aux_sym_7125.trans Nat.cast_zero)
    obtain ⟨m, a, b⟩ := aux_sym_5818 k K M σ z D y E aux_sym_403 ty aux_sym_9634 μ _ m0 (c1 fun a => IntermediateField.mem_bot.1 (aux_sym_10862 a (this.isAlgebraic a)))
    exact ⟨m, a.trans (le_trans (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) 1)) (aux_sym_373 (d := 0) (m := 0) aux_sym_9577 t0 aux_sym_9054 (Nat.zero_le _))), b⟩
  obtain ⟨w₀, q, b, f, m, p0, p1, p2, aux_sym_838, aux_sym_2364⟩ := fib k K M σ z D y E aux_sym_403 ty aux_sym_9634 μ l F aux_sym_8277 aux_sym_3824 m0 aux_sym_4494 lw d B (hp d rfl) aux_sym_9054 aux_sym_7125
  obtain ⟨w', c2⟩ := c2 _ _ b f w₀ m p0 p2 aux_sym_2364
  obtain ⟨θ, aux_sym_517, c2⟩ := c2 ((d + 1) * (w' + 1))
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  have fg : aux_sym_9017.AuxNs15 F M := aux_sym_9634.fg.imp fun S h => adjoin_eq_top_of_adjoin_eq_top k h
  obtain ⟨D', aux_sym_9992, -⟩ := (aux_sym_7649 F M fg _ f aux_sym_838).1
  have aux_sym_8407 := aux_sym_7325 F M fg _ f D' aux_sym_9992 (w * (w' + 1)) _ θ aux_sym_517 (by rwa [Fintype.card_fin, mul_left_comm])
  have aux_sym_6691 := sc F w (t * (w' + 1) * w) N (w * (w' + 1)) (t * (w' + 1)) (by positivity) ((Nat.mul_le_mul_right _ wt).trans_eq (mul_right_comm _ _ _)) le_rfl aux_sym_3409
  have aux_sym_5404 := up M _ _ _ (mul _ _) (((aux_sym_1193 k F M _ _).2 aux_sym_6691).2.2 M _ aux_sym_8407)
  have e : w' ≤ w * (w' + 1) := (Nat.le_succ w').trans (Nat.le_mul_of_pos_left _ aux_sym_6643)
  obtain ⟨m', a, c⟩ := aux_sym_5818 k K M σ z D y E aux_sym_403 ty aux_sym_9634 μ _ m0 ((aux_sym_9460 M (2 * (t + (2 * t + 1) * m * (d + 1) + 1)) (w * (w' + 1)) (by positivity)
    (sc M _ _ _ _ 2 two_pos le_rfl ((Nat.mul_le_mul_left 2 (Nat.add_le_add_left (Nat.add_le_add_left e _) _)).trans_eq (by ring)) aux_sym_5404)).1 Function.surjective_id)
  exact ⟨m', a.trans (aux_sym_373 aux_sym_9577 t0 aux_sym_9054 p1), c⟩
end AuxNs2186.AuxNs4817.C
