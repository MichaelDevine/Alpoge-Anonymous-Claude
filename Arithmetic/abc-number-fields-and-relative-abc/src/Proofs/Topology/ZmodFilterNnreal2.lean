import Proofs.Topology.ZmodPrimeFilter15
import Proofs.Measure.MeasureEventuallyFilterLe42
import Proofs.Measure.MeasureMatrixDetLe

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020
open aux_sym_4249.aux_sym_1256.AuxNs284 (aux_sym_118 auxDef_7061 aux_lem_4366 aux_sym_2742)
open aux_sym_5167.aux_sym_2357 (AuxNs34)

theorem aux_lem_9426 : zmodDistLogDef_2 := by
  intro _ A d C s _ _ k z R Q hf hz hA h_step_6258 hQ hk hR aux_sym_5417 hD
  haveI : aux_sym_2357.aux_sym_5701 (2 : ℝ) := ⟨(by norm_num : (2 : ℝ) ≤ ((10 : ℕ) : ℝ)).trans
      (aux_sym_2357.aux_sym_5701.le (x := ((10 : ℕ) : ℝ)))⟩
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  have hdvd := aux_sym_2357.eventually_iff_lem_15.1 (aux_sym_2357.aux_lem_7048 h₀ 2) s h_step_6258
  obtain ⟨_, _, _, anti⟩ := aux_sym_2357.eventually_iff_lem_15.1 aux_sym_2357.eventually_lt_lem_7 s h_step_6258
  obtain ⟨ht, aux_sym_3877, h_step_17263⟩ := aux_sym_2357.eventually_iff_lem_15.1 aux_sym_2357.eventually_lem_13 s h_step_6258
  have hl : 2 ≤ s.lam := ht.trans aux_sym_3877
  have aux_sym_5734 : ((aux_sym_2742 z R hf hz).aux_sym_5734 : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (aux_sym_2742 z R hf hz).aux_sym_5734 = k * R := by simp [aux_sym_10033.AuxStruct29.aux_sym_5734, aux_sym_2742, auxDef_7061]
    rw [this, Nat.cast_mul]
    gcongr
  have h_step_23817 := aux_sym_2357.eventually_iff_lem_15.1 (aux_sym_2357.eventually_dist_le_lem_6 hA h₀ 5
      (aux_sym_2357.aux_sym_326 (by intro _ _; omega))) s h_step_6258
    (aux_sym_2742 z R hf hz) (aux_sym_5734.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (h_step_23817.aux_decl_400 (hdvd k Q hQ hk aux_sym_5417)).mono
        (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (h_step_17263.trans (this.trans p.2.1))
    have hc := AuxNs284.aux_injective_lem_112 (AlgebraicClosure (ZMod p.1)) p.1 hkp
    let D := auxDef_7061 (M := (A.res p.1).M) hc (fun v => A.auxDef_6224 p.1 (z v)) R
      fun v => aux_sym_279.aux_lem_9393 _ (hz v)
    have off : D.aux_sym_10349 ((Q : ℤ), (1 : ℤ)) := aux_lem_4366 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have e : D.aux_sym_347 ((Q : ℤ), (1 : ℤ)) = aux_sym_5944 p.1 (aux_sym_118 k) D.z Q := by
      rw [aux_eq_lem_16577 p.1 hc (A.res p.1).mass D (fun v => AuxNs284.aux_eq_lem_4456 _ v), ← D.aux_eq_lem_13012 off,
          Int.cast_one]
    have h₂ := dist_sum_le_lem_22 p.1 hc D.z x Q
    have h₃ : s.aux_sym_1530 5 ≤ 1 := by simpa [Sc.aux_sym_1530] using anti (Nat.zero_le 5)
    rw [e] at h₁
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((aux_sym_2742 z R hf hz).H : ℝ) * (aux_sym_2742 z R hf hz).aux_sym_5734 ≤
          s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
