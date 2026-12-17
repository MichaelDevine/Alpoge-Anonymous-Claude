import Proofs.General.AuxLemmas1346
import Proofs.General.AuxLemmas17
import Proofs.General.AuxLemmas1347

namespace aux_sym_5167.AuxNs1710
def auxDef_5953 (m : ℕ) : ℕ := (100 * m ^ 3) ^ 12
def auxDef_7099 (c n E k : ℕ) : ℕ := (k + 1) * AuxNs6095.logDef_136 c n E ^ 2
def auxDef_5895 (a s n k : ℕ) : ℕ :=
  auxDef_7099 ((2 * s + 3) * a) n (AuxNs6095.auxDef_9770 s k) (aux_sym_6479.auxDef_11267 a s n k)
def auxDef_5098 (a s n k : ℕ) : ℕ := (auxDef_5953 (auxDef_5895 a s n k) + 1) * aux_sym_6479.auxDef_11267 a s n k
end aux_sym_5167.AuxNs1710

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.AuxNs1710
open AuxNs6095

section
open aux_sym_4249 aux_sym_4249.AuxNs1028 E E.AuxNs6720

theorem aux_lem_15614 (T : AuxNs4834) (aux_sym_5190 : T.V → ℝ) (s : AuxNs4096.AuxStruct286) (m : ℕ) (J : ℝ) (hyp : AuxNs3967.AuxNs327 T s m)
    (hl : ∀ r ∈ T.rules, 0 ≤ aux_sym_5190 r.z ∧ aux_sym_5190 r.z ≤ T.k) (aux_sym_5952 : auxDef_3990 T.n m ≤ J) :
    zmodPrimeDef_6 T aux_sym_5190 s m (auxDef_5953 m) J :=
  aux_lem_10227 aux_lem_24531 (aux_lem_7558 @aux_lem_11345) hyp hl aux_sym_5952 le_rfl
end

section
open aux_sym_4249 aux_sym_4249.AuxNs1028 E

theorem of_card_lem_37 (T : AuxNs4834) (aux_sym_5190 : T.V → ℝ) (c E : ℕ) (wf : T.AuxNs406) (hτ : ∀ l, T.τ l ≤ 1)
    (hc : Fintype.card T.ι ≤ c) (hE : 4 ≤ E) (sp : auxDef_7664 T aux_sym_5190 (1 / E)) :
    primeDef_20 T aux_sym_5190 (1 / E) (auxDef_3990 T.n (auxDef_7099 c T.n E T.k)) (auxDef_5953 (auxDef_7099 c T.n E T.k)) := by
  intro J aux_sym_5952 M hM h_step_19980
  obtain ⟨s, aux_sym_10768, h_step_6009, aux_sym_1581, sF, aux_sym_8186⟩ := aux_sym_5357 T.dep T.n c E wf.ne wf.dep hc hE
  have aux_sym_4995 : 4 ≤ logDef_136 c T.n E := by
    have pos : 0 < logDef_136 c T.n E := Nat.pos_of_ne_zero fun h => by
      rw [h, Nat.cast_zero, zero_mul] at sF
      exact absurd sF (by norm_num)
    exact Nat.le_of_dvd pos ((Dvd.intro _ rfl).mul_right _)
  unfold auxDef_7099 at aux_sym_5952 ⊢
  generalize logDef_136 c T.n E = F at *
  have aux_sym_6929 : (4 : ℝ) ≤ E := by exact_mod_cast hE
  have he : (0 : ℝ) ≤ 1 / E := by positivity
  have aux_sym_7719 : (1 : ℝ) / E ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) aux_sym_6929
  generalize (1 : ℝ) / E = e at *
  have aux_sym_5270 : (0 : ℝ) < T.k := Nat.cast_pos.2 wf.card.2.2
  have h_step_38146 : (4 : ℝ) ≤ F := by exact_mod_cast aux_sym_4995
  have hm : (((T.k + 1) * F ^ 2 : ℕ) : ℝ) = (T.k + 1) * F * F := by push_cast; ring
  have h_step_28570 : 4 * ((T.k : ℝ) + 1) ≤ (T.k + 1) * F := by nlinarith
  have AuxStruct153 : (F : ℝ) ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have km : (T.k : ℝ) + 1 ≤ ((T.k + 1) * F ^ 2 : ℕ) := by rw [hm]; nlinarith
  have aux_sym_9461 : 0 ≤ J := (Nat.cast_nonneg _).trans aux_sym_5952
  obtain ⟨q, hq, h_step_44009, aux_sym_5010, hy⟩ :=
    aux_lem_15614 (auxDef_6030 e T) (fun v => (1 - e) * aux_sym_5190 v - e) s ((T.k + 1) * F ^ 2) J
    ⟨aux_lem_33377 wf he aux_sym_7719 sp, hτ, Nat.cast_le.1 ((le_add_of_nonneg_right zero_le_one).trans km), aux_sym_10768.trans AuxStruct153, h_step_6009, aux_sym_1581,
      sF.trans (mul_le_mul_of_nonneg_right AuxStruct153 s.aux_sym_2120.le)⟩
    (fun r' hr' => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hr'
      exact aux_le_lem_252 he aux_sym_7719 (sp r hr).1 (sp r hr).2.1)
    aux_sym_5952 M hM (h_step_19980.trans (mul_le_mul_of_nonneg_right (by linarith) aux_sym_9461))
  refine ⟨q, hq, h_step_44009, aux_sym_5010, fun y a hV => ?_⟩
  obtain ⟨p, hp, hp0, W, ζ, σ, X, h_step_41104, ex, un, h_step_28114, h_step_43158, rules⟩ := hy y a (aux_lem_14030 hV)
  have σ1 : 1 ≤ σ := by linarith
  have aux_sym_3759 := s.aux_sym_2120
  have low : ((T.k : ℝ) + 1) * F ≤ s.N * σ :=
    calc ((T.k : ℝ) + 1) * F ≤ (T.k + 1) * F * (F * s.N) := le_mul_of_one_le_right (by positivity) sF
      _ = s.N * ((T.k + 1) * F * F) := by ring
      _ ≤ s.N * σ := mul_le_mul_of_nonneg_left (hm ▸ h_step_28114) aux_sym_3759.le
  have high : s.N * σ ≤ σ := mul_le_of_le_one_left (by linarith) aux_sym_1581
  refine ⟨p, hp, (1 - e) * (s.N * σ), h_step_41104, ?_, by nlinarith, ?_, fun y' hy' => ?_⟩
  · exact_mod_cast (km.trans h_step_28114).trans ((le_self_pow₀ σ1 (by norm_num)).trans h_step_43158)
  · exact (pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) (by nlinarith) 3).trans h_step_43158
  · have law := aux_sym_8186 p W ζ σ X y' T.k wf.card.2.2 ex un h_step_28114 h_step_43158
    refine ⟨_, law, aux_lem_4107 he aux_sym_7719 (by linarith) ?_ law.nonneg (rules y' hy')⟩
    rw [hm, mul_one_div, mul_one_div, div_le_div_iff₀ (by positivity) aux_sym_5270, ← mul_assoc, mul_comm (F : ℝ)]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
end

end aux_sym_5167.AuxNs1710
