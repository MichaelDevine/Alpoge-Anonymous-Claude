import Proofs.Topology.ZmodPrimeFilter10

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.E.AuxNs6720
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

namespace AuxNs5684

theorem sum_eq_lem_825 (k : ℕ) : ∑ v : Fin (k + 2), (aux_sym_182 v : ℝ) = 2 + k / 2 := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp [aux_sym_182, Fin.val_succ]
  ring

end AuxNs5684

theorem aux_lem_25727 : AuxNs5684 := by
  intro K A d C n j s _ _ _ 𝒮 ε₁ ε₂ D₁ D₂ U hA hs hj h_step_41229 h_step_1551
  have ok := hs.ok
  obtain ⟨C', rfl, aux_sym_903⟩ := aux_sym_5167.aux_sym_2357.eventually_dist_le_lem_9 (C₀ := 10) hA le_rfl 1 (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))
  have aux_sym_903 := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_903 s ok
  have hw := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.eventually_lem_24 s ok
  have h_step_21241 := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 (aux_sym_5167.aux_sym_2357.aux_lem_28924 8 1 (aux_sym_5167.aux_sym_2357.aux_le_lem_720 (by norm_num))
    (aux_sym_5167.aux_sym_2357.aux_sym_326 (by intro _ _; omega))) s ok
  obtain ⟨ht, aux_sym_3877, h_step_17263⟩ := aux_sym_5167.aux_sym_2357.eventually_iff_lem_15.1 aux_sym_5167.aux_sym_2357.eventually_lem_13 s ok
  rw [pow_one] at h_step_21241
  have hlo : 0 ≤ lo (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam := by linarith [hw.aux_sym_4805]
  have e : (aux_sym_2232 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam : ℝ) = lo (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam := Real.coe_toNNReal _ hlo
  have aux_sym_5952 : 1 ≤ s.J := by linarith
  obtain ⟨w, hw₀, -, h_step_23599⟩ := aux_sym_903 U.y₁ U.y₂ _ _ _ _ U.fld_677 U.fld_1268 (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)
  set c := aux_sym_2232 (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam
  have hz := hw₀.smul hA c
  set R := ⌈(c : ℝ) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s + 1 + (aux_sym_5167.aux_sym_2357.aux_decl_268 s + 1) + 1) + 2⌉₊
  have round : ∀ v : Fin (aux_sym_1709 (aux_sym_5167.aux_sym_2357.aux_decl_268 s) + 2), ∃ u, A.AuxNs1526 u ∧ auxDef_4865 u 1 R ∧
      d.D u ≤ aux_sym_182 v * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) ∧ dist u (aux_sym_182 v • c • w) ≤ 2 ∧ |u.aux_sym_181| ≤ 2 := by
    intro v
    have aux_sym_6589 : (aux_sym_182 v : ℝ) ≤ 1 := by unfold aux_sym_182; split_ifs <;> norm_num
    obtain ⟨u, fin, aux_sym_5647, hD, aux_sym_3679, mean⟩ := (hz.smul hA (aux_sym_182 v)).aux_decl_82 hA one_pos
      (R' := R) (by
        refine le_trans ?_ (Nat.le_ceil _)
        have : 0 ≤ (c : ℝ) * (aux_sym_5167.aux_sym_2357.aux_decl_268 s + 1 + (aux_sym_5167.aux_sym_2357.aux_decl_268 s + 1) + 1) := by positivity
        nlinarith [(aux_sym_182 v).2])
    exact ⟨u, fin, aux_sym_5647, hD, by simpa using aux_sym_3679, by simpa using mean⟩
  choose u fin aux_sym_5647 hD aux_sym_3679 mean using round
  have h_step_47938 : ∀ v, (aux_sym_182 v • U.g v • c • w).aux_sym_181 = 0 := fun v => by
    rw [aux_sym_6440.aux_sym_1080, (aux_eq_lem_2011 _ _).2, hz.mean, mul_zero]
  have h_step_42453 : ∀ v, dist (U.g v • u v) (aux_sym_182 v • U.g v • c • w) ≤ 2 := fun v => by
    rw [← smul_comm (U.g v) (aux_sym_182 v), _root_.dist_smul]
    exact aux_sym_3679 v
  refine ⟨fun v => U.g v • c • w, fun v => U.g v • u v, R, aux_sym_2804 (c • w), ?_, fun v => ⟨(fin v).aux_sym_192 _,
    aux_iff_lem_984.1 ((aux_lem_28232 (U.g v)).2 (aux_sym_5647 v)), by rw [(aux_eq_lem_2011 _ _).2]; exact mean v, by rw [aux_sym_2804, aux_sym_2804, ← _root_.dist_smul (U.g v) (c • w) 0, aux_sym_9332], h_step_42453 v,
    (dist_le_lem_184 (aux_eq_lem_4943 A) _ (h_step_47938 v)).1.trans (h_step_42453 v)⟩, ?_, ?_⟩
  · have hc : (c : ℝ) ≤ s.lam := e ▸ hw.lo_le
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans ?_
    nlinarith
  · calc ∑ v, d.D (U.g v • u v) = ∑ v, d.D (u v) := Finset.sum_congr rfl fun v _ => d.aux_eq_lem_5493 _ (fin v)
      _ ≤ ∑ v, (aux_sym_182 v : ℝ) * (c * (D₁ + D₂ + s.lam ^ (3 * 1 + 2))) := Finset.sum_le_sum fun v _ => hD v
      _ = _ := by
        rw [← Finset.sum_mul, AuxNs5684.sum_eq_lem_825, e, aux_sym_134]
        push_cast
        ring
  · have hti : lo (aux_sym_5167.aux_sym_2357.aux_sym_36 s) s.lam * s.aux_sym_1530 1 ≤ 1 := by
      rw [Sc.aux_sym_1530, pow_one, ← div_eq_mul_inv, div_le_one (by linarith)]
      exact hw.lo_le
    refine ((U.aux_sym_1834.aux_decl_400 U.lift₂).aux_decl_400 h_step_23599).mono le_rfl fun p ⟨⟨h₁, h₂⟩, h₃⟩ v => ?_
    rw [aux_eq_lem_8263]
    refine AuxNs284.dist_le_of_zmod_lem (𝒮 p) hj ⟨zero_le_one, le_rfl⟩ U.aux_sym_575 U.aux_sym_5191 (fun E E' hE h_step_42058 => ?_) _ (U.hat p v).1
      (U.hat p v).2
    rw [AuxNs284.aux_sym_5829, AuxNs2966.eq_of_nnreal_lem_250, AuxNs2966.aux_eq_lem_1073, aux_sym_279.eq_of_nnreal_lem_449, aux_sym_10020.dist_eq_of_nnreal_lem, e]
    have h₄ := (dist_triangle _ _ _).trans (add_le_add h₃ (dist_lem_19 _ _ ((𝒮 p).aux_decl_62 ((𝒮 p).T.aux_sym_10526 j 1 E))
      ((𝒮 p).aux_decl_62 ((𝒮 p).T.G j E'))))
    nlinarith [mul_le_mul_of_nonneg_left h₄ hlo, h₁ E hE, h₂ E' h_step_42058]

end aux_sym_5167.E.AuxNs6720
