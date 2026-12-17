module

public import Proofs.Measure.MeasurePolyZmod6
public import Proofs.Polynomial.PolyFinrankSubmodule10
public import Proofs.Polynomial.PolyAlgHomZmodEq2

@[expose] public section

open MeasureTheory Polynomial
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter.AuxNs1219

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs1905 aux_sym_10207.Filter aux_sym_10207.Filter.AuxNs857

theorem zmod_eq_of_prime_lem_5 {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) :
    auxDef_9977 p 1 X (fun _ => 1) (some 0) ∧ aux_sym_6382 (1 : (ZMod p)[X]) X = 1 := by
  have hl : aux_sym_6382 (1 : (ZMod p)[X]) X = 1 := AuxNs4557.aux_eq_lem_2445
  refine ⟨⟨isCoprime_one_left, hl.ge, fun v _ => ?_, ?_⟩, hl⟩
  · obtain ⟨h1, h2⟩ := AuxNs4557.eq_of_zmod_lem_382 (1 : (ZMod p)[X]) X _ (AuxNs4557.poly_eq_lem_135 _)
    refine ⟨h1, ?_⟩
    rw [h2, hl, AuxNs4557.poly_eq_lem_85]
  · rw [AuxNs4557.eq_of_zmod_lem_384, AuxNs4557.poly_eq_lem_135]

theorem zmod_sum_le_of_prime_lem {p : ℕ} [Fact p.Prime] (hp : 7 ≤ p) (e : Fin 3 → ℕ) (d : ℕ) (hsum : ∑ v, e v = 2 * d + 1)
    (h_step_16059 : ∀ v v', v ≠ v' → d < e v + e v') :
    ∃ (f g : (ZMod p)[X]) (e' : Fin 3 → ℕ) (t : AuxNs269), auxDef_9977 p f g e' t ∧ (∀ v, e' v ≤ e v) ∧
      ∑ v, e v + 2 * aux_sym_6382 f g + 1 ≤ 2 * ∑ v, e' v := by
  classical
  have h_step_22641 : ∑ x ∈ zmodFinsetDef_21 p, e (zmodDef_246 p x) = 2 * d + 1 := by
    rw [AuxNs4557.sum_eq_lem_872 (p := p) (fun v => e v)]; exact hsum
  have h_step_54780 : ∀ x ∈ zmodFinsetDef_21 p, ∀ y ∈ zmodFinsetDef_21 p, x ≠ y → d < e (zmodDef_246 p x) + e (zmodDef_246 p y) := by
    intro x hx y hy hxy
    refine h_step_16059 _ _ fun h => hxy ?_
    rw [← AuxNs4557.eq_of_zmod_lem_4 hx, ← AuxNs4557.eq_of_zmod_lem_4 hy, h]
  obtain ⟨f, g, hcop, h_step_40436, h_step_46440, c, hc, hN⟩ :=
    aux_sym_10207.AuxNs1905.aux_lem_52 (zmodFinsetDef_21 p) (AuxNs4557.card_eq_lem_147 (p := p)) (fun x => e (zmodDef_246 p x)) d h_step_22641 h_step_54780
  obtain ⟨e', aux_sym_7719⟩ : ∃ e' : Fin 3 → ℕ, ∀ v, e' v = e v - c (AuxNs269.aux_sym_205 p (aux_sym_115 v)) := ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht⟩ := AuxNs4557.aux_lem_17329 (p := p) (polyCoeffEvalDef_11 f g (AuxNs269.aux_sym_205 p (some 0)))
  refine ⟨f, g, e', t, ⟨hcop, h_step_40436, fun v aux_sym_6589 => ?_, ?_⟩, fun v => by rw [aux_sym_7719]; exact Nat.sub_le _ _, ?_⟩
  · rw [aux_sym_7719] at aux_sym_6589 ⊢
    have hlt : c (AuxNs269.aux_sym_205 p (aux_sym_115 v)) < e (zmodDef_246 p (AuxNs269.aux_sym_205 p (aux_sym_115 v))) := by
      rw [AuxNs4557.aux_eq_lem_1997 (p := p)]; omega
    obtain ⟨aux_sym_1515, h_step_26621⟩ := (hN _ (AuxNs4557.aux_mem_lem_2752 v)).2 hlt
    obtain ⟨h1, h2⟩ := AuxNs4557.eq_of_zmod_lem_382 f g _ aux_sym_1515
    refine ⟨h1, ?_⟩
    rw [h2]
    rw [AuxNs4557.aux_eq_lem_1997 (p := p)] at h_step_26621
    exact h_step_26621
  · rw [ht, AuxNs4557.eq_of_zmod_lem_384]
  · have h_step_7475 : ∑ x ∈ zmodFinsetDef_21 p, c x = ∑ v, c (AuxNs269.aux_sym_205 p (aux_sym_115 v)) := by
      rw [← AuxNs4557.sum_eq_lem_872 (p := p) (fun v => c (AuxNs269.aux_sym_205 p (aux_sym_115 v)))]
      exact Finset.sum_congr rfl fun x hx => by rw [AuxNs4557.eq_of_zmod_lem_4 hx]
    have key : ∑ v, e v ≤ ∑ v, e' v + ∑ v, c (AuxNs269.aux_sym_205 p (aux_sym_115 v)) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun v _ => by rw [aux_sym_7719]; omega
    rw [h_step_7475] at hc
    omega

end aux_sym_10207.Filter.AuxNs1219
