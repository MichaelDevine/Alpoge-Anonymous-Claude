import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly30
import Proofs.Valuation.ValuationDerivationMvpolyMem

set_option autoImplicit false
namespace AuxNs2186.AuxNs2683
open MvPolynomial Set Submodule
theorem aux_sym_240 (aux_sym_3549 : aux_sym_4033.aux_sym_7037.computableDef_20) (aux_sym_8551 : aux_sym_9017.auxDef_13503) (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_4886 : AuxNs2186.auxDef_14138) (jac : AuxNs2186.auxDef_6107) (aux_sym_4293 : AuxNs2186.AuxNs539) : AuxNs2186.auxDef_4593 := by
  obtain ⟨a, aux_sym_741, ha⟩ := aux_sym_4293
  obtain ⟨c', cc, hc⟩ := aux_sym_4886
  have c1 : Computable fun s : ℕ => 2 * s + 1 := Computable.succ.comp ((aux_sym_3549 _ id).2 (Computable.const 2) Computable.id).2.1
  have c2 : Computable fun s : ℕ => a s * (2 * s + 1) := ((aux_sym_3549 _ _).2 aux_sym_741 c1).2.1
  have aux_sym_10146 : Computable fun s : ℕ => (s * (2 * s + 1)) ^ s := ((aux_sym_3549 _ id).2 ((aux_sym_3549 id _).2 Computable.id c1).2.1 Computable.id).2.2.1
  have aux_sym_10046 : Computable fun s : ℕ => c' (s + a s * (2 * s + 1)) := cc.comp ((aux_sym_3549 id _).2 Computable.id c2).1
  refine ⟨_, ((aux_sym_3549 _ _).2 aux_sym_10146 ((aux_sym_3549 _ _).2 aux_sym_10046 ((aux_sym_3549 _ _).2 aux_sym_10146 c2).2.1).1).1, fun s => ?_⟩
  intro k K _ _ _ _ fg σ _ _ z D aux_sym_4243 ac _ M aux_sym_7035 x l u x1 top aux_sym_10448 rel aux_sym_2231 aux_sym_8261 m aux_sym_2765 c cs
  obtain ⟨b, aux_sym_7898⟩ := id x1
  have tg := (aux_sym_10448 b).2
  simp only [aux_sym_7898, div_one] at tg
  obtain ⟨J, -, -, -, tb⟩ := jac k K fg σ z D aux_sym_4243 (Fin M) x top ac tg ⊤ (fun _ => ValuationSubring.mem_top _) fun _ => ValuationSubring.mem_top _
  have lt : Fintype.card σ < Fintype.card (Fin M) := Fintype.card_lt_of_injective_of_notMem J tb.1.injective.of_comp (b := b) fun ⟨i, q⟩ =>
    tb.1.transcendental i (by rw [Function.comp_apply, q, aux_sym_7898]; exact isAlgebraic_one)
  have aux_sym_9148 := lt.trans_eq (Fintype.card_fin M)
  obtain ⟨g, aux_sym_6713, hg⟩ := aux_sym_8261 (l - m) (Nat.sub_pos_of_lt aux_sym_2765)
  have e0 := mul_ne_zero (pow_ne_zero (2 * s) aux_sym_2231.2.1) aux_sym_6713
  have mem : ∀ h ∈ aux_sym_9017.submoduleIInfDef_3 D m fun O => aux_sym_9017.ht x O ^ c, u ^ (2 * s) * g * h ∈ aux_sym_9017.aux_sym_4644 D (l * (2 * s + 1)) := fun h q => aux_sym_9261 aux_sym_2231.2.2.1 aux_sym_2765 cs hg (aux_sym_9017.aux_iff_lem_279.1 q)
  generalize (aux_sym_9017.submoduleIInfDef_3 D m fun O => aux_sym_9017.ht x O ^ c) = V at mem ⊢
  obtain ⟨_, rk⟩ := aux_sym_10976 (aux_sym_8551 k K fg σ z D aux_sym_4243 _).1 e0 mem
  replace rk := (rk.trans (aux_sym_2231.2.2.2 _ (Nat.succ_pos _))).trans (aux_sym_373 (aux_sym_9148.le.trans aux_sym_7035)).2
  have mu := aux_mem_lem_4 (aux_sym_9017.AuxNs3425.aux_sym_308.1 aux_sym_2231.2.2.1 none) (2 * s + 1)
  rw [mul_comm (2 * s + 1), Option.elim_none, mul_one] at mu
  have h := ha s k K fg σ z D aux_sym_4243 (aux_sym_9148.le.trans aux_sym_7035) (Fin M) x l u b J aux_sym_2231
  simp only [aux_sym_7898, div_one] at h
  obtain ⟨U, hU⟩ := aux_lem_21096 rk
  choose p p0 pd aux_sym_2167 using fun i => h tb.1 _ (Nat.succ_pos _) _ (mem (U i) (hU.le (subset_span (mem_range_self i)))) _ mu
  obtain ⟨D', h_step_34112, -⟩ := (aux_sym_7649 k K fg σ _ tb).1
  have hy : ∀ i, (x ∘ J) i ∈ span k (range x) := fun i => subset_span (mem_range_self _)
  obtain ⟨d, d0, hd⟩ := hc (s + a s * (2 * s + 1)) M (le_add_right aux_sym_7035) _ (Nat.le_add_left _ _) k K fg σ _ D' h_step_34112 x (range_comp_subset_range J x) top fun θ q =>
    (mvpoly_option_eq_zero_of_card_lem_2 rel tb hy lt.le q).imp fun P r => ⟨r.1, le_add_right r.2.1, r.2.2⟩
  rw [insert_eq_of_mem x1] at hd
  obtain ⟨U', hU'⟩ := aux_lem_21096 (le_add_right rk)
  refine ⟨(∏ i, aeval (x ∘ J) (p i)) * (d * (u ^ (2 * s) * g / u ^ (2 * s + 1))), mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ q => p0 i (tb.1 (q.trans (map_zero _).symm)))
    (mul_ne_zero d0 (div_ne_zero e0 (pow_ne_zero _ aux_sym_2231.2.1))), U', hU', fun i => ?_⟩
  have q : U' i ∈ span k (range U) := hU.ge (hU'.le (subset_span (mem_range_self i)))
  generalize U' i = w at q ⊢
  induction q using span_induction with
  | mem w q =>
    obtain ⟨i, rfl⟩ := q
    rw [mul_assoc]
    refine all (i := i) (subset_span x1) (fun i => aux_mem_lem_410 (subset_span x1) hy (pd i)) ?_
    rw [mul_assoc, mul_left_comm, div_mul_eq_mul_div]
    exact hd _ fun O o => of_card_lem_105 (aux_sym_9394 k K fg σ _ D' h_step_34112 O o).1 (range_comp_subset_range J x) aux_sym_9148 (aux_sym_2167 i O o.2)
  | zero => exact (mul_zero (_ : K)).symm ▸ zero_mem _
  | add w w' _ _ q q' => exact (mul_add (_ : K) w w').symm ▸ add_mem q q'
  | smul r w _ q => exact (mul_smul_comm r (_ : K) w).symm ▸ smul_mem _ r q
end AuxNs2186.AuxNs2683
