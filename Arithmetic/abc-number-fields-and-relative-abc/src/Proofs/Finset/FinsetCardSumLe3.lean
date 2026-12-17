module

public import Proofs.ZMod.ZmodFinsetCardDefs

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429.AuxNs1576
open Finset aux_sym_10366 Classical
open Fintype (card)
set_option linter.unusedSectionVars false
noncomputable section
attribute [local instance] Val.aux_sym_209
variable {J E H : Type} [Fintype J] [Fintype E] [Fintype H]

lemma aux_le_lem_1639 (S : J → Prop) (h i : ℕ) : h * aux_sym_5 (fun j => S j ∧ aux_sym_332 S j % h = i) ≤ aux_sym_5 S + h := by
  have count : #{j | S j ∧ aux_sym_332 S j % h = i} ≤ #(range (aux_sym_5 S / h + 1)) := by
    refine card_le_card_of_injOn (aux_sym_332 S · / h) (fun j hj => ?_) fun a ha b hb e => ?_
    · have hS : S j := (mem_filter.1 hj).2.1
      exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (aux_lt_lem_1161 hS).le))
    · obtain ⟨aux_sym_8460, aux_sym_5026⟩ := (mem_filter.1 ha).2
      obtain ⟨aux_sym_5898, aux_sym_8370⟩ := (mem_filter.1 hb).2
      exact aux_sym_2180 aux_sym_8460 aux_sym_5898 (Nat.ext_div_mod e (aux_sym_5026.trans aux_sym_8370.symm))
  rw [card_range, ← aux_eq_lem_13941] at count
  exact (Nat.mul_le_mul_left _ count).trans (Nat.add_le_add_right (Nat.mul_div_le ..) _)

lemma sum_eq_lem_135 (S : J → Prop) (b : J → H) : aux_sym_5 S = ∑ v, aux_sym_5 fun j => S j ∧ b j = v := by
  simp only [sum_eq_lem_83]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => by by_cases S j <;> simp [*]

lemma aux_eq_lem_1446 (p : J × Bool → Prop) : aux_sym_5 p = aux_sym_5 (fun j => p (j, true)) + aux_sym_5 fun j => p (j, false) := by
  simp only [sum_eq_lem_83, Fintype.sum_prod_type_right, Fintype.sum_bool]

private lemma card_le_lem_314 (a b : J → H) (u : H) (i : ℕ) :
    card H * aux_sym_5 (fun j => a j = u ∧ aux_sym_332 (fun i => a i = a j ∧ b i = b j) j % card H = i) ≤
      aux_sym_5 (a · = u) + card H * card H := by
  rw [sum_eq_lem_135 _ b, sum_eq_lem_135 (a · = u) b, mul_sum]
  calc _ ≤ ∑ v, (aux_sym_5 (fun j => a j = u ∧ b j = v) + card H) := by
        refine sum_le_sum fun v _ => (Nat.mul_le_mul_left _ (aux_lem_21254 ?_)).trans (aux_le_lem_1639 _ _ i)
        rintro j ⟨⟨rfl, h⟩, rfl⟩
        exact ⟨⟨rfl, rfl⟩, h⟩
    _ = _ := by simp [sum_add_distrib]

lemma card_le_lem_323 [Nonempty H] (p : J × Bool → H) : ∃ c : J → H, ∀ u w,
    card H * aux_sym_5 (fun e => p e = u ∧ c e.1 = w) ≤ aux_sym_5 (p · = u) + 2 * (card H * card H) := by
  refine ⟨fun j => (Fintype.equivFin H).symm
    ⟨aux_sym_332 (fun i => p (i, true) = p (j, true) ∧ p (i, false) = p (j, false)) j % card H,
      Nat.mod_lt _ Fintype.card_pos⟩, fun u w => ?_⟩
  have first := card_le_lem_314 (fun j => p (j, true)) (fun j => p (j, false)) u (Fintype.equivFin H w)
  have second := card_le_lem_314 (fun j => p (j, false)) (fun j => p (j, true)) u (Fintype.equivFin H w)
  simp only [and_comm (a := p (_, false) = p (_, false))] at second
  simp only [aux_eq_lem_1446, Equiv.symm_apply_eq, Fin.ext_iff, mul_add]
  omega

lemma aux_sym_69 [AddCommGroup H] {r β : ℕ} {p c : E → H} (h : ∀ u w, aux_sym_5 (fun e => p e = u ∧ c e = w) ≤ r * β) :
    ∃ s : E → (Fin r × H) × Fin β, (fun e => (p e, s e)).Injective ∧ ∀ e, p e + (s e).1.2 = c e := by
  let σ : E → Fin r × Fin β := fun e => finProdFinEquiv.symm
    ⟨aux_sym_332 (fun i => p i = p e ∧ c i = c e) e, (aux_lt_lem_1161 ⟨rfl, rfl⟩).trans_le (h ..)⟩
  refine ⟨fun e => (((σ e).1, c e - p e), (σ e).2), fun i j hij => ?_, fun e => add_sub_cancel ..⟩
  simp only [Prod.mk.injEq] at hij
  obtain ⟨hp, ⟨h1, hc⟩, h2⟩ := hij
  have hc : c i = c j := by rwa [hp, sub_left_inj] at hc
  have hr := congrArg Fin.val (finProdFinEquiv.symm.injective (Prod.ext h1 h2 : σ i = σ j))
  simp only [hp, hc] at hr
  exact aux_sym_2180 ⟨hp, hc⟩ ⟨rfl, rfl⟩ hr

lemma aux_le_lem_799 (M : ℕ) {h β : ℕ} (hh : 0 < h) (hβ : 0 < β) :
    ∃ r, M ≤ h * (r * β) ∧ h * (r * β) ≤ M + h * β := by
  refine ⟨M / (h * β) + 1, ?_, ?_⟩ <;> rw [mul_comm _ β, ← mul_assoc h]
  · exact (Nat.lt_mul_div_succ _ (by positivity)).le
  · rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le ..) _

lemma aux_le_lem_10304 {h r β d ld C M t : ℕ} (hC : ld * d ≤ C * β) (hr : h * (r * β) ≤ M + t) :
    d * (h * (d * (r * h * ld) ^ 2)) ≤ C ^ 2 * (2 * (h * M ^ 2) + 2 * (h * t ^ 2)) :=
  calc _ = h * (r * h * (ld * d)) ^ 2 := by ring
    _ ≤ h * (r * h * (C * β)) ^ 2 := by gcongr
    _ = C ^ 2 * (h * (h * (r * β)) ^ 2) := by ring
    _ ≤ C ^ 2 * (h * (2 * (M ^ 2 + t ^ 2))) := by
        gcongr
        exact (Nat.pow_le_pow_left hr 2).trans add_sq_le
    _ = _ := by ring

lemma sum_le_lem_78 (a b : J → H) : ∑ u, aux_sym_5 (fun e : J × Bool => cond e.2 a b e.1 = u) ^ 2 ≤
    2 * (∑ u, aux_sym_5 (a · = u) ^ 2 + ∑ u, aux_sym_5 (b · = u) ^ 2) := by
  rw [← sum_add_distrib, mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [aux_eq_lem_1446]
  exact add_sq_le

end
end aux_sym_4249.AuxNs385.AuxNs429.AuxNs1576
