import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly116
import Proofs.IntermediateField.IntermediateFieldValuationMvpolyLe11
set_option autoImplicit false
namespace AuxNs2186.AuxNs6587.W
open AuxNs2186.W aux_sym_9017 Set
open AuxNs5267.aux_sym_2504.J (aux_sym_7980)

theorem aux_sym_2449 (aux_sym_4050 : AuxNs2186.W.finsetDef_265) (aux_sym_8515 : AuxNs2186.W.auxDef_4557) (aux_sym_1032 : AuxNs2186.W.auxDef_13518) (log : AuxNs2186.W.auxDef_13449) (aux_sym_9242 : aux_sym_9017.auxDef_14280) (aux_sym_1466 : aux_sym_9017.ringHomAlgHomProdDef) (aux_sym_9394 : aux_sym_9017.cardDef_144) (aux_sym_7649 : aux_sym_9017.auxDef_12162) : AuxNs2186.W.auxDef_5143 := by
  intro k K _ _ _ _ fg σ _ _ z D aux_sym_4243 ι _ ξ top s m g one rel aux_sym_3836 H
  refine aux_iff_lem_279.2 fun O hO => ?_
  have s0 : s ≠ 0 := aux_sym_233 (rel 1 (by omega) ![1] fun i => by rw [Matrix.cons_val_fin_one]; exact Submodule.subset_span one)
  have aux_sym_3759 : s * s ≠ 0 := mul_ne_zero s0 s0
  obtain ⟨A, β, h, h_step_22386, aux_sym_7411, aux_sym_1771⟩ := aux_sym_3836 O hO.2
  obtain ⟨h_step_42040, h_step_31829, hA⟩ := aux_sym_1771.mem
  obtain ⟨aux_sym_5554, aux_sym_10434, -⟩ := aux_sym_1771.aux_sym_1508
  obtain ⟨aux_sym_9461, aux_sym_5952⟩ := (aux_sym_7649 k K fg σ h aux_sym_10434.tb).2 z D aux_sym_4243
  have h0 : ∀ j, h j ≠ 0 := aux_sym_10434.tb.1.ne_zero
  have P0 : ∏ j, h j ≠ 0 := Finset.prod_ne_zero_iff.2 fun j _ => h0 j
  have key : ∀ O', aux_sym_6463 k σ A O' → (g * ((∏ j, h j) / aux_sym_7980 D h) ^ m) ^ (s * s) / β ^ m ∈ O' ∧ ∀ j, β ^ (s * s) / h j ∈ O' := fun O' pa => by
    obtain ⟨c1, c2⟩ := (aux_sym_8515 k K fg σ h aux_sym_5554 aux_sym_10434 ∅ A β aux_sym_1771).2 O' pa
    obtain ⟨a1, u, i, du, aux_sym_9707⟩ := pa
    obtain ⟨aux_sym_8177, aux_sym_8300, ⟨π, un⟩, aux_sym_5663, -⟩ := aux_sym_1466 k K fg σ O' u i du
    rcases ((O'.valuation_le_one_iff β).2 (a1 β h_step_42040)).eq_or_lt with e | e
    · obtain ⟨w, h_step_5050, hw⟩ := H O' u h i du (.inl ⟨fun j n => h_step_22386 (aux_sym_9707 j n), range_subset_iff.2 fun j => h_step_22386 (hA j), c1 e⟩)
      obtain ⟨-, D', f', aux_sym_4428⟩ := c1 e
      rw [aux_sym_5952 D' f' w] at hw
      refine ⟨aux_decl_399 (t := 1) aux_sym_9461 h_step_31829 hw ((O'.valuation_le_one_iff _).2 (mul_mem (prod_mem fun j _ => a1 _ (hA j)) ((O'.valuation_le_one_iff _).1
        ((aux_sym_9009 O' _ (fun _ => 1) fun a b => (O'.valuation_le_one_iff _).2 (aux_sym_4428 a _ trivial (h_step_5050 b))).trans_eq Finset.prod_const_one)))) (by rw [one_pow, e]), fun j => ?_⟩
      rw [aux_sym_3308 (h0 j), map_pow, e, one_pow, aux_sym_1771.unit O' aux_sym_8177.2 a1 e _ (.inr ⟨j, rfl⟩)]
    · have aux_sym_8322 : aux_sym_2744 k O' (Function.update u i β) i := aux_sym_2698 aux_sym_8177.2 du.1 aux_sym_8300 du.2.2 h_step_31829 e
      have h_step_2244 : ∀ j, Function.update u i β j ∈ range ξ := fun j => by
        by_cases q : j = i
        · rw [q, Function.update_self]
          exact h_step_22386 h_step_42040
        · rw [Function.update_of_ne q]
          exact h_step_22386 (aux_sym_9707 j q)
      have aux_sym_6407 : ∀ a ∈ A, a ≠ 0 → O'.valuation π ^ (s * s) ≤ O'.valuation a := fun a m a0 => by
        obtain ⟨l, rfl⟩ := h_step_22386 m
        exact ((aux_sym_1032 k K fg σ z D aux_sym_4243 ι ξ top s _ i one rel (range_subset_iff.2 h_step_2244)).2 O' π aux_sym_8322 un).2.1 l a0
      have aux_sym_9077 := H O' _ h i aux_sym_8322 (.inr fun j => by
        obtain ⟨a, aux_sym_10896⟩ := h_step_2244 j
        exact ⟨a, a, 1, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero s0), 0, Nat.zero_le _, by rw [pow_one, pow_zero, div_one, aux_sym_10896]⟩)
      have hw := ((aux_sym_9394 k K fg σ z D aux_sym_4243 O' aux_sym_8177).2.1 _ i m g 1 (aux_sym_5663 π un) (by rwa [Function.update_self])).1 aux_sym_9077
      rw [aux_sym_5952 aux_sym_5554 aux_sym_10434] at hw
      refine ⟨aux_decl_399 aux_sym_9461 h_step_31829 hw ((aux_lem_28074 O' _ h _ i (aux_sym_1466 k K fg σ O' _ i (aux_sym_5663 π un)).2.1 fun a b => c2 e a _).trans_eq (by rw [Function.update_self])) (aux_sym_6407 β h_step_42040 h_step_31829), fun j => ?_⟩
      rw [aux_sym_3308 (h0 j), map_pow]
      exact (pow_le_pow_left₀ zero_le (un.2.2 β e) _).trans (aux_sym_6407 _ (hA j) (h0 j))
  have aux_sym_7635 := aux_sym_4050 k K fg σ z D aux_sym_4243 A (aux_sym_299 aux_sym_10434.tb hA) _ (fun O' pa => (key O' pa).1) O hO.2 aux_sym_7411
  have aux_sym_4725 := fun j => (aux_sym_3308 (h0 j)).1 (aux_sym_4050 k K fg σ z D aux_sym_4243 A (aux_sym_299 aux_sym_10434.tb hA) _ (fun O' pa => (key O' pa).2 j) O hO.2 aux_sym_7411)
  have aux_sym_8407 := (O.valuation_le_one_iff β).2 (aux_sym_7411 β h_step_42040)
  rcases aux_sym_9242 k K fg σ z D aux_sym_4243 O hO with a | ⟨v, i, aux_sym_1620, un⟩
  · obtain ⟨w, h_step_5050, hw⟩ := a (aux_sym_7980 D h / ∏ j, h j)
    refine ⟨w, h_step_5050, aux_decl_131 (t := 1) aux_sym_9461 P0 h_step_31829 aux_sym_3759 aux_sym_7635 (by rwa [one_pow]) ?_⟩
    rwa [one_mul, pow_one, map_div₀, div_le_iff₀ ((Valuation.pos_iff _).2 P0), ← map_mul, ← mul_one (O.valuation (aux_sym_7980 D h))] at hw
  obtain ⟨-, aux_sym_4387, -, -, aux_sym_6133, -⟩ := aux_sym_1466 k K fg σ O v i aux_sym_1620
  rcases le_total (O.valuation β) (O.valuation (v i) ^ (s * s)) with q | q
  · obtain ⟨⟨aux_sym_4569, aux_sym_6865, -⟩, r⟩ := aux_sym_7649 k K fg σ v aux_sym_1620.1
    refine ⟨v, aux_sym_4387, aux_decl_131 aux_sym_9461 P0 h_step_31829 aux_sym_3759 aux_sym_7635 q ?_⟩
    rw [(r z D aux_sym_4243).2 aux_sym_4569 aux_sym_6865 h, map_mul, map_mul, mul_assoc, ← map_mul, map_prod]
    exact mul_le_mul_right (aux_sym_6133 aux_sym_4569 aux_sym_6865 h).1 _
  rcases log k K fg σ z D aux_sym_4243 O v h i (s ^ 4) aux_sym_1620 un (fun j => ⟨aux_sym_7411 _ (hA j), by
    rw [show s ^ 4 = s * s * (s * s) by ring, pow_mul]
    exact (pow_le_pow_left₀ zero_le q _).trans ((map_pow _ _ _).ge.trans (aux_sym_4725 j))⟩) with a | ⟨i₀, y, aux_sym_8322, e, r⟩
  · exact ⟨v, aux_sym_4387, aux_decl_131 (t := 1) aux_sym_9461 P0 h_step_31829 aux_sym_3759 aux_sym_7635 (by rwa [one_pow]) (by rwa [mul_one])⟩
  refine H O y h i₀ aux_sym_8322 (.inr fun j => ?_)
  obtain ⟨a, aux_sym_10896⟩ := h_step_22386 (hA j)
  obtain ⟨b, aux_sym_8738⟩ := h_step_22386 (hA i₀)
  by_cases c : j = i₀
  · exact ⟨b, b, 1, Nat.one_le_pow _ _ (Nat.pos_of_ne_zero s0), 0, Nat.zero_le _, by rw [pow_one, pow_zero, div_one, aux_sym_8738, c, e]⟩
  · exact ⟨a, b, by rw [aux_sym_10896, aux_sym_8738]; exact r j c⟩

end AuxNs2186.AuxNs6587.W
