module

public import Proofs.Finset.FinsetCardOption

@[expose] public section

namespace aux_sym_4249.AuxNs385.AuxNs429
open Finset aux_sym_10366 Classical
open aux_sym_6343 (zmodDef)
open W (F)
open Comp (aux_sym_9419 aux_sym_8261 aux_sym_7789 aux_sym_845 aux_lt_lem_699 aux_injective_lem_145 aux_sym_4844)
open Fintype (card)
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section

variable {D j l s : ℕ} {p : AuxNs841}

def auxDef_8888 (e : Fin (2 ^ l) ≃ zmodDef l) (a : aux_sym_10993 → aux_sym_7815 l) :
    Fin (2 ^ l) ⊕ aux_sym_5109 4 (2 ^ l) ⊕ Bool × aux_sym_5109 (4 + 1) (2 ^ l) → F :=
  Sum.elim (fun k => a none (e k))
    (Sum.elim (fun q => a (some (.inl q.1)) (e q.2)) fun q => a (some (.inr (q.1, q.2.1))) (e q.2.2))

lemma sum_eq_lem_557 (e : Fin (2 ^ l) ≃ zmodDef l) (f : (Fin (2 ^ l) → F) → aux_sym_7418) :
    ∑ θ, f θ = ∑ θ : aux_sym_7815 l, f fun k => θ (e k) :=
  ((e.arrowCongr (Equiv.refl F)).symm.sum_comp f).symm
lemma sum_lem_27 (e : Fin (2 ^ l) ≃ zmodDef l) (f : (Fin 4 → aux_sym_5109 (4 + 1) (2 ^ l) → F) → aux_sym_7418) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → aux_sym_7815 l, f fun v q => u v q.1 (e q.2) :=
  Fintype.sum_equiv ⟨fun u v q k => u v (q, e.symm k), fun u v q => u v q.1 (e q.2), fun _ => by simp,
    fun _ => by simp⟩ _ _ fun _ => by simp

variable [Val]

lemma sum_iff_lem_30 (h : aux_sym_5642 D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (aux_sym_10993 → aux_sym_7815 l) → aux_sym_7418) (G : Bool → (Fin 4 → Fin 4 → aux_sym_7815 l) → aux_sym_7418),
      (∀ c v, AuxNs3295 D j s (A c v)) ∧ (∀ b, AuxNs3295 D j s fun a : Fin 4 × Fin 4 → aux_sym_7815 l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, AuxNs2322 D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, aux_decl_437 (A c) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, aux_sym_4, h_step_2443, cls, zero, aux_sym_9805⟩ := h
  let e : Fin (2 ^ l) ≃ zmodDef l := Fintype.equivOfCardEq (by simp)
  let X : (Fin 4 → Fin 4 → aux_sym_7815 l) → Fin 4 × aux_sym_5109 4 (2 ^ l) → F := fun x q => x q.1 q.2.1 (e q.2.2)
  refine ⟨fun c v a => A c v (auxDef_8888 e a), fun b x => G b (X x), fun c v => ⟨?_, fun a => aux_sym_4 ..⟩,
    fun b => ⟨aux_lem_20789 (hG b) fun q => ((q.1, q.2.1), e q.2.2), fun a => ⟨(aux_sym_9805 _).aux_sym_2 (some b), h_step_2443 ..⟩⟩,
    fun c c' v v' y y' k k' hy => cls _ _ _ _ _ _ k k' fun i => congrFun hy _,
    fun c v y k b q hq => funext fun i => ?_, fun x => ?_⟩
  · exact (hA c v).comp (g := fun x => auxDef_8888 e fun i k => x (i, k)) (by rintro (_ | _ | _) <;> exact aux_sym_9419.aux_sym_353 _)
  · simpa [auxDef_8888] using zero c v _ k b (q, e.symm i) hq
  · convert aux_sym_9805 (X x) using 1
    · simp only [X, funext_iff, Prod.forall, e.surjective.forall]
    · funext st
      rcases st with _ | b
      · simp only [sumProdDef_9, Option.elim_none, aux_decl_437, sum_eq_lem_557 e, sum_lem_27 e]
        refine sum_congr rfl fun c _ => sum_congr rfl fun θ _ => sum_congr rfl fun u _ =>
          prod_congr rfl fun v _ => congrArg _ ?_
        ext (_ | _ | _) <;> rfl
      · rfl

def aux_sym_1814 (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma card_option_eq_lem_2 (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, aux_sym_1814 hi p.2} = card (Fin (aux_sym_3695 hi (.inl hi))) := by
  unfold aux_sym_1814
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [aux_sym_3695]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [aux_sym_3695]

lemma aux_ne_zero_lem_298 (h : aux_sym_5642 D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (aux_sym_10993 → aux_sym_7815 l) → aux_sym_7418) (G : Bool → (Fin 4 → Fin 4 → aux_sym_7815 l) → aux_sym_7418),
      (∀ hi v, AuxNs3295 D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, AuxNs3295 D j s fun a : Fin 4 × Fin 4 → aux_sym_7815 l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ aux_sym_1814 hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, AuxNs2322 D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (aux_decl_437 (B false) x + aux_decl_437 (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, cls, zero, aux_sym_9805⟩ := sum_iff_lem_30 h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G, ?_, hG, ?_, fun x => ?_⟩
  · rintro (_ | _) v
    · exact (hA _ v).mono (by omega)
    · exact (AuxNs3295.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · rintro (_ | _) v y k q hq <;> simp only [aux_sym_1814, Bool.false_eq_true, ite_true, ite_false] at hq
    · exact zero _ v y k _ q (by simp; omega)
    · obtain ⟨c, -, hc⟩ := exists_ne_zero_of_sum_ne_zero k
      exact zero _ v y hc _ q (by simp; omega)
  · have low : aux_decl_437 (fun v y => ∑ c : Fin 4, A c.castSucc v y) x = ∑ c : Fin 4, aux_decl_437 (A c.castSucc) x := by
      simp only [aux_decl_437]
      rw [sum_comm (s := univ (α := Fin 4))]
      refine sum_congr rfl fun θ _ => ?_
      rw [sum_comm (s := univ (α := Fin 4))]
      exact sum_congr rfl fun u _ => sum_prod_eq_lem_41 _ fun c c' v v' k k' =>
        Fin.castSucc_injective _ (cls _ _ _ _ _ _ k k' rfl)
    convert aux_sym_9805 x using 3
    rw [Fin.sum_univ_castSucc, ← low, add_comm]
    rfl

theorem aux_exists_lem_125 (h : aux_sym_5642 D j p 4 (2 ^ l) s) :
    ∃ A : aux_sym_4547 (aux_sym_7815 l), sumProdDef_8 D j p A ∧ ∀ row st side, AuxNs3295 D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, zero, aux_sym_9805⟩ := aux_ne_zero_lem_298 h
  have hw : 0 < 2 ^ l := by positivity
  have good := fun hi => AuxNs2019.aux_sym_23 (hB hi) (aux_sym_1814 hi) (zero hi) (card_option_eq_lem_2 hi)
  have aux_sym_6674 : ∀ row st, AuxNs2019 D j (1000 * (s + 2 ^ l)) row (Fin (aux_sym_3695 row st))
      (Sum.elim (fun hi => aux_decl_437 (B hi)) G st) := by
    rintro row (hi | b)
    · by_cases e : row = hi
      · subst e
        exact (good row).mono (by omega)
      · have : aux_sym_3695 hi (.inl hi) * 2 ^ l ≤ 7 * 2 ^ l := Nat.mul_le_mul_right _ (by cases hi <;> decide)
        exact (AuxNs2019.of_card_lem (good hi).aux_sym_10171 (by simp [aux_sym_3695, e])).mono (by rw [Fintype.card_fin]; omega)
    · exact (AuxNs2019.of_card_lem (hG b) (by simp [aux_sym_3695])).mono (by omega)
  choose A h1 h2 using aux_sym_6674
  exact ⟨A, ⟨Sum.elim (fun hi => aux_decl_437 (B hi)) G, aux_sym_9805, h2⟩, h1⟩

end
end aux_sym_4249.AuxNs385.AuxNs429
