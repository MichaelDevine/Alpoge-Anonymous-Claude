module
public import Proofs.Finset.FinsetCardOption49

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
    ∑ θ, f θ = ∑ θ : aux_sym_7815 l, f fun k => θ (e k) := by
  exact ((Equiv.arrowCongr e (Equiv.refl F)).symm.sum_comp f).symm
lemma sum_lem_27 (e : Fin (2 ^ l) ≃ zmodDef l) (f : (Fin 4 → aux_sym_5109 (4 + 1) (2 ^ l) → F) → aux_sym_7418) :
    ∑ u, f u = ∑ u : Fin 4 → Fin 5 → aux_sym_7815 l, f fun v q => u v q.1 (e q.2) := by
  exact (Equiv.sum_comp
    { toFun := fun u v q => u v q.1 (e q.2), invFun := fun u v a b => u v (a, e.symm b)
      left_inv := fun u => by ext; simp, right_inv := fun u => by ext; simp } f).symm

variable [Val]

lemma sum_iff_lem_30 (h : aux_sym_5642 D j p 4 (2 ^ l) s) :
    ∃ (A : Fin 5 → Fin 4 → (aux_sym_10993 → aux_sym_7815 l) → aux_sym_7418) (G : Bool → (Fin 4 → Fin 4 → aux_sym_7815 l) → aux_sym_7418),
      (∀ c v, AuxNs3295 D j s (A c v)) ∧ (∀ b, AuxNs3295 D j s fun a : Fin 4 × Fin 4 → aux_sym_7815 l => G b fun v t => a (v, t)) ∧
      (∀ c c' v v' y y', A c v y ≠ 0 → A c' v' y' ≠ 0 → y none = y' none → c = c') ∧
      (∀ c v y, A c v y ≠ 0 → ∀ b (q : Fin 5), (q.1 < c.1 ↔ b = true) → y (some (.inr (b, q))) = 0) ∧
      ∀ x, AuxNs2322 D j p (x 0 = x 2 ∧ x 1 = x 3) fun st => st.elim (∑ c, aux_decl_437 (A c) x) fun b => G b x := by
  obtain ⟨e⟩ : Nonempty (Fin (2 ^ l) ≃ zmodDef l) := ⟨(Fintype.equivFinOfCardEq (by simp)).symm⟩
  obtain ⟨A, G, hA, hG, hAn, h_step_49339, hu, hz, ht⟩ := h
  refine ⟨fun c v a => A c v (auxDef_8888 e a), fun b x => G b fun z => x z.1 z.2.1 (e z.2.2), fun c v => ⟨?_, fun a => hAn c v _⟩,
    fun b => ⟨aux_lem_20789 (hG b) fun z => ((z.1, z.2.1), e z.2.2), fun a => ⟨(ht fun z => a (z.1, z.2.1) (e z.2.2)).aux_sym_2 (some b), h_step_49339 b _⟩⟩,
    fun c c' v v' y y' h1 h2 h3 => hu c c' v v' _ _ h1 h2 fun k => congrFun h3 (e k),
    fun c v y hy b q hq => funext fun w => by simpa [auxDef_8888] using hz c v _ hy b (q, e.symm w) hq, fun x => ?_⟩
  · exact aux_lem_33111 (aux_lem_20789 (hA c v) (Sum.elim (fun k => (none, e k)) (Sum.elim (fun q => (some (.inl q.1), e q.2))
      fun q => (some (.inr (q.1, q.2.1)), e q.2.2)))) fun x => congrArg (A c v) (funext fun i => by rcases i with k | q | q <;> rfl)
  · convert ht (fun z => x z.1 z.2.1 (e z.2.2)) using 2
    · exact ⟨fun h j => congrFun (congrFun h _) _, fun h => funext fun t => funext fun w => by simpa using h (t, e.symm w)⟩
    · exact ⟨fun h j => congrFun (congrFun h _) _, fun h => funext fun t => funext fun w => by simpa using h (t, e.symm w)⟩
    rename_i st
    rcases st with _ | b
    · refine Finset.sum_congr rfl fun c _ => ?_
      rw [aux_decl_437, sum_eq_lem_557 e]
      refine Finset.sum_congr rfl fun θ _ => ?_
      rw [sum_lem_27 e]
      rfl
    · rfl

def aux_sym_1814 (hi : Bool) (q : Fin 5) : Prop := if hi then q.1 < 3 else q.1 = 4
omit [Val] in
lemma card_option_eq_lem_2 (hi : Bool) :
    card {o : Option (Bool × Fin 5) // ∀ p ∈ o, aux_sym_1814 hi p.2} = card (Fin (aux_sym_3695 hi (.inl hi))) := by
  rw [Fintype.card_fin]
  cases hi
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 = 4} = 3) <;> simp [aux_sym_1814, aux_sym_3695]
  · convert (by decide : card {o : Option (Bool × Fin 5) // ∀ p ∈ o, p.2.1 < 3} = 7) <;> simp [aux_sym_1814, aux_sym_3695]

lemma aux_ne_zero_lem_298 (h : aux_sym_5642 D j p 4 (2 ^ l) s) :
    ∃ (B : Bool → Fin 4 → (aux_sym_10993 → aux_sym_7815 l) → aux_sym_7418) (G : Bool → (Fin 4 → Fin 4 → aux_sym_7815 l) → aux_sym_7418),
      (∀ hi v, AuxNs3295 D j (132 + 40 * s) (B hi v)) ∧
      (∀ b, AuxNs3295 D j s fun a : Fin 4 × Fin 4 → aux_sym_7815 l => G b fun v t => a (v, t)) ∧
      (∀ hi v y, B hi v y ≠ 0 → ∀ q, ¬ aux_sym_1814 hi q → y (some (.inr (!hi, q))) = 0) ∧
      ∀ x, AuxNs2322 D j p (x 0 = x 2 ∧ x 1 = x 3) fun st =>
        st.elim (aux_decl_437 (B false) x + aux_decl_437 (B true) x) fun b => G b x := by
  obtain ⟨A, G, hA, hG, hu, hz, ht⟩ := sum_iff_lem_30 h
  refine ⟨fun hi v y => cond hi (∑ c : Fin 4, A c.castSucc v y) (A (Fin.last 4) v y), G,
    fun hi v => ?_, hG, fun hi v y hy q hq => ?_, fun x => ?_⟩
  · cases hi
    · exact (hA _ v).mono (by omega)
    · exact (AuxNs3295.add fun c : Fin 4 => hA c.castSucc v).mono (by simp; omega)
  · cases hi
    · exact hz _ v y hy true q (by have := q.isLt; simp [aux_sym_1814] at hq; simp; omega)
    · obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero (show ∑ c : Fin 4, A c.castSucc v y ≠ 0 from hy)
      exact hz _ v y hc false q (by have := c.isLt; simp [aux_sym_1814] at hq; simp; omega)
  · convert ht x using 2
    rename_i st
    rcases st with _ | b
    · show _ + _ = ∑ c, aux_decl_437 (A c) x
      rw [Fin.sum_univ_castSucc, add_comm]
      congr 1
      calc _ = ∑ θ : aux_sym_7815 l, ∑ u : Fin 4 → Fin 5 → aux_sym_7815 l, ∑ c : Fin 4,
              ∏ v, A c.castSucc v (aux_sym_2167 θ (x v) fun c' => u (auxDef_1111 v c')) :=
            Finset.sum_congr rfl fun θ _ => Finset.sum_congr rfl fun u _ =>
              sum_prod_eq_lem_41 (fun c v => A c.castSucc v (aux_sym_2167 θ (x v) fun c' => u (auxDef_1111 v c')))
                fun c c' v v' h1 h2 => Fin.castSucc_injective _ (hu _ _ v v' (aux_sym_2167 θ (x v) fun b => u (auxDef_1111 v b)) (aux_sym_2167 θ (x v') fun b => u (auxDef_1111 v' b)) h1 h2 rfl)
        _ = ∑ θ : aux_sym_7815 l, ∑ c : Fin 4, ∑ u : Fin 4 → Fin 5 → aux_sym_7815 l,
              ∏ v, A c.castSucc v (aux_sym_2167 θ (x v) fun c' => u (auxDef_1111 v c')) :=
            Finset.sum_congr rfl fun θ _ => Finset.sum_comm
        _ = _ := Finset.sum_comm
    · rfl

theorem aux_exists_lem_125 (h : aux_sym_5642 D j p 4 (2 ^ l) s) :
    ∃ A : aux_sym_4547 (aux_sym_7815 l), sumProdDef_8 D j p A ∧ ∀ row st side, AuxNs3295 D j (1000 * (s + 2 ^ l)) (A row st side) := by
  obtain ⟨B, G, hB, hG, h0, ht⟩ := aux_ne_zero_lem_298 h
  have cut : ∀ hi, AuxNs2019 D j (5 * 2 ^ l + 2 * (132 + 40 * s)) hi (Fin (aux_sym_3695 hi (.inl hi))) (aux_decl_437 (B hi)) :=
    fun hi => AuxNs2019.aux_sym_23 (hB hi) (aux_sym_1814 hi) (h0 hi) (card_option_eq_lem_2 hi)
  let ψ : Bool ⊕ Bool → (Fin 4 → Fin 4 → aux_sym_7815 l) → aux_sym_7418 := fun st => st.elim (fun hi => aux_decl_437 (B hi)) G
  have hR : ∀ row st, AuxNs2019 D j (1000 * (s + 2 ^ l)) row (Fin (aux_sym_3695 row st)) (ψ st) := by
    intro row st
    have hl : 1 ≤ 2 ^ l := Nat.one_le_two_pow
    rcases st with hi | b
    · by_cases hr : row = hi
      · subst hr
        exact (cut row).mono (by omega)
      · refine (AuxNs2019.of_card_lem (cut hi).aux_sym_10171 (by simp [aux_sym_3695, hr])).mono ?_
        cases hi <;> simp [aux_sym_3695] <;> omega
    · exact (AuxNs2019.of_card_lem (hG b) (by simp [aux_sym_3695])).mono (by omega)
  unfold AuxNs2019 at hR
  choose A hA h_step_25880 using hR
  exact ⟨A, ⟨ψ, ht, h_step_25880⟩, hA⟩

end
end aux_sym_4249.AuxNs385.AuxNs429
