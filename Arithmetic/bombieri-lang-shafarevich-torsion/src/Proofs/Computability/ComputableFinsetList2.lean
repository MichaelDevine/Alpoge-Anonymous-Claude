import Proofs.Finset.FinsetSum10

namespace AuxNs4304

open Finset AuxNs2315 aux_sym_9224

private theorem computable_lem_808 :
    Computable fun p : ℕ × ℕ => auxDef_6241 (aux_decl_772 p.1 p.2) 8 (4 * (p.1 + 1)) (4 ^ p.1) := by
  have h₁ : Computable auxDef_10090 := by
    unfold auxDef_10090
    fun_prop
  have h₂ : ∀ g N : ℕ × ℕ → ℕ, Computable g → Computable N →
      Computable fun p => aux_decl_772 (g p) (N p) := fun g N _ _ => by
    have add := fun {u v : ℕ × ℕ → ℕ} (hu : Computable u) (aux_sym_6589 : Computable v) =>
      show Computable fun p => u p + v p by fun_prop
    unfold aux_decl_772
    generalize auxDef_10090 = R at h₁
    refine add (add (add (add (add ?_ ?_) ?_) ?_) ?_) ?_ <;> fun_prop
  have h₃ : ∀ A g : ℕ × ℕ → ℕ, Computable A → Computable g →
      Computable fun p => auxDef_6241 (A p) 8 (4 * (g p + 1)) (4 ^ g p) := fun A g _ _ => by
    unfold auxDef_6241
    fun_prop
  exact h₃ _ _ (h₂ _ _ .fst .snd) .fst

private theorem computable_sum_mem_lem_2 {f : ℕ → ℕ → ℕ} (hf : Computable fun x : ℕ × ℕ => f x.1 x.2) :
    Computable fun t => ∑ g ∈ range (t + 1), ∑ k ∈ range (t + 1), f g k :=
  show Computable fun t => ((List.range (t + 1)).map fun g => ((List.range (t + 1)).map (f g)).sum).sum from
    aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_7783.map (by fun_prop) (aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_7783.map (by fun_prop) (hf.comp ((Computable.snd.comp .fst).pair .snd)))))

variable {e : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

attribute [local irreducible] Computable in
private theorem computable_lem_66 (he : Computable e) (hC : Computable₂ C) :
    Computable (sumDef_223 e) ∧ Computable (sumDef_22 e C) := by
  obtain ⟨N, hN, aux_sym_2971⟩ : ∃ N : ℕ × ℕ → ℕ, Computable N ∧ ∀ x, N x = 2 * aux_sym_5756 x.1 :=
    ⟨_, by unfold aux_sym_5756; fun_prop, fun _ => rfl⟩
  obtain ⟨d, hd, aux_sym_7311⟩ : ∃ d : ℕ × ℕ → ℕ, Computable d ∧ ∀ x, d x = auxDef_13393 x.1 x.2 (N x) :=
    ⟨_, by unfold auxDef_13393; fun_prop, fun _ => rfl⟩
  obtain ⟨n, hn, en⟩ : ∃ n : ℕ × ℕ → ℕ, Computable n ∧ ∀ x, n x = auxDef_4689 x.1 x.2 (N x) (d x) :=
    ⟨_, by unfold auxDef_4689 auxDef_1742; fun_prop, fun _ => rfl⟩
  obtain ⟨s, hs, aux_sym_4847⟩ : ∃ s : ℕ × ℕ → ℕ, Computable s ∧ ∀ x, s x = auxDef_10069 (n x) :=
    ⟨_, by unfold auxDef_10069; fun_prop, fun _ => rfl⟩
  obtain ⟨b, hb, aux_sym_8738⟩ : ∃ b : ℕ × ℕ → ℕ, Computable b ∧ ∀ x, b x = auxDef_14108 e (n x) (s x * d x + 1) :=
    ⟨_, (AuxNs6749.computable_lem_816 he).comp (by fun_prop), fun _ => rfl⟩
  obtain ⟨u, hu, aux_sym_538⟩ : ∃ u : ℕ × ℕ → ℕ, Computable u ∧ ∀ x, u x = ∑ m ∈ range (b x), C m 1 :=
    ⟨fun x => ((List.range (b x)).map fun m => C m 1).sum,
      aux_sym_7783.computable_sum_of_list_lem_4 (aux_sym_7783.map (aux_sym_7783.aux_lem_230 hb) (hC.comp .snd (.const 1))), fun _ => rfl⟩
  obtain ⟨w, hw, aux_sym_8790⟩ : ∃ w : ℕ × ℕ → ℕ, Computable w ∧ ∀ x, w x = aux_sym_1997 x.1 (N x) :=
    ⟨_, Computable₂.comp (f := aux_sym_1997) (computable_lem_870.comp computable_lem_808) .fst hN, fun _ => rfl⟩
  refine ⟨aux_sym_7783.mul (.const 2) (aux_sym_7783.aux_decl_18 (computable_sum_mem_lem_2 ?_)), computable_sum_mem_lem_2 ?_⟩
  · simp only [← aux_sym_2971, ← aux_sym_7311, ← en, auxDef_13363, ← aux_sym_4847, ← aux_sym_8738]
    fun_prop
  · simp only [← aux_sym_2971, ← aux_sym_7311, ← en, auxDef_9564, auxDef_1989, ← aux_sym_4847, ← aux_sym_8738, ← aux_sym_538, ← aux_sym_8790]
    fun_prop

attribute [local irreducible] Computable sumDef_223 sumDef_22 in
theorem computable_lem_856 (he : Computable e) (hC : Computable₂ C) : Computable₂ (auxDef_661 e C) := by
  obtain ⟨hr, hB⟩ := computable_lem_66 he hC
  have hz : Computable aux_sym_5676 := by
    unfold aux_sym_5676 auxDef_1742
    fun_prop
  have k : Computable fun x : ℕ × ℕ × ℕ => x.2.1 := aux_sym_7783.aux_decl_90 .snd
  have t : Computable fun x : ℕ × ℕ × ℕ => x.1 + x.2.1 := aux_sym_7783.add .fst k
  have a := aux_sym_7783.aux_decl_18 (hz.comp (aux_sym_7783.add t (hr.comp t)))
  have p := aux_sym_7783.pow (aux_sym_7783.mul a k) .fst
  have step : Computable fun G => ((aux_decl_733 e C G)^[G + 1] (1, 1)).2 := aux_sym_7783.snd (aux_sym_7783.iterate (h := aux_decl_733 e C)
    ((aux_sym_7783.mul (aux_sym_7783.mul k k) a).pair (aux_sym_7783.mul (aux_sym_7783.snd .snd) (aux_sym_7783.add (aux_sym_7783.add (hB.comp t) (aux_sym_7783.mul p p)) (.const 1))))
    .succ (.const _))
  exact step.comp (g := fun x : ℕ × ℕ => 8 * x.1 * auxDef_11901 (x.1 + x.2)) (by unfold auxDef_11901; fun_prop)

end AuxNs4304
