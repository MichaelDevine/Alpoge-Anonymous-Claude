module

public import Proofs.Topology.FilterExpLog7

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V'] [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem aux_lem_32854 (T : AuxStruct302 B Z W V X) (y : V → P) (n m : ℕ) :
    aux_sym_7606 (auxDef_9584 (T.aux_sym_9569 n) (T.aux_sym_9569 m)) (Sum.elim y y) (T.aux_sym_9569 (n + m)) y :=
  (aux_lem_23280 ..).trans <| aux_sym_7606.aux_sym_724 (Fin.appendEquiv n m) (fun w => Fin.append w.1 w.2)
    (AuxNs1591.aux_lem_51 (h := id) (fun _ => rfl) fun v (a : (Fin n → X v) × (Fin m → X v)) => Fin.append a.1 a.2)
    fun z w x => by
      simp only [AuxStruct302.aux_sym_6806, aux_sym_6806, AuxStruct302.aux_sym_9569, Fin.prod_univ_add, Fin.appendEquiv_apply, Fin.append_left, Fin.append_right, id]

theorem aux_lem_8409 (T : AuxStruct302 B Z W V X) (y : V → P) : aux_sym_7606 T y (T.aux_sym_9569 1) y :=
  aux_sym_7606.aux_sym_724 (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w)
    (AuxNs1591.aux_lem_51 (h := id) (fun _ => rfl) fun v (a : X v) (_ : Fin 1) => a) fun z w x => by simp [AuxStruct302.aux_sym_9569]

theorem aux_sym_9249 {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.aux_sym_9569 n ≠ 0 :=
  aux_ne_zero_lem_34 (T := fun _ => T) fun _ => h0

variable {P₀ : Type} {F : AuxStruct18 P₀} (h_step_41509 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include h_step_41509 hG

theorem aux_le_lem_8235 {J : Type} [Fintype J] (p₀ : P₀) {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → auxDef_4831 y φ → sumProdDef_15 y φ ((T.aux_sym_9569 n).aux_decl_17 u θ) ≠ 0 →
      F.val (aux_sym_2072 (sumProdDef_15 y φ ((T.aux_sym_9569 n).aux_decl_17 u θ)) (aux_sym_6542 p₀ y)) ≤ n * s) :
    ∃ ψ : AuxNs5882 (P₀ ⊕ J) B G, ψ.AuxNs652 F id Sum.inl ∧ ψ.val T y ≤ s := by
  let o : ℕ → AuxNs12 (P₀ ⊕ J) B × ℝ := fun n => (⟨_, _, _, _, T.aux_sym_9569 n, y⟩, n * s)
  have b : AuxNs377 F (Set.range o) := by
    refine ⟨⟨o 0, ⟨0, rfl⟩, aux_sym_9249 h0 0, by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨o (n + m), ⟨_, rfl⟩, aux_lem_32854 T y n m, by simp [o, add_mul]⟩
    · rintro _ ⟨n, rfl⟩ R hR H
      rcases n.eq_zero_or_pos with rfl | hn
      · have e : aux_sym_7606 (T.aux_sym_9569 0) y (aux_sym_5205 B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          aux_sym_7606.aux_sym_724 (Equiv.ofUnique ..) default (g := default) (fun v => v.elim) fun _ _ _ => by
            simp [AuxStruct302.aux_sym_9569, aux_sym_5205, AuxStruct302.auxDef_12120]
        obtain ⟨u, θ, φ, -, -, hle⟩ := aux_ne_zero_lem_997 F p₀ (aux_sym_7606.trans H e) hR
        rw [F.aux_sym_10984 (V := Empty) _ _ fun v => v.elim] at hle
        exact hle.trans_eq (by simp [o])
      · obtain ⟨u, θ, φ, hφ, aux_sym_8036, hle⟩ := aux_ne_zero_lem_997 F p₀ H hR
        exact hle.trans (h n u θ φ hn hφ aux_sym_8036)
  obtain ⟨ψ, hψ, hb⟩ := aux_lem_20466 p₀ h_step_41509 hG b
  exact ⟨ψ, hψ, (aux_le_lem_8051 ψ (aux_lem_8409 T y)).trans ((hb _ ⟨1, rfl⟩ (aux_sym_9249 h0 1)).trans_eq (by simp [o]))⟩

omit h_step_41509 hG in
theorem aux_eq_lem_11246 (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    sumProdDef_15 (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [sumProdDef_15, sum_eq_single x (fun x' _ hx => ite_eq_right fun h => hx (funext fun v => h v rfl)) (by simp)]
  simp

omit h_step_41509 hG in
theorem of_finset_lem_68 {M' : Type} [Fintype M] [Fintype M'] (T : AuxStruct302 B Z W V X) (y : V → P) (node : A → B)
    (pos : A → P) (n m : ℕ) (aux_sym_8984 : B → Finset M) (h_step_20529 : B → Finset M') :
    aux_sym_7606 (auxDef_9584 ((T.aux_sym_9569 n).finsetDef_10 node aux_sym_8984) ((T.aux_sym_9569 m).finsetDef_10 node h_step_20529)) (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.aux_sym_9569 (n + m)).finsetDef_10 node fun b => aux_sym_8984 b ×ˢ h_step_20529 b) (Sum.elim y pos) := by
  refine ((of_finset_lem_144 ..).aux_lem_5790.trans (of_finset_lem_144 ..).aux_lem_12725).trans (aux_sym_7606.trans ?_ (of_finset_lem_98 ..))
  refine aux_sym_7606.trans ?_ ((aux_lem_32854 T y n m).aux_lem_5790.trans
    ((aux_lem_23280 ..).trans (of_finset_lem_117 node pos aux_sym_8984 h_step_20529).2).aux_lem_12725)
  refine aux_sym_7606.aux_sym_724 (Equiv.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
    (g := fun a => aux_sym_229 (aux_sym_229 (fun v => a (.inl (.inl v))) fun v => a (.inr (.inl v)))
      (aux_sym_229 (fun v => a (.inl (.inr v))) fun v => a (.inr (.inr v)))) (fun v a a' H => ?_)
    fun _ _ _ => mul_mul_mul_comm ..
  rcases v with (v | v) | v | v
  exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl, H (.inr (.inr v)) rfl]

theorem aux_le_lem_4574 [Nonempty V] {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (y : V → P₀) (node : A → B) (pos : A → P₀)
    (s : ℝ) (r : B → ℝ) (h : ∀ n : ℕ, auxDef_13636 F (T.aux_sym_9569 n) y node pos (n * s) r) :
    ∃ ψ : AuxNs5882 P₀ B G, ψ.AuxNs652 F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  let y' : V ⊕ A → P₀ ⊕ Empty := Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)
  have hy : y' = Sum.inl ∘ Sum.elim y pos := (Sum.comp_elim ..).symm
  let o : ∀ (n : ℕ) (M : Type) [Fintype M] (aux_sym_8984 : B → Finset M), AuxNs12 (P₀ ⊕ Empty) B × ℝ := fun n M _ aux_sym_8984 =>
    (⟨_, _, _, _, (T.aux_sym_9569 n).finsetDef_10 node aux_sym_8984, y'⟩, n * s + ∑ b, r b * Real.log (aux_sym_8984 b).card)
  have ne : ∀ (n : ℕ) {M : Type} [Fintype M] {aux_sym_8984 : B → Finset M}, (∀ b, (aux_sym_8984 b).Nonempty) →
      (T.aux_sym_9569 n).finsetDef_10 node aux_sym_8984 ≠ 0 := fun n M _ aux_sym_8984 hM =>
    (of_finset_lem_98 _ node aux_sym_8984 y').aux_sym_356 (aux_ne_zero_lem_534 (aux_sym_9249 h0 n) (ne_zero_of_finset_lem_20 node hM))
  have b : AuxNs377 F {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M) (aux_sym_8984 : B → Finset M),
      (∀ b, (aux_sym_8984 b).Nonempty) ∧ w = o n M aux_sym_8984} := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩, ne 0 fun _ => univ_nonempty,
      by simp [o]⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, aux_sym_8984, hM, rfl⟩ _ ⟨m, M', _, h_step_20529, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => aux_sym_8984 b ×ˢ h_step_20529 b,
        fun b => (hM b).product (hM' b), rfl⟩,
        of_finset_lem_68 T _ node _ n m aux_sym_8984 h_step_20529, le_of_eq ?_⟩
      have e : ∀ b, Real.log (aux_sym_8984 b ×ˢ h_step_20529 b).card = Real.log (aux_sym_8984 b).card + Real.log (h_step_20529 b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (Nat.cast_ne_zero.2 (hM b).card_pos.ne')
          (Nat.cast_ne_zero.2 (hM' b).card_pos.ne')]
      simp only [o, e, mul_add, sum_add_distrib, Nat.cast_add]
      ring
    · rintro _ ⟨n, M, _, aux_sym_8984, hM, rfl⟩ R hR H
      have H' : aux_sym_7606 (AuxStruct302.auxDef_12120 B R.T) (Sum.inl ∘ R.y) ((T.aux_sym_9569 n).finsetDef_10 node aux_sym_8984) y' := H
      rw [hy] at H'
      obtain ⟨u, θ, φ, -, aux_sym_8036, hle⟩ := aux_ne_zero_lem_997 F p₀ H' hR
      rw [aux_eq_lem_11246] at aux_sym_8036 hle
      exact hle.trans (h n M aux_sym_8984 u θ aux_sym_8036)
  obtain ⟨ψ, hψ, hb⟩ := aux_lem_20466 p₀ h_step_41509 hG b
  have val : ∀ (n : ℕ) {M : Type} [Fintype M] {aux_sym_8984 : B → Finset M}, (∀ b, (aux_sym_8984 b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (aux_sym_5829 node aux_sym_8984) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (aux_sym_8984 b).card := fun n M _ aux_sym_8984 hM => by
    rw [← pow, ← aux_eq_lem_10557 ψ (aux_sym_9249 h0 n) (ne_zero_of_finset_lem_20 node hM)]
    exact (aux_le_lem_8051 ψ (of_finset_lem_98 ..)).trans (hb _ ⟨n, M, _, aux_sym_8984, hM, rfl⟩ (ne n hM))
  refine ⟨ψ.aux_sym_254 Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := val 1 (aux_sym_8984 := fun _ => (univ : Finset Unit)) fun _ => univ_nonempty
    have h1 := aux_sym_189 ψ (aux_sym_5829 node fun _ => (univ : Finset Unit)) (Sum.inl ∘ pos)
    simp only [Nat.cast_one, one_mul, card_univ, Fintype.card_unique, Real.log_one, mul_zero, sum_const_zero,
      add_zero] at this
    exact le_trans (le_add_of_nonneg_right h1) this
  · have := val 0 (aux_sym_8984 := finsetDef_301 b) fun b' => ⟨false, by unfold finsetDef_301; split_ifs <;> simp⟩
    rw [Nat.cast_zero, zero_mul, zero_mul, zero_add, zero_add,
      sum_eq_single b (fun b' _ hb => by simp [finsetDef_301, hb]) (by simp)] at this
    rw [AuxNs5882.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (aux_le_lem_8051 ψ (aux_eq_lem_15665 node (Sum.inl ∘ pos) b)).trans (this.trans_eq (by simp [finsetDef_301]))

end aux_sym_4249.AuxNs65.AuxNs6390
