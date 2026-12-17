module

public import Proofs.Topology.FilterExpLog18

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs6390
set_option linter.unusedSectionVars false
variable {B P Z W V Z' W' V' A M : Type} {X : V → Type} {X' : V' → Type}
variable [Fintype B] [DecidableEq B] [Fintype Z] [Fintype W] [Fintype V] [DecidableEq V]
  [∀ v, Fintype (X v)] [Fintype Z'] [Fintype W'] [Fintype V'] [DecidableEq V']
  [∀ v, Fintype (X' v)] {G : ℝ}
variable [Fintype A] [DecidableEq A]

theorem aux_lem_32854 (T : AuxStruct302 B Z W V X) (y : V → P) (n m : ℕ) :
    aux_sym_7606 (auxDef_9584 (T.aux_sym_9569 n) (T.aux_sym_9569 m)) (Sum.elim y y) (T.aux_sym_9569 (n + m)) y :=
  (aux_lem_23280 _ _ y).trans <| aux_sym_7606.aux_sym_724 (Fin.appendEquiv n m) (Fin.appendEquiv n m)
    (g := fun a v => Fin.append (a v).1 (a v).2) (fun v a a' H => by simp only [H v rfl])
    fun z w x => by
      simp [AuxStruct302.aux_sym_6806, aux_sym_4249.aux_sym_6806, AuxStruct302.aux_sym_9569, Fin.prod_univ_add, Fin.appendEquiv]

theorem aux_lem_8409 (T : AuxStruct302 B Z W V X) (y : V → P) : aux_sym_7606 T y (T.aux_sym_9569 1) y :=
  aux_sym_7606.aux_sym_724 (Equiv.funUnique (Fin 1) Z).symm (fun w _ => w) (g := fun a v _ => a v)
    (fun v a a' H => by simp only [H v rfl]) fun z w x => by simp [AuxStruct302.aux_sym_9569]

theorem aux_sym_9249 {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (n : ℕ) : T.aux_sym_9569 n ≠ 0 := by
  obtain ⟨z, w, x, hx⟩ := aux_iff_lem_484.1 h0
  exact aux_iff_lem_484.2 ⟨fun b _ => z b, fun b _ => w b, fun v _ => x v,
    by simpa [AuxStruct302.aux_sym_9569] using pow_ne_zero n hx⟩

variable {P₀ : Type} {F : AuxStruct18 P₀} (h_step_41509 : 0 < G)
  (hG : ∀ (V : Type) [Fintype V] [DecidableEq V] (y : V → P₀), F.g y ≤ G)
include h_step_41509 hG

theorem aux_le_lem_8235 {J : Type} [Fintype J] (p₀ : P₀) {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0)
    (y : V → P₀ ⊕ J) (s : ℝ)
    (h : ∀ (n : ℕ) u θ φ, 0 < n → auxDef_4831 y φ → sumProdDef_15 y φ ((T.aux_sym_9569 n).aux_decl_17 u θ) ≠ 0 →
      F.val (aux_sym_2072 (sumProdDef_15 y φ ((T.aux_sym_9569 n).aux_decl_17 u θ)) (aux_sym_6542 p₀ y)) ≤ n * s) :
    ∃ ψ : AuxNs5882 (P₀ ⊕ J) B G, ψ.AuxNs652 F id Sum.inl ∧ ψ.val T y ≤ s := by
  let 𝒲 : Set (AuxNs12 (P₀ ⊕ J) B × ℝ) := Set.range fun n : ℕ =>
    (⟨_, _, _, _, T.aux_sym_9569 n, y⟩, n * s)
  have hB : AuxNs377 F 𝒲 := by
    refine ⟨⟨_, ⟨0, rfl⟩, aux_sym_9249 h0 0, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩ _ ⟨m, rfl⟩
      exact ⟨_, ⟨n + m, rfl⟩, aux_lem_32854 T y n m, le_of_eq (by push_cast; ring)⟩
    · rintro _ ⟨n, rfl⟩ R hR hle
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · have h1 : aux_sym_7606 (T.aux_sym_9569 0) y (aux_sym_5205 B 1) (Empty.elim : Empty → P₀ ⊕ J) :=
          aux_sym_7606.aux_sym_724 (Equiv.ofUnique _ _) (fun _ => ()) (g := fun _ e => e.elim)
            (fun v => v.elim) fun _ _ _ => by simp [AuxStruct302.aux_sym_9569, aux_sym_5205, AuxStruct302.auxDef_12120]
        obtain ⟨u, θ, φ, -, -, hR'⟩ := aux_ne_zero_lem_997 F p₀ (aux_sym_7606.trans hle h1) hR
        exact hR'.trans ((F.aux_sym_10984 _ _ fun u => u.elim).le.trans (by simp))
      · obtain ⟨u, θ, φ, hφ, aux_sym_8036, hR'⟩ := aux_ne_zero_lem_997 F p₀ hle hR
        exact hR'.trans (h n u θ φ hn hφ aux_sym_8036)
  obtain ⟨ψ, hψ, hb⟩ := aux_lem_20466 p₀ h_step_41509 hG hB
  exact ⟨ψ, hψ, (aux_le_lem_8051 ψ (aux_lem_8409 T y)).trans (by simpa using hb _ ⟨1, rfl⟩ (aux_sym_9249 h0 1))⟩

omit h_step_41509 hG in
theorem aux_eq_lem_11246 (y : V → P₀) (φ : Empty → (∀ v, X v) → ℚ) (S : (∀ v, X v) → ℚ) :
    sumProdDef_15 (Sum.inl ∘ y) φ S = S := by
  funext x
  rw [sumProdDef_15, Fintype.sum_eq_single x fun x' hx' => if_neg fun H => hx' (funext fun v => H v rfl),
    if_pos fun _ _ => rfl]
  simp

omit h_step_41509 hG in
theorem of_finset_lem_68 {M' : Type} [Fintype M] [Fintype M'] (T : AuxStruct302 B Z W V X) (y : V → P)
    (node : A → B) (pos : A → P) (n m : ℕ) (aux_sym_8984 : B → Finset M) (h_step_20529 : B → Finset M') :
    aux_sym_7606 (auxDef_9584 ((T.aux_sym_9569 n).finsetDef_10 node aux_sym_8984) ((T.aux_sym_9569 m).finsetDef_10 node h_step_20529))
      (Sum.elim (Sum.elim y pos) (Sum.elim y pos))
      ((T.aux_sym_9569 (n + m)).finsetDef_10 node fun b => aux_sym_8984 b ×ˢ h_step_20529 b) (Sum.elim y pos) := by
  refine (((of_finset_lem_144 _ node aux_sym_8984 _).aux_lem_5790.trans
    (of_finset_lem_144 _ node h_step_20529 _).aux_lem_12725).trans
    (aux_sym_7606.aux_sym_724 (.prodProdProdComm ..) (Equiv.prodProdProdComm ..)
      (g := fun x => aux_sym_229 (aux_sym_229 (fun v => x (.inl (.inl v))) fun v => x (.inr (.inl v)))
        (aux_sym_229 (fun a => x (.inl (.inr a))) fun a => x (.inr (.inr a)))) (fun p x x' H => ?_)
      fun z w x => ?_)).trans ((aux_lem_32854 T y n m).aux_lem_5790.trans
      ((((aux_lem_23280 _ _ pos).trans (of_finset_lem_117 node pos aux_sym_8984 h_step_20529).2).aux_lem_12725).trans
        (of_finset_lem_98 _ node _ _)))
  · rcases p with (v | v) | (v | v)
    exacts [H (.inl (.inl v)) rfl, H (.inr (.inl v)) rfl, H (.inl (.inr v)) rfl,
      H (.inr (.inr v)) rfl]
  · simp only [auxDef_9584, aux_decl_828, aux_eq_lem_3366, aux_eq_lem_7849, Equiv.prodProdProdComm_apply]
    exact mul_mul_mul_comm ..

theorem aux_le_lem_4574 [Nonempty V] {T : AuxStruct302 B Z W V X} (h0 : T ≠ 0) (y : V → P₀)
    (node : A → B) (pos : A → P₀) (s : ℝ) (r : B → ℝ)
    (h : ∀ n : ℕ, auxDef_13636 F (T.aux_sym_9569 n) y node pos (n * s) r) :
    ∃ ψ : AuxNs5882 P₀ B G, ψ.AuxNs652 F id id ∧ ψ.val T y ≤ s ∧
      ∀ b, ψ.I b (fun a : {a // node a = b} => pos a) ≤ r b := by
  have p₀ : P₀ := y (Classical.arbitrary V)
  have aux_sym_8036 : ∀ n (M : Type) [Fintype M] (aux_sym_8984 : B → Finset M), (∀ b, (aux_sym_8984 b).Nonempty) →
      (T.aux_sym_9569 n).finsetDef_10 node aux_sym_8984 ≠ 0 := fun n M _ aux_sym_8984 hM =>
    (of_finset_lem_98 _ _ _ (Sum.elim y pos)).aux_sym_356
      (aux_ne_zero_lem_534 (aux_sym_9249 h0 n) (ne_zero_of_finset_lem_20 node hM))
  let 𝒲 : Set (AuxNs12 (P₀ ⊕ Empty) B × ℝ) := {w | ∃ (n : ℕ) (M : Type) (_ : Fintype M)
    (aux_sym_8984 : B → Finset M), (∀ b, (aux_sym_8984 b).Nonempty) ∧ w = (⟨_, _, _, _, (T.aux_sym_9569 n).finsetDef_10 node aux_sym_8984,
      Sum.elim (Sum.inl ∘ y) (Sum.inl ∘ pos)⟩, n * s + ∑ b, r b * Real.log (aux_sym_8984 b).card)}
  have hB : AuxNs377 F 𝒲 := by
    refine ⟨⟨_, ⟨0, Unit, inferInstance, fun _ => univ, fun _ => univ_nonempty, rfl⟩,
      aux_sym_8036 0 Unit _ fun _ => univ_nonempty, by simp⟩, ?_, ?_⟩
    · rintro _ ⟨n, M, _, aux_sym_8984, hM, rfl⟩ _ ⟨m, M', _, h_step_20529, hM', rfl⟩
      refine ⟨_, ⟨n + m, M × M', inferInstance, fun b => aux_sym_8984 b ×ˢ h_step_20529 b,
        fun b => (hM b).product (hM' b), rfl⟩, of_finset_lem_68 T _ node _ n m aux_sym_8984 h_step_20529, le_of_eq ?_⟩
      have hl : ∀ b, Real.log (aux_sym_8984 b ×ˢ h_step_20529 b).card =
          Real.log (aux_sym_8984 b).card + Real.log (h_step_20529 b).card := fun b => by
        rw [card_product, Nat.cast_mul, Real.log_mul (by exact_mod_cast (hM b).card_pos.ne')
          (by exact_mod_cast (hM' b).card_pos.ne')]
      simp only [hl, mul_add, sum_add_distrib]
      push_cast
      ring
    · rintro _ ⟨n, M, _, aux_sym_8984, hM, rfl⟩ R hR hle
      rw [← Sum.comp_elim] at hle
      obtain ⟨u, θ, φ, -, hne', hR'⟩ := aux_ne_zero_lem_997 F p₀ hle hR
      rw [aux_eq_lem_11246] at hne' hR'
      exact hR'.trans (h n M aux_sym_8984 u θ hne')
  obtain ⟨ψ, hψ, hb⟩ := aux_lem_20466 p₀ h_step_41509 hG hB
  have key : ∀ (n : ℕ) (M : Type) [Fintype M] (aux_sym_8984 : B → Finset M), (∀ b, (aux_sym_8984 b).Nonempty) →
      n * ψ.val T (Sum.inl ∘ y) + ψ.val (aux_sym_5829 node aux_sym_8984) (Sum.inl ∘ pos) ≤
        n * s + ∑ b, r b * Real.log (aux_sym_8984 b).card := by
    intro n M _ aux_sym_8984 hM
    have := hb _ ⟨n, M, inferInstance, aux_sym_8984, hM, rfl⟩ (aux_sym_8036 n M aux_sym_8984 hM)
    rwa [aux_lem_24248 ψ (of_finset_lem_144 _ _ _ _) (of_finset_lem_98 _ _ _ _),
      aux_eq_lem_10557 ψ (aux_sym_9249 h0 n) (ne_zero_of_finset_lem_20 node hM), pow ψ] at this
  refine ⟨ψ.aux_sym_254 Sum.inl, hψ, ?_, fun b => ?_⟩
  · have := key 1 Unit (fun _ => univ) fun _ => univ_nonempty
    simp at this
    exact (le_add_of_nonneg_right (aux_sym_189 ψ _ _)).trans this
  · have hs : ∑ b', r b' * Real.log (finsetDef_301 b b').card = r b * Real.log 2 := by
      rw [Fintype.sum_eq_single b fun b' hb' => by simp [finsetDef_301, hb']]
      simp [finsetDef_301]
    have := key 0 Bool (finsetDef_301 b) fun b' => by by_cases hb : b' = b <;> simp [finsetDef_301, hb]
    simp only [hs, Nat.cast_zero, zero_mul, zero_add] at this
    rw [AuxNs5882.I, div_le_iff₀ (Real.log_pos one_lt_two)]
    exact (aux_le_lem_8051 ψ (aux_eq_lem_15665 node _ b)).trans this

end aux_sym_4249.AuxNs65.AuxNs6390
