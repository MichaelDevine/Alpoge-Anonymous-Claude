import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly119
import Proofs.IntermediateField.IntermediateFieldDerivationMatrix
import Proofs.IntermediateField.IntermediateFieldDerivationSubmoduleIff3
set_option autoImplicit false

noncomputable section
namespace AuxNs2186.AuxNs1190.C
open IntermediateField Set aux_sym_9017 AuxNs2186.C
open AuxNs5946 (aux_sym_7787)
variable {k K : Type} [Field k] [CharZero k] [Field K] [Algebra k K] {n w m : ℕ} {z : Fin n → K} {D : Fin n → Derivation k K K} {μ : ValuationSubring K → ℕ}

theorem aux_lem_9216 {U V : Set K} (h : U ⊆ V) (a : auxDef_3098 k U) : auxDef_3098 k V := AuxNs4671.aux_sym_5205 one_ne_zero (fun g q => (one_mul g).symm ▸ h q) a

theorem mid (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_3605 : AuxNs2186.C.auxDef_5469) (all : AuxNs2186.C.auxDef_12427) (aux_sym_3849 : AuxNs2186.C.cardDef_9) [Algebra aux_sym_7787 k] (aux_sym_4243 : AuxStruct153 z D) (aux_sym_3431 : AuxNs360 k K) (p : ∀ O, 0 < μ O)
    (lw : Lw D μ w) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : auxDef_3098 k (aux_sym_6930 D μ m : Set K) := by
  obtain ⟨aux_sym_6643, y, g, ty, aux_sym_6713, h⟩ := lw
  obtain ⟨k₁, K₁, A, fr, f₁, f₂, h_step_45994⟩ := aux_decl_200 aux_sym_7787 aux_sym_4243.fg aux_sym_3431 (((finite_range z).union (finite_range y)).insert g)
  have := aux_sym_7755 aux_sym_7787 k₁
  obtain ⟨z₁, rfl⟩ : ∃ z₁ : Fin n → K₁, K₁.val ∘ z₁ = z := ⟨fun i => ⟨z i, A _ (.inr (.inl ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨y₁, rfl⟩ : ∃ y₁ : Fin n → K₁, K₁.val ∘ y₁ = y := ⟨fun i => ⟨y i, A _ (.inr (.inr ⟨i, rfl⟩))⟩, rfl⟩
  obtain ⟨g₁, rfl⟩ : ∃ g₁ : K₁, K₁.val g₁ = g := ⟨⟨g, A _ (.inl rfl)⟩, rfl⟩
  obtain ⟨D₁, h_step_3780, -⟩ := (aux_sym_7649 k₁ K₁ f₂ (Fin n) z₁ ((aux_decl_19 fr z₁).2 aux_sym_4243.tb)).1
  obtain ⟨b, aux_sym_3389, aux_sym_8407⟩ : ∃ b : Option (Fin n) → K₁, b none = g₁ * 1 ∧ ∀ i, b (some i) = g₁ * y₁ i := ⟨fun o => g₁ * o.elim 1 y₁, rfl, fun _ => rfl⟩
  obtain ⟨kl, up⟩ := (aux_sym_3605 k₁ k K K₁ K₁.val h_step_45994 fr (Fin n) z₁ D₁ D h_step_3780 aux_sym_4243).2 _ b μ w aux_sym_6643 p (by
    rintro (_ | i)
    · rw [aux_sym_3389, map_mul, map_one]
      exact h 1 (.inl rfl)
    · rw [aux_sym_8407, map_mul]
      exact h _ (.inr ⟨i, rfl⟩))
  obtain ⟨aux_sym_4494, mem⟩ := (aux_sym_10921 k₁ K₁ f₂ (Fin n) z₁ D₁ h_step_3780).2.1 _ b w aux_sym_6643
  have p₁ : ∀ O, 0 < aux_sym_9404 D₁ w b O := fun O => one_pos.trans_le (le_max_left _ _)
  obtain ⟨l, h_step_35810, h_step_32587⟩ := all n k₁ K₁ f₂ (Fin n) z₁ D₁ h_step_3780 _ w f₁ False.elim (Fintype.card_fin n) p₁ aux_sym_4494 ⟨aux_sym_6643, y₁, g₁, (aux_decl_19 fr y₁).2 ty, fun e => aux_sym_6713 (by rw [e, map_zero]), by
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact aux_sym_3389 ▸ mem kl none
    · exact aux_sym_8407 i ▸ mem kl (some i)⟩
  refine aux_lem_9216 (Submodule.span_le.2 ?_) (AuxNs4671.up K₁.val fr.1 (aux_sym_3849 k₁ K₁ f₂ (Fin n) z₁ D₁ h_step_3780 _ l f₁ p₁ h_step_32587 m (by rw [Fintype.card_fin]; exact aux_sym_373 n _ m l rfl h_step_35810 hm)))
  rintro _ ⟨a, q, rfl⟩
  exact up m a q

theorem top (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_3605 : AuxNs2186.C.auxDef_5469) (all : AuxNs2186.C.auxDef_12427) (aux_sym_3849 : AuxNs2186.C.cardDef_9) (aux_sym_4243 : AuxStruct153 z D) (aux_sym_3431 : AuxNs360 k K) (p : ∀ O, 0 < μ O)
    (aux_sym_4494 : aux_sym_929 k μ) (lw : Lw D μ w) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : auxDef_3098 k (aux_sym_6930 D μ m : Set K) := by
  obtain ⟨aux_sym_6643, y, G, ty, aux_sym_4746, hG⟩ := lw
  obtain ⟨F, _, _, ⟨_⟩⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra k F), Nonempty (Algebra aux_sym_7787 F) := by
    have : Algebra.IsAlgebraic ℚ aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
    exact ⟨AlgebraicClosure k, inferInstance, inferInstance, ⟨(IsAlgClosed.lift : aux_sym_7787 →ₐ[ℚ] AlgebraicClosure k).toRingHom.toAlgebra⟩⟩
  have := aux_sym_7755 k F
  obtain ⟨L, _, _, _, _, j, fr⟩ := aux_sym_4751.2 k K aux_sym_4243.fg F
  obtain ⟨D', h_step_34112, -⟩ := (aux_sym_7649 F L (AuxNs3543.aux_lem_3165 j fr.1 aux_sym_4243.fg) (Fin n) _ ((aux_decl_19 fr z).1 aux_sym_4243.tb)).1
  obtain ⟨ν, p', u⟩ : ∃ ν : ValuationSubring L → ℕ, (∀ O, 0 < ν O) ∧ ∀ m, aux_sym_6930 D' ν m = Submodule.span F (j '' aux_sym_6930 D μ m) :=
    ⟨pull μ j.toRingHom, fun O => by
      unfold pull
      split_ifs
      exacts [one_pos, p _], fun m => (aux_sym_3605 k F L K j aux_sym_3431 fr (Fin n) z D D' aux_sym_4243 h_step_34112).1 μ m aux_sym_4494⟩
  have t := mid (w := w) aux_sym_7649 aux_sym_10921 aux_sym_3605 all aux_sym_3849 h_step_34112 (aux_sym_4751.1 k F L K j aux_sym_4243.fg aux_sym_3431 fr).1 p' ⟨aux_sym_6643, j ∘ y, j G, (aux_decl_19 fr y).1 ty, (map_ne_zero j).2 aux_sym_4746, by
      rw [u]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact Submodule.subset_span ⟨_, hG 1 (.inl rfl), by rw [mul_one, mul_one]⟩
      · exact Submodule.subset_span ⟨_, hG _ (.inr ⟨i, rfl⟩), map_mul j G (y i)⟩⟩ hm
  rw [u] at t
  exact AuxNs4671.aux_decl_44 j (aux_sym_4751.1 k F L K j aux_sym_4243.fg aux_sym_3431 fr).2.1 t

attribute [local irreducible] aux_sym_6930
theorem aux_sym_208 (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_4243 : AuxStruct153 z D) {g : K} : g ∈ aux_sym_6930 D μ m ↔ aux_sym_1905 D μ m (fun _ => 1) g := ((aux_sym_10921 k K aux_sym_4243.fg (Fin n) z D aux_sym_4243).1 μ m).1 g

theorem aux_sym_138 (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_4243 : AuxStruct153 z D) : AuxNs2186.AuxNs6091.aux_sym_6290 D μ m = adjoin k {a | ∃ g ∈ aux_sym_6930 D μ m, ∃ g' ∈ aux_sym_6930 D μ m, a = g / g'} := by
  simp only [AuxNs2186.AuxNs6091.aux_sym_6290, aux_decl_349, aux_sym_208 aux_sym_10921 aux_sym_4243, exists_and_left]

theorem aux_lem_2609 (aux_sym_7975 : aux_sym_9017.submoduleDef_7) (aux_sym_4243 : AuxStruct153 z D) {a b : K} (p : aux_sym_1905 D μ 0 (fun _ => 1) a) (q : aux_sym_1905 D μ 0 (fun _ => 1) b) : aux_sym_1905 D μ 0 (fun _ => 1) (a * b) := by
  have := ((aux_sym_7975 k K aux_sym_4243.fg (Fin n) z D aux_sym_4243 μ 0 fun _ => 1).2.2 a p).1 0 (fun _ => 1) b q
  rw [add_zero] at this
  exact fun O o π u => (this O o π u).mono (mul_one 1).le

theorem aux_sym_27 (aux_sym_5807 : aux_sym_9017.AuxNs4880) (aux_sym_7975 : aux_sym_9017.submoduleDef_7) (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_4243 : AuxStruct153 z D) {T : Finset K} (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) (lw : Lw D μ w) :
    ∃ ν v, (∀ O, 0 < ν O) ∧ aux_sym_929 k ν ∧ Lw D ν v ∧ ∀ m, aux_sym_6930 D ν m ≤ aux_sym_6930 D μ m := by
  obtain ⟨aux_sym_7933, y, g, ty, aux_sym_6713, h⟩ := lw
  obtain ⟨v, aux_sym_6643, G, aux_sym_4746, hG⟩ := aux_sym_35 aux_sym_7975 aux_sym_5807 aux_sym_4243 hT aux_sym_7933 ty aux_sym_6713 fun a q => (aux_sym_208 aux_sym_10921 aux_sym_4243).1 (h a q)
  obtain ⟨ν, h_step_26797⟩ : ∃ ν : ValuationSubring K → ℕ, (fun O => if μ O = 0 then v else μ O) = ν := ⟨_, rfl⟩
  have aux_sym_5336 : ∀ O, 0 < ν O ∧ (μ O = 0 ∨ ν O = μ O) := fun O => by
    rw [← h_step_26797]
    beta_reduce
    split_ifs with c
    exacts [⟨aux_sym_6643, .inl c⟩, ⟨Nat.pos_of_ne_zero c, .inr rfl⟩]
  rw [h_step_26797] at hG
  exact ⟨ν, v, fun O => (aux_sym_5336 O).1, ⟨T, fun O _ c => ((aux_sym_5336 O).2.resolve_left ((hT O c).trans_ne one_ne_zero)).trans (hT O c)⟩, ⟨aux_sym_6643, y, G, ty, aux_sym_4746, fun a q => (aux_sym_208 aux_sym_10921 aux_sym_4243).2 (hG a q)⟩,
    fun m a q => (aux_sym_208 aux_sym_10921 aux_sym_4243).2 (((aux_sym_7975 k K aux_sym_4243.fg (Fin n) z D aux_sym_4243 ν m fun _ => 1).2.2 a ((aux_sym_208 aux_sym_10921 aux_sym_4243).1 q)).2.1 (fun _ => 1) μ
      fun O => ⟨le_rfl, (aux_sym_5336 O).2.imp_right fun c => ⟨(aux_sym_5336 O).1, c.le⟩⟩)⟩

theorem low (aux_sym_7975 : aux_sym_9017.submoduleDef_7) (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_4243 : AuxStruct153 z D) (aux_sym_3431 : AuxNs360 k K) (aux_sym_4494 : aux_sym_929 k μ) (al : Algebra.IsAlgebraic (AuxNs2186.AuxNs6091.aux_sym_6290 D μ w) K) :
    Lw D μ w ∨ ∀ E : IntermediateField k K, E = ⊤ := by
  rw [aux_sym_138 aux_sym_10921 aux_sym_4243] at al
  obtain ⟨-, a, -, c⟩ := (aux_sym_10921 k K aux_sym_4243.fg (Fin n) z D aux_sym_4243).1 μ w
  rcases w.eq_zero_or_pos with rfl | aux_sym_7933
  · exact .inr (triv aux_sym_3431 al (.inr ⟨a aux_sym_4494, fun a p b q => (aux_sym_208 aux_sym_10921 aux_sym_4243).2 (aux_lem_2609 aux_sym_7975 aux_sym_4243 ((aux_sym_208 aux_sym_10921 aux_sym_4243).1 p) ((aux_sym_208 aux_sym_10921 aux_sym_4243).1 q))⟩))
  · exact (Classical.em (aux_sym_6930 D μ w = ⊥)).elim (fun n0 => .inr (triv aux_sym_3431 al (.inl n0))) fun n0 => .inl (c aux_sym_7933 n0 al)

theorem aux_lem_9914 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_5807 : aux_sym_9017.AuxNs4880) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (aux_sym_7975 : aux_sym_9017.submoduleDef_7) (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_3605 : AuxNs2186.C.auxDef_5469) (all : AuxNs2186.C.auxDef_12427) (aux_sym_3849 : AuxNs2186.C.cardDef_9) (aux_sym_4243 : AuxStruct153 z D) (aux_sym_3431 : AuxNs360 k K)
    {T : Finset K} (hT : ∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) (al : Algebra.IsAlgebraic (AuxNs2186.AuxNs6091.aux_sym_6290 D μ w) K) (hm : 2 ^ 2 ^ (n + 12) ≤ m) : AuxNs2186.AuxNs6091.aux_sym_6290 D μ m = ⊤ := by
  rcases low aux_sym_7975 aux_sym_10921 aux_sym_4243 aux_sym_3431 ⟨T, fun O _ => hT O⟩ al with lw | t
  · obtain ⟨ν, v, a, b, c, d⟩ := aux_sym_27 aux_sym_5807 aux_sym_7975 aux_sym_10921 aux_sym_4243 hT lw
    have g := aux_lem_9216 (SetLike.coe_subset_coe.2 (d m)) (top aux_sym_7649 aux_sym_4751 aux_sym_10921 aux_sym_3605 all aux_sym_3849 aux_sym_4243 aux_sym_3431 a b c hm)
    rw [aux_sym_138 aux_sym_10921 aux_sym_4243]
    simpa only [auxDef_3098, SetLike.mem_coe] using g
  · exact t _

omit [CharZero k] in
theorem aux_sym_288 (fg : (⊤ : IntermediateField k K).FG) (aux_sym_3795 : IsTranscendenceBasis k z) (du : (Matrix.of fun i j => D i (z j)) = 1) : AuxStruct153 z D :=
  ⟨fg, aux_sym_3795, fun a b => by rw [← Matrix.one_apply, ← du, Matrix.of_apply]⟩

theorem aux_sym_5862 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (aux_sym_5807 : aux_sym_9017.AuxNs4880) (aux_sym_4751 : aux_sym_9017.auxDef_5391) (aux_sym_7975 : aux_sym_9017.submoduleDef_7) (aux_sym_10921 : AuxNs2186.C.auxDef_8799) (aux_sym_3605 : AuxNs2186.C.auxDef_5469) (all : AuxNs2186.C.auxDef_12427) (aux_sym_3849 : AuxNs2186.C.cardDef_9) : AuxNs2186.C.aux_sym_6501 := by
  intro n k K _ _ _ _ z D fg aux_sym_3431 aux_sym_3795 du μ T hT hl m hm
  obtain ⟨l, al⟩ := hl
  refine aux_lem_9914 aux_sym_7649 aux_sym_5807 aux_sym_4751 aux_sym_7975 aux_sym_10921 aux_sym_3605 all aux_sym_3849 (aux_sym_288 fg aux_sym_3795 du) aux_sym_3431 hT al (le_of_eq_of_le ?_ (ge_iff_le.1 hm))
  with_reducible_and_instances rfl

end AuxNs2186.AuxNs1190.C
