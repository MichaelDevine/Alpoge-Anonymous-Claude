import Proofs.Matrix.MatrixFinrankSubmoduleIff5

set_option autoImplicit false
noncomputable section
namespace aux_sym_6671.LT
open Matrix aux_sym_6671.Lie LieAlgebra LieModule LieSubalgebra Finset
open aux_sym_6671.E (aux_decl_497 aux_sym_5600)

theorem aux_sym_7902 (aux_sym_10417 : matrixDef_312) (aux_sym_5355 : auxDef_229) : E.auxDef_7525 := by
  intro 𝔤 _ _ _ _ H r b 𝔰 _ _ _ _ H' r' b' f 𝓜 aux_sym_1305 aux_sym_3413 hM ⟨x₀, m₀, c₀⟩ aux_sym_1652
  classical
  have aux_sym_4494 := injective_of_complex_lem_8 aux_sym_1305
  replace aux_sym_3413 : ∀ z ∈ H', f z ∈ H := fun z m => aux_sym_3413 ⟨z, m, rfl⟩
  have := b.isLieAbelian_cartan
  have aux_sym_1303 : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0 := fun x u y v => congrArg Subtype.val (trivial_lie_zero H H ⟨x, u⟩ ⟨y, v⟩)
  obtain ⟨I, _, B, w, W⟩ := complex_exists_lem_5 b
  obtain ⟨J, _, B', w', W'⟩ := complex_exists_lem_5 b'
  choose z a using fun x : 𝓜 => aux_lem_24774 (b' := b') aux_sym_4494 (hM _ x.2).2.2 fun z m => aux_sym_1303 _ (hM _ x.2).1 _ (aux_sym_3413 z m)
  choose q aux_sym_1323 aux_sym_1492 using fun x => (a x).min (b' := b') aux_sym_4494 (hM _ x.2).2.1
  choose p p1 p2 using fun x : 𝓜 => aux_sym_8442.min (b' := b) (f := LieHom.id) (z := ⟨x, (hM _ x.2).1⟩) (fun _ _ => id) (fun _ => rfl)
    (hM _ x.2).2.1
  replace aux_sym_1652 : ¬ Ab b'.A (Set.range q) := fun ⟨ϖ, m, t⟩ => aux_sym_1652 ⟨ϖ, m, fun μ ⟨x, k, l⟩ => t μ ⟨⟨x, k⟩, funext fun i =>
    Int.cast_injective (smul_left_injective ℂ ((map_ne_zero_iff f aux_sym_4494).2 (b'.sl2 i).e_ne_zero) ((aux_sym_1323 ⟨x, k⟩ i ▸ ((a ⟨x, k⟩).aux_sym_2110 i).1
      :).symm.trans ((l i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm)))⟩⟩
  have q0 : q ⟨x₀, m₀⟩ ≠ 0 := fun e => c₀ (aux_iff_lem_1823.2 fun y => (a ⟨x₀, m₀⟩ y).trans (by
    simp [W'.aux_lem_361 (x := z ⟨x₀, m₀⟩) fun i => by simp [aux_sym_1323 _ i, e]]))
  have p0 : p ⟨x₀, m₀⟩ ≠ 0 := fun e => c₀ ((show x₀ = 0 from congrArg Subtype.val (W.aux_lem_361 (x := ⟨x₀, (hM _ m₀).1⟩) fun i =>
    (p1 ⟨x₀, m₀⟩ i).trans (by simp [e]))) ▸ zero_mem _)
  have T' := aux_decl_309 ((aux_sym_10417 _ _ _ (aux_sym_3842 b') (Set.forall_mem_range.2 aux_sym_1492) ⟨_, ⟨_, rfl⟩, q0⟩).resolve_left aux_sym_1652)
  obtain ⟨N', h'⟩ := aux_exists_lem_230 (aux_sym_3842 b') T'.1
  have key : ∀ ϖ, auxDef_6007 b.A ϖ → ∃ x, q x ≠ 0 ∧ ¬ AuxNs21 b.A ϖ (p x) := fun ϖ m => by_contra fun n => by
    obtain ⟨h_step_43885, l, k⟩ := aux_sym_81 (b' := b') aux_sym_4494 aux_sym_5355 aux_sym_3413 (T'.2.1.choose 0) m
    have : ∀ x, AuxNs21 b'.A h_step_43885 (q x) := fun x => (em (q x = 0)).elim (fun e _ _ _ _ => by simp [e]) fun e =>
      k _ _ _ _ (a x) (p1 x) (aux_sym_1323 x) (by_contra fun t => n ⟨x, e, t⟩)
    exact aux_sym_1652 ⟨h_step_43885, ⟨l, h'.aux_lem_9681 (this _) q0⟩, Set.forall_mem_range.2 this⟩
  have aux_sym_2268 : ¬ Ab b.A (Set.range p) := fun ⟨ϖ, m, t⟩ => (key ϖ m).elim fun x k => k.2 (t _ ⟨x, rfl⟩)
  have T := aux_decl_309 ((aux_sym_10417 _ _ _ (aux_sym_3842 b) (Set.forall_mem_range.2 p2) ⟨_, ⟨_, rfl⟩, p0⟩).resolve_left aux_sym_2268)
  obtain ⟨N, h⟩ := aux_exists_lem_230 (aux_sym_3842 b) T.1
  obtain ⟨x, n, o⟩ : ∃ x, q x ≠ 0 ∧ (N (p x) (p x) = 1 ∨ (N (p x) (p x) ≤ 3 / 2 ∧ ∀ q, N q q ≤ 1 → q = 0) ∧
      Fintype.card (Fin r) ≤ 7 ∧ (b.A.map (Int.cast : ℤ → ZMod 2)).rank ≤ 6) := by
    obtain ⟨y, ϖ, e, e'⟩ | ⟨l, t, k⟩ := T.2.2.2
    · have u := h.aux_sym_638 y ϖ
      rw [e, e', map_smul, LinearMap.smul_apply, two_smul] at u
      replace u : N ϖ ϖ = 1 := by push_cast at u; linarith
      exact (key ϖ ⟨fun z => by simp [z] at u, T.1.symm ▸ h.aux_lem_18498 (u.trans_lt one_lt_two)⟩).imp fun x k =>
        ⟨k.1, .inl (h.aux_sym_825 u (p2 x) k.2)⟩
    · refine ⟨_, q0, .inr ⟨⟨(h.aux_decl_19 t (p2 _)).elim (fun e => by linarith) fun e => ?_, fun v u => h.aux_sym_256
        ((h.aux_decl_19 t (h.aux_lem_18498 (u.trans_lt one_lt_two))).elim Eq.le fun e => ?_)⟩, l, k⟩⟩ <;> push_cast at e <;> linarith [e.1, e.2]
  obtain ⟨⟨S, s1, s2⟩, y, aux_sym_2778, y2⟩ := h'.finset_le_lem_33 T' (aux_sym_1492 x) n
  obtain ⟨F, E, e⟩ := aux_sym_240 aux_sym_4494 h h' aux_sym_3413 W (a x) (p1 x) (aux_sym_1323 x) aux_sym_2778 y2 (o.imp_right And.left)
  have aux_sym_843 : 6 ≤ Module.finrank ℂ ↥(f.range.toSubmodule ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1) := by
    refine (s1.trans (card_le_card_of_surjOn (s := {j | w' j ⬝ᵥ q x = 1}) w' fun v m => (W'.ex (s2 v m).1).elim fun j e =>
      ⟨j, mem_filter.2 ⟨mem_univ j, e ▸ (s2 v m).2⟩, e⟩)).trans ?_
    rw [← Fintype.card_subtype, ← finrank_span_eq_card ((B'.linearIndependent.comp _ Subtype.val_injective).map' f.toLinearMap
      (LinearMap.ker_eq_bot.2 aux_sym_4494))]
    exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨f.mem_range_self _,
      Module.End.mem_eigenspace_iff.2 ((a x _).trans ((congrArg f (W'.aux_sym_7358 _ j)).trans (by
        rw [(aux_sym_1323 x).aux_sym_39, j.2, map_smul, Int.cast_one]; rfl)))⟩))
  refine ⟨T.1, (h'.finset_card_le_lem_89 T').1.trans (finrank_complex_eq_lem_23 b').ge, fun y m => (aux_sym_10648 aux_sym_4494 h h' W E fun i => aux_sym_1303 _ (aux_sym_3413 _ (b'.h' i).2) _ m).1,
    fun y k => (aux_sym_10648 aux_sym_4494 h h' W E fun i => k _ (b'.h' i).2).2, x, x.2, ?_⟩
  rcases o with o | o
  · obtain ⟨⟨t, k⟩, ν, m, l, l'⟩ := aux_sym_8043 aux_sym_4494 h h' W E (p1 x) o (fun z => n (funext fun i => Int.cast_injective (α := ℂ)
      ((aux_sym_1323 x i).symm.trans (z ▸ E.ac _ _ _ (a x) (p1 x) i)))) (e o)
    refine ⟨ν, m, l, (Submodule.finrank_eq_zero.2 (eq_bot_iff.2 fun y u => ?_)).trans_lt (aux_sym_843.trans_lt' (by omega)), .inl ⟨⟨t, k⟩, l'⟩⟩
    exact (one_smul ℂ y).symm.trans ((Module.End.mem_eigenspace_iff.1 u.2).symm.trans (k ▸ (Submodule.mem_iInf _).1 u.1 t :))
  · obtain ⟨k, ν, m, l, l'⟩ := aux_sym_8294 aux_sym_4494 h h' W E T' o.2.1 o.1.2 o.2.2 (p1 x)
    exact ⟨ν, m, l, k.trans_le aux_sym_843, .inr ⟨l', (finrank_complex_eq_lem_23 b).trans_le o.2.1⟩⟩

end aux_sym_6671.LT
