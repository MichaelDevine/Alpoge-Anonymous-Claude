import Proofs.MatrixLinear.LTMatrixLinearIff

set_option autoImplicit false
noncomputable section
namespace PureShimura.LT
open Matrix PureShimura.Lie LieAlgebra LieModule LieSubalgebra Finset
open PureShimura.E (matrix_mem_lem_14 val_prod_le_lem)

theorem core_arithmetic_eq_lem_18274 (tensor_liouville_eq_lem_910 : IsMatrixExistsPred228) (finrankDef_12 : ArtinGaloisStruct8) : E.IsPolynomialRingsIffPred30 := by
  intro 𝔤 _ _ _ _ H r b 𝔰 _ _ _ _ H' r' b' f 𝓜 linear_recurrence_eq_lem_96 IsAbsSumIffPred2 hM ⟨x₀, m₀, c₀⟩ matrixDef_160
  classical
  have artin_galois_mem_lem_526 := submodule_inj_eq_lem_2 linear_recurrence_eq_lem_96
  replace IsAbsSumIffPred2 : ∀ z ∈ H', f z ∈ H := fun z m => IsAbsSumIffPred2 ⟨z, m, rfl⟩
  have := b.isLieAbelian_cartan
  have matrixLinearDef_184 : ∀ x ∈ H, ∀ y ∈ H, ⁅x, y⁆ = 0 := fun x u y v => congrArg Subtype.val (trivial_lie_zero H H ⟨x, u⟩ ⟨y, v⟩)
  obtain ⟨I, _, B, w, W⟩ := MatrixLinearStruct62 b
  obtain ⟨J, _, B', w', W'⟩ := MatrixLinearStruct62 b'
  choose z a using fun x : 𝓜 => linear_recurrence_exists_lem_100 (b' := b') artin_galois_mem_lem_526 (hM _ x.2).2.2 fun z m => matrixLinearDef_184 _ (hM _ x.2).1 _ (IsAbsSumIffPred2 z m)
  choose q witt_subspace_eq_lem_336 core_arithmetic_exists_lem_182 using fun x => (a x).min (b' := b') artin_galois_mem_lem_526 (hM _ x.2).2.1
  choose p p1 p2 using fun x : 𝓜 => MatrixLinearNs2194.min (b' := b) (f := LieHom.id) (z := ⟨x, (hM _ x.2).1⟩) (fun _ _ => id) (fun _ => rfl)
    (hM _ x.2).2.1
  replace matrixDef_160 : ¬ Ab b'.A (Set.range q) := fun ⟨ϖ, m, t⟩ => matrixDef_160 ⟨ϖ, m, fun μ ⟨x, k, l⟩ => t μ ⟨⟨x, k⟩, funext fun i =>
    Int.cast_injective (smul_left_injective ℂ ((map_ne_zero_iff f artin_galois_mem_lem_526).2 (b'.sl2 i).e_ne_zero) ((witt_subspace_eq_lem_336 ⟨x, k⟩ i ▸ ((a ⟨x, k⟩).coreArithmeticDef_570 i).1
      :).symm.trans ((l i).trans (Int.cast_smul_eq_zsmul ℂ _ _).symm)))⟩⟩
  have q0 : q ⟨x₀, m₀⟩ ≠ 0 := fun e => c₀ (matrix_linear_iff_lem_1120.2 fun y => (a ⟨x₀, m₀⟩ y).trans (by
    simp [W'.matrix_linear_eq_of_mvpoly_poly_lem_8 (x := z ⟨x₀, m₀⟩) fun i => by simp [witt_subspace_eq_lem_336 _ i, e]]))
  have p0 : p ⟨x₀, m₀⟩ ≠ 0 := fun e => c₀ ((show x₀ = 0 from congrArg Subtype.val (W.matrix_linear_eq_of_mvpoly_poly_lem_8 (x := ⟨x₀, (hM _ m₀).1⟩) fun i =>
    (p1 ⟨x₀, m₀⟩ i).trans (by simp [e]))) ▸ zero_mem _)
  have T' := polynomial_rings_eq_lem_72 ((tensor_liouville_eq_lem_910 _ _ _ (matrix_linear_eq_lem_4722 b') (Set.forall_mem_range.2 core_arithmetic_exists_lem_182) ⟨_, ⟨_, rfl⟩, q0⟩).resolve_left matrixDef_160)
  obtain ⟨N', h'⟩ := core_arithmetic_exists_lem_578 (matrix_linear_eq_lem_4722 b') T'.1
  have key : ∀ ϖ, IsMatrixLinearNeZeroPred30 b.A ϖ → ∃ x, q x ≠ 0 ∧ ¬ CoreArithmeticNs6 b.A ϖ (p x) := fun ϖ m => by_contra fun n => by
    obtain ⟨h_step_hyp_49572, l, k⟩ := tensor_liouville_le_lem_2 (b' := b') artin_galois_mem_lem_526 finrankDef_12 IsAbsSumIffPred2 (T'.2.1.choose 0) m
    have : ∀ x, CoreArithmeticNs6 b'.A h_step_hyp_49572 (q x) := fun x => (em (q x = 0)).elim (fun e _ _ _ _ => by simp [e]) fun e =>
      k _ _ _ _ (a x) (p1 x) (witt_subspace_eq_lem_336 x) (by_contra fun t => n ⟨x, e, t⟩)
    exact matrixDef_160 ⟨h_step_hyp_49572, ⟨l, h'.core_arithmetic_eq_lem_7544 (this _) q0⟩, Set.forall_mem_range.2 this⟩
  have sum_le_lem_288 : ¬ Ab b.A (Set.range p) := fun ⟨ϖ, m, t⟩ => (key ϖ m).elim fun x k => k.2 (t _ ⟨x, rfl⟩)
  have T := polynomial_rings_eq_lem_72 ((tensor_liouville_eq_lem_910 _ _ _ (matrix_linear_eq_lem_4722 b) (Set.forall_mem_range.2 p2) ⟨_, ⟨_, rfl⟩, p0⟩).resolve_left sum_le_lem_288)
  obtain ⟨N, h⟩ := core_arithmetic_exists_lem_578 (matrix_linear_eq_lem_4722 b) T.1
  obtain ⟨x, n, o⟩ : ∃ x, q x ≠ 0 ∧ (N (p x) (p x) = 1 ∨ (N (p x) (p x) ≤ 3 / 2 ∧ ∀ q, N q q ≤ 1 → q = 0) ∧
      Fintype.card (Fin r) ≤ 7 ∧ (b.A.map (Int.cast : ℤ → ZMod 2)).rank ≤ 6) := by
    obtain ⟨y, ϖ, e, e'⟩ | ⟨l, t, k⟩ := T.2.2.2
    · have u := h.IsMvpolyPolyCoeffNeZeroPred y ϖ
      rw [e, e', map_smul, LinearMap.smul_apply, two_smul] at u
      replace u : N ϖ ϖ = 1 := by push_cast at u; linarith
      exact (key ϖ ⟨fun z => by simp [z] at u, T.1.symm ▸ h.matrix_linear_eq_lem_7858 (u.trans_lt one_lt_two)⟩).imp fun x k =>
        ⟨k.1, .inl (h.polynomialRingsDef_92 u (p2 x) k.2)⟩
    · refine ⟨_, q0, .inr ⟨⟨(h.ArtinGaloisStruct2 t (p2 _)).elim (fun e => by linarith) fun e => ?_, fun v u => h.mvpoly_poly_eq_lem_20
        ((h.ArtinGaloisStruct2 t (h.matrix_linear_eq_lem_7858 (u.trans_lt one_lt_two))).elim Eq.le fun e => ?_)⟩, l, k⟩⟩ <;> push_cast at e <;> linarith [e.1, e.2]
  obtain ⟨⟨S, s1, s2⟩, y, core_arithmetic_le_lem_1694, y2⟩ := h'.core_arithmetic_exists_lem_1100 T' (core_arithmetic_exists_lem_182 x) n
  obtain ⟨F, E, e⟩ := IsCoreArithmeticEqPred10 artin_galois_mem_lem_526 h h' IsAbsSumIffPred2 W (a x) (p1 x) (witt_subspace_eq_lem_336 x) core_arithmetic_le_lem_1694 y2 (o.imp_right And.left)
  have complex_analytic_ne_zero_lem_6 : 6 ≤ Module.finrank ℂ ↥(f.range.toSubmodule ⊓ Module.End.eigenspace (LieAlgebra.ad ℂ 𝔤 x) 1) := by
    refine (s1.trans (card_le_card_of_surjOn (s := {j | w' j ⬝ᵥ q x = 1}) w' fun v m => (W'.ex (s2 v m).1).elim fun j e =>
      ⟨j, mem_filter.2 ⟨mem_univ j, e ▸ (s2 v m).2⟩, e⟩)).trans ?_
    rw [← Fintype.card_subtype, ← finrank_span_eq_card ((B'.linearIndependent.comp _ Subtype.val_injective).map' f.toLinearMap
      (LinearMap.ker_eq_bot.2 artin_galois_mem_lem_526))]
    exact Submodule.finrank_mono (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => ⟨f.mem_range_self _,
      Module.End.mem_eigenspace_iff.2 ((a x _).trans ((congrArg f (W'.norm_le_of_matrix_abs_lem_2 _ j)).trans (by
        rw [(witt_subspace_eq_lem_336 x).core_arithmetic_prop_lem_8, j.2, map_smul, Int.cast_one]; rfl)))⟩))
  refine ⟨T.1, (h'.core_arithmetic_le_of_card_lem_22 T').1.trans (finrank_submodule_card_eq_lem_4 b').ge, fun y m => (norm_sum_eq_lem_28 artin_galois_mem_lem_526 h h' W E fun i => matrixLinearDef_184 _ (IsAbsSumIffPred2 _ (b'.h' i).2) _ m).1,
    fun y k => (norm_sum_eq_lem_28 artin_galois_mem_lem_526 h h' W E fun i => k _ (b'.h' i).2).2, x, x.2, ?_⟩
  rcases o with o | o
  · obtain ⟨⟨t, k⟩, ν, m, l, l'⟩ := convexMeasureDef_648 artin_galois_mem_lem_526 h h' W E (p1 x) o (fun z => n (funext fun i => Int.cast_injective (α := ℂ)
      ((witt_subspace_eq_lem_336 x i).symm.trans (z ▸ E.ac _ _ _ (a x) (p1 x) i)))) (e o)
    refine ⟨ν, m, l, (Submodule.finrank_eq_zero.2 (eq_bot_iff.2 fun y u => ?_)).trans_lt (complex_analytic_ne_zero_lem_6.trans_lt' (by omega)), .inl ⟨⟨t, k⟩, l'⟩⟩
    exact (one_smul ℂ y).symm.trans ((Module.End.mem_eigenspace_iff.1 u.2).symm.trans (k ▸ (Submodule.mem_iInf _).1 u.1 t :))
  · obtain ⟨k, ν, m, l, l'⟩ := finrank_submodule_exists_of_card_zmod_lem artin_galois_mem_lem_526 h h' W E T' o.2.1 o.1.2 o.2.2 (p1 x)
    exact ⟨ν, m, l, k.trans_le complex_analytic_ne_zero_lem_6, .inr ⟨l', (finrank_submodule_card_eq_lem_4 b).trans_le o.2.1⟩⟩

end PureShimura.LT
