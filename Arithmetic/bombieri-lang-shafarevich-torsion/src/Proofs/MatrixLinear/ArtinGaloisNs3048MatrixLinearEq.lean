import Proofs.MatrixLinear.CanonicalHeightsArtinGaloisNs220
import Proofs.ArtinGalois.ArtinGaloisNs3048ArtinGaloisLe
set_option autoImplicit false

namespace CanonicalHeights.P.ArtinGaloisNs3048
open Matrix
variable {ι T G : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup G] {x : T → ι → Q} {L : CoreArithmeticNs1810 ι}
theorem matrix_linear_eq_lem_2250 (c : MatrixLinearStruct4 x L) (φ : G →+ T) : MatrixLinearStruct4 (fun a => x (φ a)) L := ⟨fun _ => c.ne _, fun a b => by
  rw [map_add, map_sub]
  exact c.add _ _⟩
theorem core_arithmetic_le_lem (c : MatrixLinearStruct4 x L) (s : Q →+* Q) : MatrixLinearStruct4 (fun a => s ∘ x a) (L.map s) := ⟨fun a e => c.ne a (funext fun i => (map_eq_zero s).1 (congrFun e i)), fun a b => by
  obtain ⟨r, abelianHeightsDef_526, e⟩ := c.add a b
  refine ⟨s r, (map_ne_zero s).2 abelianHeightsDef_526, funext fun p => ?_⟩
  have u : sum_iff_lem_44 (prod_eq_lem_2 2 (s ∘ x a)) (prod_eq_lem_2 2 (s ∘ x b)) = s ∘ sum_iff_lem_44 (prod_eq_lem_2 2 (x a)) (prod_eq_lem_2 2 (x b)) := funext fun w => by simp only [sum_iff_lem_44, prod_eq_lem_2, Function.comp_apply, map_mul, map_prod]
  refine (congrArg (fun z => (L.map s *ᵥ z) p) u).trans ((RingHom.map_mulVec s L _ p).symm.trans ((congrArg s (congrFun e p)).trans ?_))
  simp only [sum_iff_lem_44, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul]⟩
theorem norm_integral_eq_of_measurable_lem {k : ArtinGaloisNs220} {z : ι → Q} (n : z ≠ 0) (h : ArtinGaloisNs2824 k z) : ∃ y o, ArtinGaloisNs846 k y ∧ ConvexMeasureNs1122 z y ∧ y o = 1 := by
  obtain ⟨y, i, c, c0, rfl⟩ := h
  obtain ⟨o, u⟩ := Function.ne_iff.1 (right_ne_zero_of_smul n)
  exact ⟨(y o)⁻¹ • y, o, fun l => mul_mem (inv_mem (i o)) (i l), ⟨c * y o, mul_ne_zero c0 u, by rw [smul_smul, mul_inv_cancel_right₀ u]⟩, inv_mul_cancel₀ u⟩
theorem hb (hk : IsMatrixLinearExistsPred430) {y : ι → Q} {o : ι} (e : y o = 1) (s : Q →+* Q) : ht (mvpoly_poly_eq_lem (sum_iff_lem_44 y (s ∘ y))) ≤ 2 * ht y := by
  have e' : (s ∘ y) o = 1 := (congrArg s e).trans (map_one s)
  refine ((hk _ _ (sum_iff_lem_44 y (s ∘ y)) _).2.2.2.2.2.1 fun j => .inr ?_).trans_eq ?_
  · cases j with
    | none => exact ⟨(o, o), 1, .one, ((one_mul _).trans ((congrArg₂ (· * ·) e e').trans (one_mul 1))).symm⟩
    | some j => exact ⟨j, 1, .one, (one_mul _).symm⟩
  · rw [(hk _ _ y (s ∘ y)).2.2.2.1 (Function.ne_iff.2 ⟨o, e.trans_ne one_ne_zero⟩) (Function.ne_iff.2 ⟨o, e'.trans_ne one_ne_zero⟩), (hk _ _ y y).2.2.1, two_mul]
theorem matrix_linear_le_lem_4 (idealDef_134 : IsMatrixLinearLePred100) {c R : ℕ} (l : c + 5 ≤ R) : ∃ B : ℕ, 9 ≤ B ∧ absDef_436 1 R ≤ B ∧ absDef_436 1 (R * R) ≤ B ∧ absDef_436 3 R ≤ B ∧ ((2 * 1 + 1) ^ c * (2 * 1 + 1) ^ c) ^ 2 ≤ B ∧ B ^ 4 ≤ absDef_436 5 R := by
  obtain ⟨t1, t2, matrix_linear_le_lem_2088, matrix_linear_lt_lem_352, -⟩ := idealDef_134
  have a := t2 3 R
  have b := t1 1 3 R R (by omega) le_rfl
  have r : R * R ≤ absDef_436 1 R := (sq R).ge.trans ((tensorPower (by omega) (Nat.le_mul_self R |>.trans' (by omega))).trans (matrix_linear_le_lem_2088 0 R R ((Nat.le_add_right _ _).trans (t2 0 R))))
  have d := (t1 1 1 _ _ le_rfl r).trans (matrix_linear_lt_lem_352 1 1 R)
  have e := (matrix_linear_le_lem_2088 3 R _ le_rfl).trans (t1 4 5 R R (by omega) le_rfl)
  replace d : absDef_436 1 (R * R) ≤ absDef_436 3 R := d
  generalize absDef_436 3 R = A at a b d e
  generalize absDef_436 5 R = E at e
  generalize absDef_436 1 (R * R) = a₂ at d
  generalize absDef_436 1 R = a₁ at b
  have s : A ≤ A ^ A := Nat.le_self_pow (by omega) A
  exact ⟨A ^ A, le_trans (by omega) s, b.trans s, d.trans s, s, artin_galois_le_lem_2860 (by omega), (pow_mul A A 4).ge.trans ((tensorPower (by omega) (Nat.mul_le_mul_left A (by omega))).trans e)⟩
end CanonicalHeights.P.ArtinGaloisNs3048

open CanonicalHeights.P.ArtinGaloisNs3048 Module Matrix in
theorem CanonicalHeights.P.matrix_linear_eq_lem_4822 (idealDef_134 : CanonicalHeights.IsMatrixLinearLePred100) (hk : CanonicalHeights.IsMatrixLinearExistsPred430) (ql : CanonicalHeights.ArtinGaloisRelNs) (artin_galois_le_of_submodule_sum_lem : CanonicalHeights.IsLinIndepExistsPred20) (core_arithmetic_eq_lem_16508 : CanonicalHeights.MatrixLinearStruct84) (tac_step_34 : CanonicalHeights.IsAbsEventuallyPred4) (sep : CanonicalHeights.IsPolyCoeffNatDegNeZeroPred8) (finrankDef_12 : CanonicalHeights.ArtinGaloisStruct8) (core_arithmetic_eq_lem_8388 : CanonicalHeights.IsMatrixLinearLePred122) (convexMeasureDef_422 : CanonicalHeights.IsFinrankEqPred26) : CanonicalHeights.IsFinrankInjEqZeroPred := by
  intro ι T D _ _ _ k R β x ξ τ m K G _ ρ ψ S t H i t0 j h
  obtain ⟨L, E, e, artin_galois_eq_lem_252, b⟩ := finrankDef_12 ι T D k R β x ξ τ m
  obtain ⟨⟨-, witt_subspace_eq_lem_336⟩, core_arithmetic_exists_lem_182⟩ := core_arithmetic_eq_lem_8388 ι T D k R β x ξ τ m L E e
  have g := convexMeasureDef_422 ι T D k R β x ξ τ m L E e
  have c := e.convexMeasureDef_696
  have combinatoricsGraphDef_290 : Fintype.card ι + 5 ≤ R := (Nat.add_le_add_right (Nat.le_add_right _ β) 5).trans m.le.1
  have fd := m.fd
  have H0 : 0 ≤ H := (hk _ Unit _ 0).1.trans (j 0 Fin.elim0)
  have h0 : 0 ≤ ht (co L E) := (hk _ Unit _ 0).1
  replace b := b H j
  obtain ⟨B, s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898⟩ := matrix_linear_le_lem_4 idealDef_134 (c := Fintype.card ι) (R := R) combinatoricsGraphDef_290
  have ch := fun (s : Q ≃ₐ[K] Q) p => core_arithmetic_eq_lem_16508 ι ι G _ _ _ _ 1 1 p S (matrix_linear_eq_lem_2250 c (ψ.comp (ρ s).toAddMonoidHom)) (core_arithmetic_le_lem (matrix_linear_eq_lem_2250 c ψ) s.toRingEquiv.toRingHom)
  generalize (2 * 1 + 1) ^ Fintype.card ι * (2 * 1 + 1) ^ Fintype.card ι = n at witt_subspace_le_lem_560 ch
  generalize ht (co L E) = η at core_arithmetic_exists_lem_182 g h0 b
  generalize absDef_436 3 R = a₃ at core_arithmetic_exists_lem_182 g witt_subspace_eq_lem_3180
  generalize absDef_436 1 R = a₁ at b s2
  generalize absDef_436 5 R = a₅ at core_arithmetic_eq_lem_5898 ⊢
  have w : ∀ a ∈ AddSubgroup.closure S, (∀ s, ρ s a = a) ∧ ArtinGaloisNs2824 k (x (ψ a)) := fun a u => by
    induction u using AddSubgroup.closure_induction with
    | mem a u => exact ⟨(h a u).1, (h a u).2.1⟩
    | zero => exact ⟨fun s => map_zero _, by rw [map_zero]; exact artin_galois_eq_lem_252⟩
    | add a a' _ _ p p' => exact ⟨fun s => by rw [map_add, p.1, p'.1], by rw [map_add]; exact ((tac_step_34 ι T x L c).2 k e.prop_fld_1972 _ _ p.2 p'.2).1⟩
    | neg a _ p => exact ⟨fun s => by rw [map_neg, p.1], by rw [map_neg, ← zero_sub]; exact ((tac_step_34 ι T x L c).2 k e.prop_fld_1972 _ _ artin_galois_eq_lem_252 p.2).2⟩
  have ws : ∀ a : ArtinGaloisJoinNs S n, a.1 ∈ AddSubgroup.closure S := by
    rintro ⟨_, l, -, u, rfl⟩
    exact list_sum_mem fun a p => (u a p).elim (fun z => AddSubgroup.subset_closure z) fun z => neg_mem_iff.1 (AddSubgroup.subset_closure z)
  choose y o core_arithmetic_le_lem_1694 y2 h_val_hyp_172 using fun a : ArtinGaloisJoinNs S n => norm_integral_eq_of_measurable_lem (c.ne _) (w _ (ws a)).2
  have hy : ∀ a, ht (y a) ≤ n ^ 2 * t + a₃ * (η + 1) := fun a => ((hk ι ι _ 0).2.1 _ (y2 a)).ge.trans ((core_arithmetic_exists_lem_182 _).trans (add_le_add
    ((ql G (fun a => coeff_sum_mem_lem_80 (ht ∘ x) (ψ a)) ⟨fun _ => witt_subspace_eq_lem_336.1 _, fun a a' => by
      simp only [map_add, map_sub]
      exact witt_subspace_eq_lem_336.2 _ _⟩).2.2 S n t t0 (fun a u => (h a u).2.2) _ a.2) le_rfl))
  obtain ⟨A, _, f, F, linear_recurrence_eq_lem_96, f1, linear_recurrence_eq_lem_836⟩ := polynomialRingsDef_528 k
  have z0 : 0 ≤ 2 * (n ^ 2 * t + a₃ * (η + 1)) := by positivity
  have sp := fun σ => artin_galois_le_of_submodule_sum_lem _ (ι × ι) (F σ) (R * R) _ (fun a => sum_iff_lem_44 (y a) (f σ ∘ y a)) (f1 σ).1 ((Fintype.card_prod ι ι).trans_le
    (Nat.mul_self_le_mul_self ((Nat.le_add_right _ 5).trans combinatoricsGraphDef_290))) z0 fun a => ⟨fun p => mul_mem ((f1 σ).2.2 _ (core_arithmetic_le_lem_1694 a p.1)).1 ((f1 σ).2.2 _ (core_arithmetic_le_lem_1694 a p.2)).2,
      (hb hk (h_val_hyp_172 a) _).trans (mul_le_mul_of_nonneg_left (hy a) zero_le_two)⟩
  generalize absDef_436 1 (R * R) = a₂ at sp witt_subspace_eq_lem_2272
  obtain ⟨N, MatrixLinearNs996, WittSubspaceWeightNs10, N2⟩ := artin_galois_eq_of_log_lem_2 g (IsTensorLiouvilleLtPred sp)
  refine ⟨N, MatrixLinearNs996, WittSubspaceWeightNs10.trans ((le_trans (add_le_add le_rfl ?_) (abelian_heights_le_lem_14 (Nat.one_le_cast.2 finrank_pos) (Nat.ofNat_le_cast.2 s1) H0 t0 h0 b
    (Nat.cast_le.2 s2) (Nat.cast_le.2 witt_subspace_eq_lem_2272) (Nat.cast_le.2 witt_subspace_eq_lem_3180) (Nat.cast_nonneg _) (n := n ^ 2) (by exact_mod_cast witt_subspace_le_lem_560) (by exact_mod_cast core_arithmetic_eq_lem_5898)))), fun v u e' s r a p r1 abelianHeightsDef_526 z => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_).trans ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 linear_recurrence_eq_lem_96) (by positivity)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (f1 σ).2.1) (Nat.cast_nonneg _)) (add_nonneg z0 zero_le_one)
  obtain ⟨σ, linear_recurrence_eq_lem_360⟩ := linear_recurrence_eq_lem_836 s.toRingEquiv.toRingHom fun c => (congrArg _ (eq_ratCast _ c)).trans ((map_ratCast _ c).trans (eq_ratCast _ c).symm)
  have IsMatrixSumEqPred2 := (N2 v u e').2 σ
  have fs : ∀ a, f σ ∘ y a = s ∘ y a := fun a => funext fun l => linear_recurrence_eq_lem_360 _ (core_arithmetic_le_lem_1694 a l)
  simp only [fs] at IsMatrixSumEqPred2
  have linear_recurrence_exists_of_matrix_lem_4 : sum_iff_lem_44 (x (ψ (ρ s a))) (s ∘ x (ψ a)) ∈ Submodule.span Q (Set.range fun a => sum_iff_lem_44 (y a) (s ∘ y a)) := det_sum_exists_lem fun φ d => (prod_eq_lem_6 φ _).symm.trans (z 1 _ fun a' l =>
    (prod_eq_lem_6 φ _).trans ((log_sum_prod_exists_lem φ (x (ψ (ρ s a'))) (s ∘ x (ψ a'))).symm.trans (ch s _ (fun a' l => (log_sum_prod_exists_lem φ (x (ψ (ρ s a'))) (s ∘ x (ψ a'))).trans (by
      obtain ⟨γ, -, e⟩ := y2 ⟨a', l⟩
      replace e : x (ψ a') = γ • y ⟨a', l⟩ := e
      have : sum_iff_lem_44 (x (ψ (ρ s a'))) (s ∘ x (ψ a')) = (γ * s γ) • sum_iff_lem_44 (y ⟨a', l⟩) (s ∘ y ⟨a', l⟩) := by
        rw [(w a' (ws ⟨a', l⟩)).1, e]
        funext q
        show γ * y _ q.1 * s (γ * y _ q.2) = γ * s γ * (y _ q.1 * s (y _ q.2))
        rw [map_mul, mul_mul_mul_comm]
      exact (congrArg (φ ⬝ᵥ ·) this).trans ((dotProduct_smul _ _ _).trans (smul_eq_zero_of_right _ (d _))))) a' l)))
  have nz : sum_iff_lem_44 (x (ψ (ρ s a))) (s ∘ x (ψ a)) ≠ 0 := (Function.ne_iff.1 (c.ne (ψ (ρ s a)))).elim fun l p => (Function.ne_iff.1 (c.ne (ψ a))).elim fun l' p' =>
    Function.ne_iff.2 ⟨(l, l'), mul_ne_zero p ((map_ne_zero s).2 p')⟩
  refine i (sub_eq_zero.1 (m.inj _ _ (sep ι T x L v r _ _ c u (N2 v u e').1 r1 (by rw [← map_sub, ← map_nsmul, smul_sub, ← map_nsmul, abelianHeightsDef_526, map_zero, sub_zero, map_zero])
    fun l l' => artin_galois_lt_lem_750 (s := s.toRingEquiv.toRingHom) u p (c.ne _) (c.ne _) (IsMatrixSumEqPred2 (l, l') (l', l) (fun a d => ?_) _ linear_recurrence_exists_of_matrix_lem_4 nz))))
  have d' : ∀ l, v (y a l) ≤ 1 := fun l => by simpa only [sum_iff_lem_44, Function.comp_apply, h_val_hyp_172, map_one, mul_one] using d (l, o a)
  exact sym (s := s.toRingEquiv.toRingHom) u p (d' l) (d' l')
