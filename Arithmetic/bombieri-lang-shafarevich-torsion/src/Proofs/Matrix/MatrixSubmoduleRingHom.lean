import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly36
import Proofs.IntermediateField.IntermediateFieldMatrixFinrankLe
set_option autoImplicit false

namespace aux_sym_3085.P.AuxNs6641
open Matrix
variable {ι T G : Type} [Fintype ι] [AddCommGroup T] [AddCommGroup G] {x : T → ι → Q} {L : aux_sym_4778 ι}
theorem aux_sym_1945 (c : aux_decl_75 x L) (φ : G →+ T) : aux_decl_75 (fun a => x (φ a)) L := ⟨fun _ => c.ne _, fun a b => by
  rw [map_add, map_sub]
  exact c.add _ _⟩
theorem aux_sym_13 (c : aux_decl_75 x L) (s : Q →+* Q) : aux_decl_75 (fun a => s ∘ x a) (L.map s) := ⟨fun a e => c.ne a (funext fun i => (map_eq_zero s).1 (congrFun e i)), fun a b => by
  obtain ⟨r, aux_sym_6612, e⟩ := c.add a b
  refine ⟨s r, (map_ne_zero s).2 aux_sym_6612, funext fun p => ?_⟩
  have u : aux_sym_4751 (aux_sym_176 2 (s ∘ x a)) (aux_sym_176 2 (s ∘ x b)) = s ∘ aux_sym_4751 (aux_sym_176 2 (x a)) (aux_sym_176 2 (x b)) := funext fun w => by simp only [aux_sym_4751, aux_sym_176, Function.comp_apply, map_mul, map_prod]
  refine (congrArg (fun z => (L.map s *ᵥ z) p) u).trans ((RingHom.map_mulVec s L _ p).symm.trans ((congrArg s (congrFun e p)).trans ?_))
  simp only [aux_sym_4751, Pi.smul_apply, smul_eq_mul, Function.comp_apply, map_mul]⟩
theorem aux_sym_2804 {k : aux_sym_789} {z : ι → Q} (n : z ≠ 0) (h : aux_sym_9773 k z) : ∃ y o, AuxStruct101 k y ∧ aux_sym_5591 z y ∧ y o = 1 := by
  obtain ⟨y, i, c, c0, rfl⟩ := h
  obtain ⟨o, u⟩ := Function.ne_iff.1 (right_ne_zero_of_smul n)
  exact ⟨(y o)⁻¹ • y, o, fun l => mul_mem (inv_mem (i o)) (i l), ⟨c * y o, mul_ne_zero c0 u, by rw [smul_smul, mul_inv_cancel_right₀ u]⟩, inv_mul_cancel₀ u⟩
theorem hb (hk : aux_sym_7685) {y : ι → Q} {o : ι} (e : y o = 1) (s : Q →+* Q) : ht (aux_sym_62 (aux_sym_4751 y (s ∘ y))) ≤ 2 * ht y := by
  have e' : (s ∘ y) o = 1 := (congrArg s e).trans (map_one s)
  refine ((hk _ _ (aux_sym_4751 y (s ∘ y)) _).2.2.2.2.2.1 fun j => .inr ?_).trans_eq ?_
  · cases j with
    | none => exact ⟨(o, o), 1, .one, ((one_mul _).trans ((congrArg₂ (· * ·) e e').trans (one_mul 1))).symm⟩
    | some j => exact ⟨j, 1, .one, (one_mul _).symm⟩
  · rw [(hk _ _ y (s ∘ y)).2.2.2.1 (Function.ne_iff.2 ⟨o, e.trans_ne one_ne_zero⟩) (Function.ne_iff.2 ⟨o, e'.trans_ne one_ne_zero⟩), (hk _ _ y y).2.2.1, two_mul]
theorem aux_decl_53 (aux_sym_4982 : auxDef_8356) {c R : ℕ} (l : c + 5 ≤ R) : ∃ B : ℕ, 9 ≤ B ∧ aux_sym_8248 1 R ≤ B ∧ aux_sym_8248 1 (R * R) ≤ B ∧ aux_sym_8248 3 R ≤ B ∧ ((2 * 1 + 1) ^ c * (2 * 1 + 1) ^ c) ^ 2 ≤ B ∧ B ^ 4 ≤ aux_sym_8248 5 R := by
  obtain ⟨t1, t2, aux_sym_9222, aux_sym_8421, -⟩ := aux_sym_4982
  have a := t2 3 R
  have b := t1 1 3 R R (by omega) le_rfl
  have r : R * R ≤ aux_sym_8248 1 R := (sq R).ge.trans ((aux_sym_9569 (by omega) (Nat.le_mul_self R |>.trans' (by omega))).trans (aux_sym_9222 0 R R ((Nat.le_add_right _ _).trans (t2 0 R))))
  have d := (t1 1 1 _ _ le_rfl r).trans (aux_sym_8421 1 1 R)
  have e := (aux_sym_9222 3 R _ le_rfl).trans (t1 4 5 R R (by omega) le_rfl)
  replace d : aux_sym_8248 1 (R * R) ≤ aux_sym_8248 3 R := d
  generalize aux_sym_8248 3 R = A at a b d e
  generalize aux_sym_8248 5 R = E at e
  generalize aux_sym_8248 1 (R * R) = a₂ at d
  generalize aux_sym_8248 1 R = a₁ at b
  have s : A ≤ A ^ A := Nat.le_self_pow (by omega) A
  exact ⟨A ^ A, le_trans (by omega) s, b.trans s, d.trans s, s, aux_le_lem_8029 (by omega), (pow_mul A A 4).ge.trans ((aux_sym_9569 (by omega) (Nat.mul_le_mul_left A (by omega))).trans e)⟩
end aux_sym_3085.P.AuxNs6641

open aux_sym_3085.P.AuxNs6641 Module Matrix in
theorem aux_sym_3085.P.aux_sym_3907 (aux_sym_4982 : aux_sym_3085.auxDef_8356) (hk : aux_sym_3085.aux_sym_7685) (ql : aux_sym_3085.AuxNs300) (aux_sym_4680 : aux_sym_3085.auxDef_12405) (aux_sym_7120 : aux_sym_3085.cardDef_32) (aux_sym_9845 : aux_sym_3085.auxDef_3369) (sep : aux_sym_3085.auxDef_13919) (aux_sym_5355 : aux_sym_3085.auxDef_229) (aux_sym_3716 : aux_sym_3085.auxDef_10684) (aux_sym_5325 : aux_sym_3085.auxDef_9884) : aux_sym_3085.algHomDef_153 := by
  intro ι T D _ _ _ k R β x ξ τ m K G _ ρ ψ S t H i t0 j h
  obtain ⟨L, E, e, aux_sym_543, b⟩ := aux_sym_5355 ι T D k R β x ξ τ m
  obtain ⟨⟨-, aux_sym_1323⟩, aux_sym_1492⟩ := aux_sym_3716 ι T D k R β x ξ τ m L E e
  have g := aux_sym_5325 ι T D k R β x ξ τ m L E e
  have c := e.aux_sym_8728
  have aux_sym_4544 : Fintype.card ι + 5 ≤ R := (Nat.add_le_add_right (Nat.le_add_right _ β) 5).trans m.le.1
  have fd := m.fd
  have H0 : 0 ≤ H := (hk _ Unit _ 0).1.trans (j 0 Fin.elim0)
  have h0 : 0 ≤ ht (co L E) := (hk _ Unit _ 0).1
  replace b := b H j
  obtain ⟨B, s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, aux_sym_2697⟩ := aux_decl_53 aux_sym_4982 (c := Fintype.card ι) (R := R) aux_sym_4544
  have ch := fun (s : Q ≃ₐ[K] Q) p => aux_sym_7120 ι ι G _ _ _ _ 1 1 p S (aux_sym_1945 c (ψ.comp (ρ s).toAddMonoidHom)) (aux_sym_13 (aux_sym_1945 c ψ) s.toRingEquiv.toRingHom)
  generalize (2 * 1 + 1) ^ Fintype.card ι * (2 * 1 + 1) ^ Fintype.card ι = n at aux_sym_4813 ch
  generalize ht (co L E) = η at aux_sym_1492 g h0 b
  generalize aux_sym_8248 3 R = a₃ at aux_sym_1492 g aux_sym_9858
  generalize aux_sym_8248 1 R = a₁ at b s2
  generalize aux_sym_8248 5 R = a₅ at aux_sym_2697 ⊢
  have w : ∀ a ∈ AddSubgroup.closure S, (∀ s, ρ s a = a) ∧ aux_sym_9773 k (x (ψ a)) := fun a u => by
    induction u using AddSubgroup.closure_induction with
    | mem a u => exact ⟨(h a u).1, (h a u).2.1⟩
    | zero => exact ⟨fun s => map_zero _, by rw [map_zero]; exact aux_sym_543⟩
    | add a a' _ _ p p' => exact ⟨fun s => by rw [map_add, p.1, p'.1], by rw [map_add]; exact ((aux_sym_9845 ι T x L c).2 k e.aux_sym_9241 _ _ p.2 p'.2).1⟩
    | neg a _ p => exact ⟨fun s => by rw [map_neg, p.1], by rw [map_neg, ← zero_sub]; exact ((aux_sym_9845 ι T x L c).2 k e.aux_sym_9241 _ _ aux_sym_543 p.2).2⟩
  have ws : ∀ a : aux_sym_7815 S n, a.1 ∈ AddSubgroup.closure S := by
    rintro ⟨_, l, -, u, rfl⟩
    exact list_sum_mem fun a p => (u a p).elim (fun z => AddSubgroup.subset_closure z) fun z => neg_mem_iff.1 (AddSubgroup.subset_closure z)
  choose y o aux_sym_2778 y2 h_step_28263 using fun a : aux_sym_7815 S n => aux_sym_2804 (c.ne _) (w _ (ws a)).2
  have hy : ∀ a, ht (y a) ≤ n ^ 2 * t + a₃ * (η + 1) := fun a => ((hk ι ι _ 0).2.1 _ (y2 a)).ge.trans ((aux_sym_1492 _).trans (add_le_add
    ((ql G (fun a => aux_sym_7115 (ht ∘ x) (ψ a)) ⟨fun _ => aux_sym_1323.1 _, fun a a' => by
      simp only [map_add, map_sub]
      exact aux_sym_1323.2 _ _⟩).2.2 S n t t0 (fun a u => (h a u).2.2) _ a.2) le_rfl))
  obtain ⟨A, _, f, F, aux_sym_1305, f1, aux_sym_9157⟩ := aux_sym_4696 k
  have z0 : 0 ≤ 2 * (n ^ 2 * t + a₃ * (η + 1)) := by positivity
  have sp := fun σ => aux_sym_4680 _ (ι × ι) (F σ) (R * R) _ (fun a => aux_sym_4751 (y a) (f σ ∘ y a)) (f1 σ).1 ((Fintype.card_prod ι ι).trans_le
    (Nat.mul_self_le_mul_self ((Nat.le_add_right _ 5).trans aux_sym_4544))) z0 fun a => ⟨fun p => mul_mem ((f1 σ).2.2 _ (aux_sym_2778 a p.1)).1 ((f1 σ).2.2 _ (aux_sym_2778 a p.2)).2,
      (hb hk (h_step_28263 a) _).trans (mul_le_mul_of_nonneg_left (hy a) zero_le_two)⟩
  generalize aux_sym_8248 1 (R * R) = a₂ at sp aux_sym_7098
  obtain ⟨N, aux_sym_3759, aux_sym_10678, N2⟩ := aux_sym_5711 g (aux_sym_90 sp)
  refine ⟨N, aux_sym_3759, aux_sym_10678.trans ((le_trans (add_le_add le_rfl ?_) (aux_sym_373 (Nat.one_le_cast.2 finrank_pos) (Nat.ofNat_le_cast.2 s1) H0 t0 h0 b
    (Nat.cast_le.2 s2) (Nat.cast_le.2 aux_sym_7098) (Nat.cast_le.2 aux_sym_9858) (Nat.cast_nonneg _) (n := n ^ 2) (by exact_mod_cast aux_sym_4813) (by exact_mod_cast aux_sym_2697)))), fun v u e' s r a p r1 aux_sym_6612 z => ?_⟩
  · refine (Finset.sum_le_card_nsmul _ _ _ fun σ _ => ?_).trans ((nsmul_eq_mul _ _).trans_le (mul_le_mul_of_nonneg_right (Nat.cast_le.2 aux_sym_1305) (by positivity)))
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (f1 σ).2.1) (Nat.cast_nonneg _)) (add_nonneg z0 zero_le_one)
  obtain ⟨σ, aux_sym_3991⟩ := aux_sym_9157 s.toRingEquiv.toRingHom fun c => (congrArg _ (eq_ratCast _ c)).trans ((map_ratCast _ c).trans (eq_ratCast _ c).symm)
  have aux_sym_4960 := (N2 v u e').2 σ
  have fs : ∀ a, f σ ∘ y a = s ∘ y a := fun a => funext fun l => aux_sym_3991 _ (aux_sym_2778 a l)
  simp only [fs] at aux_sym_4960
  have aux_sym_7584 : aux_sym_4751 (x (ψ (ρ s a))) (s ∘ x (ψ a)) ∈ Submodule.span Q (Set.range fun a => aux_sym_4751 (y a) (s ∘ y a)) := aux_decl_343 fun φ d => (aux_sym_341 φ _).symm.trans (z 1 _ fun a' l =>
    (aux_sym_341 φ _).trans ((aux_sym_1112 φ (x (ψ (ρ s a'))) (s ∘ x (ψ a'))).symm.trans (ch s _ (fun a' l => (aux_sym_1112 φ (x (ψ (ρ s a'))) (s ∘ x (ψ a'))).trans (by
      obtain ⟨γ, -, e⟩ := y2 ⟨a', l⟩
      replace e : x (ψ a') = γ • y ⟨a', l⟩ := e
      have : aux_sym_4751 (x (ψ (ρ s a'))) (s ∘ x (ψ a')) = (γ * s γ) • aux_sym_4751 (y ⟨a', l⟩) (s ∘ y ⟨a', l⟩) := by
        rw [(w a' (ws ⟨a', l⟩)).1, e]
        funext q
        show γ * y _ q.1 * s (γ * y _ q.2) = γ * s γ * (y _ q.1 * s (y _ q.2))
        rw [map_mul, mul_mul_mul_comm]
      exact (congrArg (φ ⬝ᵥ ·) this).trans ((dotProduct_smul _ _ _).trans (smul_eq_zero_of_right _ (d _))))) a' l)))
  have nz : aux_sym_4751 (x (ψ (ρ s a))) (s ∘ x (ψ a)) ≠ 0 := (Function.ne_iff.1 (c.ne (ψ (ρ s a)))).elim fun l p => (Function.ne_iff.1 (c.ne (ψ a))).elim fun l' p' =>
    Function.ne_iff.2 ⟨(l, l'), mul_ne_zero p ((map_ne_zero s).2 p')⟩
  refine i (sub_eq_zero.1 (m.inj _ _ (sep ι T x L v r _ _ c u (N2 v u e').1 r1 (by rw [← map_sub, ← map_nsmul, smul_sub, ← map_nsmul, aux_sym_6612, map_zero, sub_zero, map_zero])
    fun l l' => aux_lem_27345 (s := s.toRingEquiv.toRingHom) u p (c.ne _) (c.ne _) (aux_sym_4960 (l, l') (l', l) (fun a d => ?_) _ aux_sym_7584 nz))))
  have d' : ∀ l, v (y a l) ≤ 1 := fun l => by simpa only [aux_sym_4751, Function.comp_apply, h_step_28263, map_one, mul_one] using d (l, o a)
  exact sym (s := s.toRingEquiv.toRingHom) u p (d' l) (d' l')
