import Proofs.NumberField.NumberFieldMatrixDet2
import Proofs.MvPolynomial.MvpolyMatrixDetExists3
set_option autoImplicit false

noncomputable section
open Matrix
open Fintype (card)

theorem aux_sym_3085.P.aux_sym_4794 (aux_sym_7488 : aux_sym_3085.auxDef_8356) (hk : aux_sym_3085.aux_sym_7685) (ql : aux_sym_3085.AuxNs300) (lin : aux_sym_3085.aux_sym_556) (mod : aux_sym_3085.auxDef_229) (aux_sym_3716 : aux_sym_3085.auxDef_10684) (aux_sym_7120 : aux_sym_3085.cardDef_32) (aux_sym_9845 : aux_sym_3085.auxDef_3369) :
    aux_sym_3085.auxDef_9268 := by
  intro ι T D _ _ _ k R β x ξ τ m S t U aux_sym_10448 den
  classical
  obtain ⟨L, G, eq, aux_sym_543, -⟩ := mod ι T D k R β x ξ τ m
  have aux_sym_2780 := (aux_sym_3716 ι T D k R β x ξ τ m L G eq).1.2
  have ne : Nonempty ι := Fintype.card_pos_iff.1 (lt_of_lt_of_le two_pos m.le.2.2)
  have aux_sym_7136 : ∀ a ∈ AddSubgroup.closure S, aux_sym_9773 k (x a) := fun a h => by
    have c := (aux_sym_9845 ι T x L eq.aux_sym_8728).2 k eq.aux_sym_9241
    induction h using AddSubgroup.closure_induction with
    | mem a h => exact (aux_sym_10448.2.2.1 a h).1
    | zero => exact aux_sym_543
    | add a b _ _ ha hb => exact (c a b ha hb).1
    | neg a _ ha => exact zero_sub a ▸ (c 0 a aux_sym_543 ha).2
  obtain ⟨N, hN⟩ : ∃ N, N = (2 * card ι + 1) ^ card ι := ⟨_, rfl⟩
  have wd : ∀ a ∈ aux_sym_7815 S N, a ∈ AddSubgroup.closure S := by
    rintro _ ⟨l, -, h, rfl⟩
    exact list_sum_mem fun b c => (h b c).elim (fun d => AddSubgroup.subset_closure d) fun d =>
      neg_mem_iff.1 (AddSubgroup.subset_closure d)
  obtain ⟨γ, w, b, g₀, u₀, hw, aux_sym_3958⟩ := MvpolyMatrixNs14.aux_sym_288 (fun a : aux_sym_7815 S N => x a) fun l aux_sym_7933 => by
    obtain ⟨a, ha⟩ := MvpolyMatrixNs14.gen x (AuxNs6466 x) (fun _ => Iff.rfl) m.aux_sym_5331.aux_sym_4779 m.aux_sym_5331.lin (l ∘ (Fintype.equivFin ι).symm) fun _ => aux_sym_7933 _
    by_contra! n
    have e : ∀ (p : AuxStruct153 (card ι) ι) (z : ι → Q), (fun q : (Fin (card ι) → ι) × (Fin 0 → ι) => p q.1) ⬝ᵥ aux_sym_4751 (aux_sym_176 _ z) (aux_sym_176 0 z) = p ⬝ᵥ aux_sym_176 _ z :=
      fun p z => by simp [dotProduct, Fintype.sum_prod_type, aux_sym_4751, aux_sym_176]
    refine ha ((MvpolyMatrixNs14.aux_sym_10405 _ _).symm.trans (den a _ _ fun a' h' => (e _ _).symm.trans
      (aux_sym_7120 ι ι T x x L L (card ι) 0 _ S eq.aux_sym_8728 eq.aux_sym_8728 (fun a'' h'' => ?_) a' h')))
    rw [mul_zero, zero_add, one_pow, mul_one, ← hN] at h''
    obtain ⟨j, hj⟩ := n ⟨a'', h''⟩
    exact (e _ _).trans ((MvpolyMatrixNs14.aux_sym_10405 _ _).trans (Finset.prod_eq_zero (Finset.mem_univ (Fintype.equivFin ι j))
      (by rw [Function.comp_apply, Equiv.symm_apply_apply]; exact hj)))
  obtain ⟨F, f1, f2, aux_sym_2616⟩ := lin γ (ι × ι) k (fun q => aux_sym_4751 (w q) (x (b q))) fun s q => by
    obtain ⟨y, aux_sym_2778, c, c0, e⟩ := aux_sym_7136 _ (wd _ (b q).2)
    refine ⟨q, s c / c, div_ne_zero ((map_ne_zero s).2 c0) c0, funext fun p => ?_⟩
    have a1 : s (y p.2) = y p.2 := s.commutes ⟨_, aux_sym_2778 p.2⟩
    have a2 : s (w q p.1) = w q p.1 := by rcases hw q p.1 with a | a | a <;> simp [a]
    simp only [Function.comp_apply, aux_sym_4751, e, Pi.smul_apply, smul_eq_mul, map_mul, a1, a2]
    field_simp
  have dt : ∀ (P : ι × ι → Q) q, P ⬝ᵥ aux_sym_4751 (w q) (x (b q)) = w q ⬝ᵥ (of fun i j => P (i, j)) *ᵥ x (b q) := fun P q => MvpolyMatrixNs14.aux_decl_262 P _ _
  obtain ⟨r, hr⟩ : ∃ r, F r ≠ 0 := by
    by_contra! n
    have a := (f2 fun p => g₀ p.1 p.2).1 fun q => (dt _ q).trans ((aux_sym_3958 g₀).2 ⟨1, (one_smul _ _).symm⟩ q)
    rw [Submodule.span_eq_bot.2 (Set.forall_mem_range.2 n), Submodule.mem_bot] at a
    exact u₀.ne_zero (Matrix.ext fun i j => congrFun a (i, j))
  obtain ⟨g, hg⟩ : ∃ g : Matrix ι ι Q, g = of fun i j => F r (i, j) := ⟨_, rfl⟩
  have s0 : ∀ q, w q ⬝ᵥ g *ᵥ x (b q) = 0 := fun q => by
    rw [hg, ← dt]
    exact (f2 _).2 (Submodule.subset_span ⟨r, rfl⟩) q
  obtain ⟨c, hc⟩ := (aux_sym_3958 g).1 s0
  have c0 : c ≠ 0 := by
    rintro rfl
    exact hr (funext fun p => congrFun (congrFun (hg.symm.trans (hc.trans (zero_smul _ _))) p.1) p.2)
  have u : IsUnit g.det := by
    rw [hc, det_smul]
    exact (pow_ne_zero _ c0).isUnit.mul ((isUnit_iff_isUnit_det _).1 u₀)
  obtain ⟨E, hE⟩ : ∃ E : (ι → Q) ≃ₗ[Q] ι → Q, ∀ y, E y = g *ᵥ y := ⟨g.toLinearEquiv' (invertibleOfIsUnitDet g u), fun _ => rfl⟩
  refine ⟨E, fun y => ?_, ⟨ht (fun p : ι × ι => g⁻¹ p.1 p.2) + Real.log (card ι), fun y => ?_⟩, fun k₁ h₁ a ha => ?_⟩
  · have a1 := (hk ι ι y y).2.2.2.2.2.2.2 g
    have a2 : ht (fun p : ι × ι => g p.1 p.2) ≤ ht (aux_sym_62 (F r)) := (hk _ _ _ _).2.2.2.2.2.1 fun p =>
      .inr ⟨some p, 1, IsOfFinOrder.one, by rw [hg, one_mul]; rfl⟩
    have a3 := aux_sym_2616 (N ^ 2 * t + U) (add_nonneg (mul_nonneg (sq_nonneg _) aux_sym_10448.1) (zero_le_one.trans aux_sym_10448.2.1)) (fun q => le_trans
      ((hk _ _ (x (b q)) _).2.2.2.2.2.1 fun p => ?_) ((aux_sym_10448.2.2.2 _).trans (add_le_add_left
        ((ql T _ aux_sym_2780).2.2 S N t aux_sym_10448.1 (fun a h => (aux_sym_10448.2.2.1 a h).2) _ (b q).2) _))) r
    · have aux_sym_6438 := MvpolyMatrixNs14.aux_sym_373 (n := card ι) (by have := m.le.1; omega) (aux_sym_7488.2.2.1 0 R (R + 65536) (aux_sym_7488.2.1 0 R)) aux_sym_10448.1 aux_sym_10448.2.1
      rw [← hN, zero_add] at aux_sym_6438
      rw [Fintype.card_prod] at a3
      rw [hE]
      generalize aux_sym_8248 1 R = W at aux_sym_6438 ⊢
      linarith
    · rcases hw q p.1 with a | a | a
      · exact .inl (by rw [aux_sym_4751, a, zero_mul])
      · exact .inr ⟨p.2, 1, IsOfFinOrder.one, by rw [aux_sym_4751, a]⟩
      · exact .inr ⟨p.2, -1, isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, neg_one_sq⟩, by rw [aux_sym_4751, a]⟩
  · have a1 := (hk ι ι (g *ᵥ y) y).2.2.2.2.2.2.2 g⁻¹
    rw [mulVec_mulVec, nonsing_inv_mul g u, one_mulVec] at a1
    rw [hE]
    linarith
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 ((map_ne_zero_iff E E.injective).2 (eq.aux_sym_8728.ne a))
    rw [hE] at hj ⊢
    refine ⟨fun i => (g *ᵥ x a) i / (g *ᵥ x a) j, fun i => h₁ _ ?_ ?_, _, hj, funext fun i => (mul_div_cancel₀ _ hj).symm⟩
    · obtain ⟨y, aux_sym_2778, d, d0, e⟩ := aux_sym_7136 a ha
      have a1 : ∀ i, (g *ᵥ y) i ∈ k := fun i => sum_mem fun l _ => mul_mem (by rw [hg]; exact f1 r (i, l)) (aux_sym_2778 l)
      show (g *ᵥ x a) i / (g *ᵥ x a) j ∈ k
      rw [e, mulVec_smul, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ d0]
      exact div_mem (a1 i) (a1 j)
    · rintro s ⟨M, hM⟩
      refine MvpolyMatrixNs14.aux_sym_7594 s hw s0 (fun g' h' => ?_) (fun q => hM _ (wd _ (b q).2)) (hM a ha) i j
      obtain ⟨c', e⟩ := (aux_sym_3958 g').1 h'
      exact ⟨c' / c, by rw [e, hc, smul_smul, div_mul_cancel₀ _ c0]⟩
