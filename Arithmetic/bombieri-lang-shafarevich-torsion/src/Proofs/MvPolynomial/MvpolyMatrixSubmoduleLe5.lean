import Proofs.MvPolynomial.MvpolyMatrixDet56
import Proofs.Matrix.MatrixDetSubmoduleNeZero5

set_option autoImplicit false
noncomputable section

open MvPolynomial aux_sym_4033

namespace aux_sym_7646.E.aux_sym_7767
variable {N n d a b : ℕ} {k J J' : Type} [Field k] [Fintype J] [Fintype J'] {G : J → aux_sym_123 N k} {G' : J' → aux_sym_123 N k}
omit [Fintype J] [Fintype J'] in
theorem aux_lem_7105 (e : Submodule.span k (Set.range G') ≤ Submodule.span k (Set.range G)) : gen G' ≤ gen G :=
  Ideal.span_le.2 fun _ hf => Submodule.span_subset_span k (aux_sym_123 N k) _ (e (Submodule.subset_span hf))
theorem aux_lem_3 (o : AuxStruct3) (e : Submodule.span k (Set.range G') = Submodule.span k (Set.range G)) (hG : ∀ j, (G' j).IsHomogeneous d) (h : submoduleDef_8 n d a b G) : submoduleDef_8 n d a b G' := by
  have g : gen G' = gen G := le_antisymm (aux_lem_7105 e.le) (aux_lem_7105 e.ge)
  refine ⟨⟨hG, (o.smooth N _ k J J' G G' 1 (g.trans (o.move N k _ 1).1.symm)).2 h.1.2.1, ?_⟩, ?_⟩
  · rw [g]
    exact h.1.2.2
  · rw [g, e]
    exact h.2
end aux_sym_7646.E.aux_sym_7767

namespace aux_sym_7646.E
open aux_sym_7767
theorem aux_lem_31634 : AuxStruct3 → AuxStruct338 → auxDef_7465 → AuxNs345 → auxDef_12058 → submoduleDef_90 → auxDef_10983 → complexDef_376 := by
  intro o _ aux_sym_4779 aux_sym_5807 h_step_41117 h_step_43529 h_step_41233 s N n d a b G hG
  obtain ⟨p1, p2, aux_sym_838, aux_sym_2364, -⟩ := o.aux_sym_3187 s N d ℂ G hG
  have le : Submodule.span ℂ (Set.range (aux_sym_6351 d (aux_sym_3187 G))) ≤ Submodule.span ℂ (Set.range G) := Submodule.span_le.2 (Set.range_subset_iff.2 aux_sym_838)
  have eq : aux_sym_3187 G ≠ 0 → Submodule.span ℂ (Set.range (aux_sym_6351 d (aux_sym_3187 G))) = Submodule.span ℂ (Set.range G) := fun h => by
    obtain ⟨α, hα⟩ := MvPolynomial.ne_zero_iff.1 h
    exact le_antisymm le (Submodule.span_le.2 (Set.range_subset_iff.2 fun j => (Submodule.smul_mem_iff _ hα).1 (aux_sym_2364 α j)))
  have aux_sym_9701 := (o.aux_sym_6299 s N ℂ (aux_sym_3187 G)).2.2.2.2.2.2.1
  constructor
  · intro aux_sym_3431 e
    obtain ⟨⟨-, aux_sym_10448, e₀, γ, cn⟩, nm⟩ := aux_lem_3 o (eq aux_sym_3431.ne).symm hG aux_sym_3431.nice
    have aux_sym_5355 := aux_sym_4779 s N n d a b ℂ _ aux_sym_3431
    rw [aux_sym_407, le_antisymm (aux_lem_7105 le) (aux_lem_7105 (eq aux_sym_3431.ne).ge)] at aux_sym_5355
    obtain ⟨x, hx⟩ : ∃ x, aux_sym_7508 (gen G) (RingHom.id ℂ) x := by
      by_contra hn
      obtain ⟨α, hα⟩ := support_nonempty.2 aux_sym_3431.ne
      have := (Finset.mem_filter.1 (aux_sym_3431.aux_sym_3079 hα)).2 0
      obtain ⟨i, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (this.trans_ne aux_sym_3431.pos.ne')
      exact one_ne_zero (congrFun (nm.1 ℂ (RingHom.id ℂ) (fun _ => 1) fun x hx => (hn ⟨x, hx⟩).elim) i)
    obtain ⟨w, -, li, -⟩ := cn.2 ℂ _ x hx.1 hx.2
    have nN : n + 1 ≤ N := by simpa using li.fintype_card_le_finrank
    refine ⟨⟨aux_sym_3431.pos, nN⟩, hG, fun Y z => ?_, (h_step_41117 N d ℂ _ G hG _).1 aux_sym_10448 e, (h_step_43529 N d ℂ _ G hG _ aux_sym_10448).2 nm e,
      fun h => (h_step_41233 N d ℂ _ G hG n a b e nN aux_sym_10448).2 (aux_sym_5807 N n d a b ℂ _ G hG aux_sym_5355 e fun l => ?_)⟩
    · obtain ⟨I, hI⟩ := aux_sym_3431.trans
      have := Matrix.eq_zero_of_mulVec_eq_zero hI (v := fun r => Y r.1 r.2) (funext fun q => (aux_sym_9701 Y I q).symm.trans (by rw [z]; rfl))
      exact Matrix.ext fun i j => congrFun this (i, j)
    · obtain ⟨q, -, hq⟩ := h l
      rw [hq]
      exact sum_mem fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · intro h
    obtain ⟨⟨d0, nN⟩, -, inj, -⟩ := h 0
    have ne : aux_sym_3187 G ≠ 0 := fun z => by
      have := congrFun (congrFun (inj 1 (by rw [z]; simp [mvpolyMatrixSumDef_6])) ⟨0, by omega⟩) ⟨0, by omega⟩
      simp at this
    have aux_sym_10448 := (h_step_41117 N d ℂ _ G hG _).2 fun e => (h e).2.2.2.1
    have hs : ∀ j, (aux_sym_10420 (N - (n + 1)) G j).IsHomogeneous (Sum.elim (fun _ => d) (fun _ => (N - (n + 1)) * (d - 1)) j) :=
      Sum.forall.2 ⟨hG, fun u => (o.gen N ℂ _ G).2.2.1 d _ hG u.1 u.2⟩
    obtain ⟨u, e, u0, hu⟩ := o.aux_sym_8135 N ℂ _ ℂ (aux_sym_10420 (N - (n + 1)) G) _ (RingHom.id ℂ) hs fun K _ ψ x hx => by
      have z := (((o.gen N ℂ _ (aux_sym_10420 (N - (n + 1)) G)).1 K _ x).1.1 hx).2
      obtain ⟨ι, κ, g, -, g2⟩ := aux_sym_10448 K _ x (((o.gen N ℂ _ G).1 K _ x).1.2 ⟨hx.1, fun j => z (.inl j)⟩)
      exact g2 ((eval₂_mul _ _).trans (mul_eq_zero_of_right _ (z (.inr (ι, κ)))))
    have cn := (h_step_41233 N d ℂ _ G hG n a b e nN aux_sym_10448).1 ((h e).2.2.2.2.2 fun l => by
      have m := Ideal.mul_mem_left _ (C u⁻¹) (hu l)
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (show u ≠ 0 from u0), map_one, one_mul] at m
      obtain ⟨q, aux_sym_1323, aux_sym_1492⟩ := ((o.gen N ℂ _ (aux_sym_10420 (N - (n + 1)) G)).2.1 _ hs).2.2 _ m e (isHomogeneous_X_pow l e)
      exact ⟨q, fun j => ⟨(aux_sym_1323 j).1.totalDegree_le.trans (Nat.sub_le _ _), fun _ => trivial⟩, aux_sym_1492⟩)
    refine ⟨d0, ne, p1, p2, ?_, aux_lem_3 o (eq ne) (((o.aux_sym_6351 s N d).2 ℂ _ p1).1) ⟨⟨hG, aux_sym_10448, e, cn⟩, (h_step_43529 N d ℂ _ G hG _ aux_sym_10448).1 fun e => (h e).2.2.2.2.1⟩, ?_⟩
    · rw [eq ne]
      exact (finrank_range_le_card G).trans_eq (Fintype.card_fin _)
    · refine aux_sym_6674 (fun α (r : Fin N × Fin N) => (∑ l, X (l, r.2) * pderiv (l, r.1) (aux_sym_3187 G)).coeff α) fun y hy => funext fun r => ?_
      exact congrFun (congrFun (inj (.of fun i j => y (i, j)) (MvPolynomial.ext _ _ fun α => (aux_sym_9701 _ (fun _ => α) r).trans (hy α))) r.1) r.2
end aux_sym_7646.E
