import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly109
import Proofs.IntermediateField.IntermediateFieldMvpolyLinearMapLe
import Proofs.MvPolynomial.MvpolyIdealFinsetEq8
set_option autoImplicit false

namespace AuxNs2186.AuxNs993.Y
open MvPolynomial Set AuxNs2186.W AuxNs2186.AuxNs5879.W
theorem aux_lem_26662 {σ : Type} {g : ℕ} (o : 2 ≤ g) (i j : σ) : AuxNs5378.AuxNs30 g (X i - X j : MvPolynomial σ AuxNs.aux_sym_7787) := by
  classical
  refine ⟨(totalDegree_sub _ _).trans (by simp; omega), fun m => ?_⟩
  rw [coeff_sub, coeff_X', coeff_X']
  split_ifs
  · simpa using AuxNs5378.aux_lem_28408 (g := g) (by omega)
  · simpa using AuxNs5378.aux_lem_22122 o
  · simpa using AuxNs5378.aux_lem_14828 (q := -1) (g := g) (by simp; omega)
  · simpa using AuxNs5378.aux_lem_28408 (g := g) (by omega)
theorem aux_sym_3763 (aux_sym_3597 : AuxNs5378.aux_sym_1728) (h_step_15251 : AuxNs5378.submoduleIdealAlgHomDef_2) {k : Type} [Field k] [IsAlgClosed k] [CharZero k] (u : Uncountable k) {N M σ : ℕ} (l : N ≤ σ) (l' : M ≤ σ) (o : 0 < σ) (π : Fin M → Fin N) {X : Set (Fin N → k)}
    (c : aux_sym_9017.AuxStruct27.AuxNs200 σ X) : aux_sym_9017.AuxStruct27.AuxNs200 (AuxNs5378.U 9 (AuxNs5378.U 9 (aux_decl_53 σ))) (aux_decl_224 (· ∘ π) X) := by
  obtain ⟨T, d, hX⟩ := c
  obtain ⟨n, hn, g, aux_sym_7642, hg⟩ := AuxNs2186.MvpolySubmoduleNs2.aux_sym_3750 T d
  choose a ha using fun i => aux_decl_4 (d _ (aux_sym_7642 i))
  have : Algebra.IsAlgebraic ℚ AuxNs.aux_sym_7787 := AlgebraicClosure.isAlgebraic ℚ
  let _ : Algebra AuxNs.aux_sym_7787 k := (IsAlgClosed.lift (R := ℚ) (S := AuxNs.aux_sym_7787) (M := k)).toRingHom.toAlgebra
  have p : (σ + 1) ^ N ≤ (σ + 1) ^ σ := Nat.pow_le_pow_right σ.succ_pos l
  have p2 := Nat.mul_le_mul (hn.trans p) p
  have aux_sym_838 := Nat.le_mul_self ((σ + 1) ^ σ)
  have aux_sym_2364 := Nat.mul_le_mul_right σ l
  have aux_sym_6886 : ∀ i : Fin n, AuxNs5378.AuxNs30 (aux_decl_53 σ) (map (Int.castRingHom AuxNs.aux_sym_7787) (aux_sym_3790 N σ i)) := fun i =>
    ⟨(Finset.sup_mono (support_map_subset _ _)).trans ((mvpoly_le_lem_269 i).trans (by unfold aux_decl_53; omega)), fun m => by
      rw [coeff_map]
      exact AuxNs5378.aux_lem_14828 ((coeff_le_lem_7 i m).trans_lt (by unfold aux_decl_53; omega))⟩
  have ev : ∀ i x, aeval (Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) x) (map (Int.castRingHom AuxNs.aux_sym_7787) (aux_sym_3790 N σ i)) = eval x (g i) := fun i x => by
    rw [ha, aux_eq_lem_9305]
    simp
  have aux_sym_7726 := Nat.le_mul_self σ
  have h_step_54870 := AuxNs5378.aux_le_lem_2112 9 (aux_decl_53 σ)
  have cd : Fintype.card (Fin n × (Fin N → Fin (σ + 1))) + M + N + 1 ≤ aux_decl_53 σ ∧ 2 ≤ aux_decl_53 σ := by
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
    unfold aux_decl_53
    omega
  have h := (h_step_15251 k (Fin M) (Fin n × (Fin N → Fin (σ + 1))) (AuxNs5378.U 9 (aux_decl_53 σ)) (by rw [Fintype.card_fin]; omega) inferInstance).1
    {w | ∃ z, (∀ i, aeval (Sum.elim (w ∘ .inl) z) (map (Int.castRingHom AuxNs.aux_sym_7787) (aux_sym_3790 N σ i)) = 0) ∧ ∀ j, z (π j) = w (.inr j)} (fun q => a q.1 q.2) u fun w w' s ⟨z, h, h'⟩ => by
      obtain ⟨z', t⟩ := (aux_sym_3597 k _ (Fin N) (aux_decl_53 σ) (by rw [Fintype.card_sum, Fintype.card_fin M, Fintype.card_fin N]; omega) inferInstance).1 k w w' z s
      refine ⟨z', fun i => ?_, fun j => by simpa [sub_eq_zero] using (t _ (aux_lem_26662 cd.2 (.inr (π j)) (.inl (.inr j)))).1 (by simp [h' j])⟩
      have v := t _ ((aux_sym_6886 i).aux_sym_9758 (by omega) (Sum.inl_injective.sumMap Function.injective_id))
      rw [aeval_rename, aeval_rename, Sum.elim_comp_map, Sum.elim_comp_map] at v
      exact v.1 (h i)
  have e : {y | Sum.elim (fun q : Fin n × (Fin N → Fin (σ + 1)) => a q.1 q.2) y ∈ {w : _ ⊕ Fin M → k | ∃ z, (∀ i, aeval (Sum.elim (w ∘ .inl) z) (map (Int.castRingHom AuxNs.aux_sym_7787) (aux_sym_3790 N σ i)) = 0) ∧
      ∀ j, z (π j) = w (.inr j)}} = (· ∘ π) '' X :=
    Set.ext fun y => exists_congr fun x => and_congr ⟨fun r => hX.ge (hg x fun i => (ev i x).symm.trans (r i)), fun r i => (ev i x).trans (hX.le r _ (aux_sym_7642 i))⟩ funext_iff.symm
  rw [e] at h
  refine ⟨{P ∈ vanishingIdeal k ((· ∘ π) '' X) | P.totalDegree ≤ _}, fun _ r => r.2, Eq.trans (Set.ext fun y => forall_congr' fun P => imp_congr_left ?_)
    ((congrArg (zeroLocus k) (h.2 _ (.inl rfl)).1).trans (zeroLocus_span _))⟩
  exact (mem_vanishingIdeal_iff.trans forall_mem_image).symm
theorem aux_sym_10253 (aux_sym_3597 : AuxNs5378.aux_sym_1728) (aux_sym_7269 : AuxNs5378.auxDef_10264) (h_step_15251 : AuxNs5378.submoduleIdealAlgHomDef_2) : AuxNs2186.Y.linearMapEvalIUnionDef := by
  refine ⟨fun s => AuxNs5378.U 9 (AuxNs5378.U 9 (aux_decl_53 (s + s + 1))), fun s => (aux_sym_5701.aux_sym_387 (aux_sym_9453 9 _) (aux_sym_5701.aux_sym_387 (aux_lem_27392 _) (aux_sym_5701.aux_decl_289 (j := 1) (.add .aux_decl_256 .aux_decl_256)))).mono, fun s k _ _ _ N l X c => ?_⟩
  obtain ⟨K, _, _, _, u⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : IsAlgClosed K), Uncountable K := let ⟨K, a, b, e, _, _, u, _⟩ := aux_sym_7269 k k; ⟨K, a, b, e, u⟩
  have := aux_sym_9017.aux_sym_7755 k K
  have m := AuxNs5378.aux_le_lem_2112 9 (AuxNs5378.U 9 (aux_decl_53 (s + s + 1)))
  exact ⟨aux_decl_481 (K := K) c fun Y y => (aux_lem_18279 h_step_15251 u (by omega) (aux_lem_31379 y (by omega))).imp fun _ p => ⟨p.1.trans (Nat.cast_le.2 m), p.2.1, fun Z z => ⟨(p.2.2 Z z).1, aux_lem_31379 (p.2.2 Z z).2 m⟩⟩,
    fun M l' f => proj (K := K) c f fun Y y => aux_sym_3763 aux_sym_3597 h_step_15251 u (by omega) (by omega) (by omega) _ (aux_lem_31379 y (by omega))⟩
end AuxNs2186.AuxNs993.Y
