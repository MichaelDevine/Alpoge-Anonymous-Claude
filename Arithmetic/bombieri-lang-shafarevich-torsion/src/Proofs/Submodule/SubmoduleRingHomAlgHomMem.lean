import Proofs.IntermediateField.IntermediateFieldDerivationFinrankDefs
import Proofs.IntermediateField.IntermediateFieldDerivationPoly2

set_option autoImplicit false
namespace aux_sym_9017.AuxNs1025
open MvPowerSeries Set
section
variable {k F K σ ι : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Fintype ι] (τ : F →ₐ[k] MvPowerSeries σ F) {U U' W : Set K} {s s' : MvPowerSeries σ K}
theorem aux_mem_lem_1439 (u : ι → K) (c : ι → F) (h : ∀ i, u i ∈ U) : aux_decl_349 τ u c ∈ aux_sym_4509 τ U :=
  ⟨_, u ∘ (Fintype.equivFin ι).symm, c ∘ (Fintype.equivFin ι).symm, range_subset_iff.2 fun _ => h _,
    ((Fintype.equivFin ι).symm.sum_comp fun i => C (u i) * MvPowerSeries.map (algebraMap F K) (τ (c i))).symm⟩
theorem co (u : ι → K) (c : ι → F) (α : σ →₀ ℕ) : coeff α (aux_decl_349 τ u c) = ∑ i, u i * algebraMap F K (coeff α (τ (c i))) := by
  simp only [aux_decl_349, map_sum, coeff_C_mul, coeff_map]
theorem aux_mem_lem_2389 {u : K} (h : u ∈ U) : C u ∈ aux_sym_4509 τ U := by
  have := aux_mem_lem_1439 τ (fun _ : Unit => u) (fun _ => 1) fun _ => h
  rwa [aux_decl_349, Fintype.sum_unique, map_one, map_one, mul_one] at this
variable {τ}
theorem aux_mem_lem_2744 (a : s ∈ aux_sym_4509 τ U) (b : s' ∈ aux_sym_4509 τ U') (h : ∀ u ∈ U, ∀ u' ∈ U', u * u' ∈ W) : s * s' ∈ aux_sym_4509 τ W := by
  obtain ⟨n, u, c, p, rfl⟩ := a
  obtain ⟨n', u', c', q, rfl⟩ := b
  refine (congrArg (· ∈ aux_sym_4509 τ W) ?_).mp (aux_mem_lem_1439 τ (fun p : Fin n × Fin n' => u p.1 * u' p.2) (fun p => c p.1 * c' p.2) fun i => h _ (p ⟨_, rfl⟩) _ (q ⟨_, rfl⟩))
  simp only [aux_decl_349, Finset.sum_mul_sum, Fintype.sum_prod_type, map_mul]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_mul_mul_comm _ _ _ _
end

variable {k F K : Type} [Field k] [Field F] [Field K] [Algebra k F] [Algebra F K] [Algebra k K] {U : Submodule k K} {N : ℕ}
theorem aux_sym_3389 (n : U ≠ ⊥) : Box k k (U : Set K) N := by
  obtain ⟨u, m, n⟩ := Submodule.exists_mem_ne_zero_of_ne_bot n
  have l : aux_sym_5268 (Empty.elim : Empty → ℕ) (C u) 0 := aux_lem_30075 n
  exact ⟨Empty, inferInstance, inferInstance, Empty.elim, Empty.elim, Algebra.ofId k _, Empty.elim, 0, ⟨⟨aux_sym_8565.2, aux_sym_8565.1, fun i => i.elim⟩, aux_eq_lem_16458, fun _ i => i.elim⟩, fun i => i.elim,
    C u, aux_mem_lem_2389 _ m, l⟩
theorem aux_sym_8407 [CharZero K] (b : Box k F (U : Set K) N) (j N' : ℕ) (h : N' ≤ j * N) : Box k F ((U ^ j :) : Set K) N' := by
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  replace l : aux_sym_5268 ω s γ := l
  obtain ⟨δ, d1, d2⟩ := aux_sym_2745 (fun i => (w i).2) h
  have a : ∀ j, ∃ s ∈ aux_sym_4509 τ ((U ^ j :) : Set K), aux_sym_5268 ω s (j • γ) := fun j => by
    induction j with
    | zero => rw [zero_nsmul]; exact ⟨C 1, aux_mem_lem_2389 τ (Submodule.one_le.1 (pow_zero U).ge), aux_lem_30075 one_ne_zero⟩
    | succ j ih =>
      obtain ⟨s', m', l'⟩ := ih
      rw [succ_nsmul, pow_succ]
      exact ⟨s' * s, aux_mem_lem_2744 m' m fun _ a _ b => Submodule.mul_mem_mul a b, l'.mul l⟩
  obtain ⟨s', m', l'⟩ := low (S := aux_sym_4509 τ ((U ^ j :) : Set K)) (by
    rintro _ ⟨n, u, c, p, rfl⟩ i
    refine ⟨aux_decl_349 τ u fun a => D i (c a), ⟨n, u, fun a => D i (c a), p, rfl⟩, fun α => ?_⟩
    rw [co, co, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [T.aux_sym_1508, map_mul, map_add, map_natCast, map_one, mul_left_comm]) d2 (a j)
  exact ⟨σ, inferInstance, inferInstance, t, D, τ, ω, δ, T, fun i => ⟨(w i).1, d1 i⟩, s', m', l'⟩
theorem aux_sym_6691 (b : Box k F (U : Set K) N) (c : K) (n : c ≠ 0) (U' : Set K) (h : ∀ u ∈ U, c * u ∈ U') : Box k F U' N := by
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  have l' := (aux_lem_30075 (ω := ω) n).mul (s' := s) (γ' := γ) l
  rw [zero_add] at l'
  exact ⟨σ, inferInstance, inferInstance, t, D, τ, ω, γ, T, w, C c * s, aux_mem_lem_2744 (aux_mem_lem_2389 τ (mem_singleton c)) m fun _ e u q => by rw [mem_singleton_iff.1 e]; exact h u q, l'⟩

theorem aux_sym_1193 (aux_sym_7649 : aux_sym_9017.auxDef_12162) (rel : aux_sym_9017.auxDef_3761) (aux_sym_8814 : aux_sym_9017.auxDef_11301) : aux_sym_9017.auxDef_3595 := by
  intro k F K _ _ _ _ _ _ _ _ U N
  have := aux_sym_7755 k K
  refine ⟨aux_sym_3389, fun b => ⟨aux_sym_8407 b, aux_sym_6691 b, ?_⟩⟩
  obtain ⟨σ, _, _, t, D, τ, ω, γ, T, w, s, m, l⟩ := b
  replace l : aux_sym_5268 ω s γ := l
  rintro F' _ _ _ _ _ _ U' ⟨σ', _, _, t', D', τ', ω', γ', T', w', _, ⟨n', u', c', p', rfl⟩, l'⟩
  obtain ⟨M, hM⟩ := exists_gt (Finsupp.weight ω' γ')
  have M0 : 0 < M := (Nat.zero_le _).trans_lt hM
  replace l' : aux_sym_5268 ω' (aux_decl_349 τ' u' c') γ' := l'
  obtain ⟨n, u, c, p, rfl⟩ := m
  have := aux_sym_7755 k F'
  have fg : AuxNs15 k F' := AuxNs15.trans T.fg T'.fg
  obtain ⟨E, aux_sym_4243, -⟩ := (aux_sym_7649 k F' fg (σ ⊕ σ') _ (alg_hom_lem_93 T.tb T'.tb)).1
  obtain ⟨θ, Θ⟩ := (aux_sym_8814.1 k F' fg _ _ E aux_sym_4243).1
  have r := (rel k F F' _ σ' _ E D' .inr aux_sym_4243 T'.toAuxStruct153 (by
    rintro (i | i) h
    exacts [⟨t i, rfl⟩, (h ⟨i, rfl⟩).elim])).1
  have e1 := aux_sym_158 .inl (algebraMap F F') (τ := τ) (τ' := θ) (D := fun i => D i) (D' := fun i => E i) T.const Θ.const T.aux_sym_1508 Θ.aux_sym_1508 fun i => aux_sym_9322 T.tb (D i) (E (.inl i)) fun j =>
    (aux_sym_4243.dual (.inl i) (.inl j)).trans (by
      rw [T.dual, apply_ite (algebraMap F F'), map_one, map_zero]
      exact if_congr Sum.inl_injective.eq_iff rfl rfl)
  have e2 : ∀ α f, coeff (Finsupp.embDomain .inr α) (θ f) = coeff α (τ' f) := aux_sym_158 .inr (RingHom.id F') (τ := τ') (τ' := θ) (D := fun i => D' i) (D' := fun i => E i) T'.const Θ.const T'.aux_sym_1508 Θ.aux_sym_1508 r
  choose q a x hx using fun i => Submodule.mem_span_set'.1 (p' ⟨i, rfl⟩)
  have L1 := l.aux_sym_240 .inl (ω' := Sum.elim (fun i => M * ω i) ω') (t := aux_decl_349 θ u fun i => algebraMap F F' (c i)) M0 (fun _ => rfl)
    (fun α => by
      rw [co, co]
      exact Finset.sum_congr rfl fun i _ => by rw [e1, ← IsScalarTower.algebraMap_apply]) (by
      rintro β (i | i) h z y
      · exact (h ⟨i, rfl⟩).elim
      refine (y ((co _ _ _ _).trans (Finset.sum_eq_zero fun b _ => ?_))).elim
      rw [aux_sym_7754 (i := .inr i) (fun α => ?_) z, map_zero, mul_zero]
      rw [← Θ.aux_sym_1508, show E (.inr i) _ = 0 from (r i _).trans ((D' i).map_algebraMap (c b)), map_zero θ])
  have L2 := l'.aux_sym_240 .inr (ω' := Sum.elim (fun i => M * ω i) ω') (t := aux_decl_349 θ (fun b : Σ i, Fin (q i) => (x b.1 b.2 : K)) fun b => algebraMap F F' (a b.1 b.2) * c' b.1) one_pos
    (fun i => (one_mul (ω' i)).symm) (fun α => by
      rw [co, co, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← hx i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [e2, map_mul τ', τ'.commutes, MvPowerSeries.algebraMap_apply, coeff_C_mul, Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, mul_left_comm, mul_assoc]) (by
      rintro β (i | i) h - -
      · exact (one_mul _).trans_lt (hM.trans_le (Nat.le_mul_of_pos_right M (w i).1))
      · exact (h ⟨i, rfl⟩).elim)
  refine ⟨σ ⊕ σ', inferInstance, inferInstance, _, E, θ, Sum.elim (fun i => M * ω i) ω', Finsupp.embDomain .inl γ + Finsupp.embDomain .inr γ', Θ, ?_, _,
    aux_mem_lem_2744 (U := U) (U' := U') (aux_mem_lem_1439 θ u (fun i => algebraMap F F' (c i)) fun i => p ⟨i, rfl⟩)
      (aux_mem_lem_1439 θ (fun b : Σ i, Fin (q i) => (x b.1 b.2 : K)) (fun b => algebraMap F F' (a b.1 b.2) * c' b.1) fun b => (x b.1 b.2).2) fun _ a _ b => Submodule.mul_mem_mul a b, L1.mul L2⟩
  rintro (i | i)
  · exact ⟨Nat.mul_pos M0 (w i).1, ((aux_sym_10448 γ γ').1 i).trans (w i).2⟩
  · exact ⟨(w' i).1, ((aux_sym_10448 γ γ').2 i).trans (w' i).2⟩
end aux_sym_9017.AuxNs1025
