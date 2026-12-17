import Proofs.IntermediateField.IntermediateFieldPolyFinrank3
set_option autoImplicit false

namespace aux_sym_10004.C
open AuxNs Polynomial
noncomputable section
variable {k Φ E L : Type} [Field k] [IsAlgClosed k] [CharZero k] [Field Φ] [Algebra k Φ] [AuxNs699 k Φ]
  [Field E] [Algebra k E] [AuxNs699 k E] [Field L] [Algebra k L] [AuxNs699 k L]

def aux_sym_8954 (O : aux_sym_9762 k Φ) (a : Φ) : Prop := ∀ v, v ≠ O → v.aux_sym_10637 a 0
structure aux_sym_567 (O : aux_sym_9762 k Φ) (x : Φ) : Prop where
  reg : aux_sym_8954 O x
  neg : O.aux_sym_61 x < 0
  min : ∀ a, aux_sym_8954 O a → O.aux_sym_61 a < 0 → O.aux_sym_61 a ≤ O.aux_sym_61 x
variable {O : aux_sym_9762 k Φ} {a x : Φ}

omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem aux_lem_1161 (v : aux_sym_9762 k Φ) {n : ℤ} (hn : n ≤ 0) : v.aux_sym_10637 a n ↔ n ≤ v.aux_sym_61 a :=
  v.aux_sym_6017.trans ⟨fun h => h.elim (fun e => by simpa [e] using hn) id, .inr⟩
theorem aux_sym_8954.aux_lem_15331 (h : aux_sym_8954 O a) : (aux_sym_377 k a : ℤ) = max (-O.aux_sym_61 a) 0 := by
  rw [← sum_eq_lem_668, finsum_eq_single _ O fun v aux_sym_6589 => max_eq_right (neg_nonpos.2 ((aux_lem_1161 v le_rfl).1 (h v aux_sym_6589)))]
theorem aux_sym_8954.const (h : aux_sym_8954 O a) (h0 : 0 ≤ O.aux_sym_61 a) : ∃ c : k, a = algebraMap k Φ c := by
  by_contra e
  have h1 := aux_lem_386 (aux_iff_lem_63.2 (not_exists.1 e))
  have h2 := h.aux_lem_15331
  omega
omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem aux_sym_8954.aux_sym_3151 (h : aux_sym_8954 O x) (α β : k) : aux_sym_8954 O (α • x + algebraMap k Φ β) :=
  fun v aux_sym_6589 => ((h v aux_sym_6589).smul α).add (v.aux_sym_1816 β)
theorem aux_sym_567.aux_sym_378 (h : aux_sym_567 O x) (ha : aux_sym_8954 O a) (h1 : O.aux_sym_61 x ≤ O.aux_sym_61 a) : ∃ α β : k, a = α • x + algebraMap k Φ β := by
  have x0 : x ≠ 0 := fun e => by simpa [e] using h.neg
  obtain ⟨α, hα⟩ := O.aux_lem_9818 (u := a * x⁻¹) (by
    simpa using ((O.aux_lem_9524 a).mono h1).mul (O.aux_lem_9524 x⁻¹))
  have h2 := hα.mul (O.aux_lem_9524 x)
  rw [sub_mul, inv_mul_cancel_right₀ x0, ← Algebra.smul_def, aux_lem_1161 _ (by have := h.neg; omega)] at h2
  have h3 : aux_sym_8954 O (a - α • x) := fun v aux_sym_6589 => (ha v aux_sym_6589).aux_sym_60 ((h.reg v aux_sym_6589).smul α)
  obtain ⟨β, e⟩ := h3.const (by_contra fun n => by have := h.min _ h3 (not_le.1 n); omega)
  exact ⟨α, β, by rw [← e, add_sub_cancel]⟩
omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem aux_sym_567.aux_sym_3151 (h : aux_sym_567 O x) {α : k} (hα : α ≠ 0) (β : k) :
    aux_sym_567 O (α • x + algebraMap k Φ β) ∧ O.aux_sym_61 (α • x + algebraMap k Φ β) = O.aux_sym_61 x := by
  have h1 := (aux_lem_1161 O h.neg.le).1 (((O.aux_lem_9524 x).smul α).add ((O.aux_sym_1816 β).mono h.neg.le))
  have h2 : O.aux_sym_61 (α • x + algebraMap k Φ β) < 0 := by_contra fun n => by
    have h3 := (((aux_lem_1161 O le_rfl).2 (not_lt.1 n)).aux_sym_60 (O.aux_sym_1816 β)).smul α⁻¹
    rw [add_sub_cancel_right, inv_smul_smul₀ hα, aux_lem_1161 O le_rfl] at h3
    exact h3.not_gt h.neg
  exact ⟨⟨h.reg.aux_sym_3151 α β, h2, fun a b c => (h.min a b c).trans h1⟩, (h.min _ (h.reg.aux_sym_3151 α β) h2).antisymm h1⟩
omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem aux_le_lem_1747 (h : aux_sym_8954 O a) (h0 : O.aux_sym_61 a < 0) : ∃ x, aux_sym_567 O x ∧ O.aux_sym_61 a ≤ O.aux_sym_61 x := by
  obtain ⟨_, ⟨x, h1, h2, rfl⟩, h3⟩ := Int.exists_greatest_of_bdd (P := fun n => ∃ x, aux_sym_8954 O x ∧ n < 0 ∧ O.aux_sym_61 x = n)
    ⟨0, fun _ ⟨_, _, e, _⟩ => e.le⟩ ⟨_, a, h, h0, rfl⟩
  exact ⟨x, ⟨h1, h2, fun b c d => h3 _ ⟨b, c, d, rfl⟩⟩, h3 _ ⟨a, h, h0, rfl⟩⟩

theorem aux_sym_567.aux_decl_413 (h : aux_sym_567 O x) {m n : ℕ} (hm : -(m : ℤ) ≤ O.aux_sym_61 x) (S : Finset (aux_sym_9762 k Φ)) (hS : O ∉ S)
    (hn : m * n < S.card) : ∃ V : Finset k, n < V.card ∧ ∀ c ∈ V, ∃ v ∈ S, v.aux_sym_10637 (x - algebraMap k Φ c) 1 := by
  classical
  choose! c hc using fun v (aux_sym_6589 : v ∈ S) => v.aux_lem_9818 (h.reg v fun e => hS (e ▸ aux_sym_6589))
  refine ⟨S.image c, Nat.lt_of_mul_lt_mul_left (hn.trans_le (Finset.card_le_mul_card_image S m fun b _ => ?_)),
    fun b hb => (Finset.mem_image.1 hb).elim fun v e => ⟨v, e.1, by rw [← e.2]; exact hc v e.1⟩⟩
  obtain ⟨h1, h2⟩ := h.aux_sym_3151 one_ne_zero (-b)
  rw [one_smul, map_neg, ← sub_eq_add_neg] at h1 h2
  have h0 : x - algebraMap k Φ b ≠ 0 := fun e => by simpa [e] using h1.neg
  obtain ⟨T, t1, t2⟩ := finset_sum_lem_13 (k := k) (x - algebraMap k Φ b)
  have h3 := Finset.card_le_card (show S.filter (c · = b) ⊆ T from fun v aux_sym_6589 => by
    obtain ⟨e1, rfl⟩ := Finset.mem_filter.1 aux_sym_6589
    exact (t1 v).2 ((v.aux_iff_lem_29 h0).1 (hc v e1)))
  have h4 := Finset.card_nsmul_le_sum T _ (1 : ℤ) fun v aux_sym_6589 => (t1 v).1 aux_sym_6589
  rw [t2, h1.reg.aux_lem_15331, h2, nsmul_one] at h4
  omega

omit [IsAlgClosed k] [CharZero k] [AuxNs699 k Φ] in
theorem coeff_sum_mem_of_finset_lem (W : aux_sym_9762 k Φ) {ι : Type} (s : Finset ι) (ρ : ι → Φ) (n : ι → ℤ) (h : ∀ i, n i ≤ 0 ∧ W.aux_sym_10637 (ρ i) (n i)) :
    ∀ j, W.aux_sym_10637 ((∏ i ∈ s, (X - C (ρ i))).coeff j) (∑ i ∈ s, n i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro j; rw [Finset.prod_empty, coeff_one]; split_ifs; exacts [W.aux_sym_6020, W.aux_sym_9741 _]
  | insert i s hi ih =>
    intro j
    rw [Finset.prod_insert hi, Finset.sum_insert hi, sub_mul, coeff_sub, coeff_C_mul]
    refine aux_sym_9762.aux_sym_10637.aux_sym_60 ?_ ((h i).2.mul (ih j))
    rcases j with _ | j
    · rw [coeff_X_mul_zero]; exact W.aux_sym_9741 _
    · rw [coeff_X_mul]; exact (ih j).mono (by have := (h i).1; omega)

theorem eq_of_alg_hom_lem_243 {M : Type} [Field M] [Algebra k M] [AuxNs699 k M] (φ : E →ₐ[k] L) (ψ : L →ₐ[k] M) :
    aux_sym_332 (ψ.comp φ) = aux_sym_332 ψ * aux_sym_332 φ := by
  obtain ⟨t, h1, -⟩ := AuxNs699.out (k := k) (Φ := E)
  have h2 := aux_le_lem_6376 (k := k) ![t, 1] 0 1
  have h3 := aux_lem_386 h1
  have h4 := (aux_eq_lem_6672 (ψ.comp φ) ![t, 1]).symm.trans (aux_eq_lem_6672 ψ fun i => φ (![t, 1] i))
  rw [aux_eq_lem_6672 φ, ← mul_assoc] at h4
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, div_one] at h2
  exact_mod_cast mul_right_cancel₀ (by omega) h4

theorem poly_ring_hom_eq_zero_of_alg_hom_lem (φ : E →ₐ[k] L) {O : aux_sym_9762 k L} {x : L} (h : aux_sym_8954 O x) (h0 : O.aux_sym_61 x ≤ 0) :
    ∃ p : E[X], p.Monic ∧ Irreducible p ∧ p.natDegree ≤ aux_sym_332 φ ∧ p.eval₂ (φ : E →+* L) x = 0 ∧
      (∀ q : E[X], q.degree < p.degree → q.eval₂ (φ : E →+* L) x = 0 → q = 0) ∧
      ∀ j, aux_sym_8954 (aux_sym_81 φ O) (p.coeff j) ∧ O.aux_sym_61 x ≤ (aux_sym_81 φ O).aux_sym_61 (p.coeff j) := by
  classical
  letI : Algebra E L := (φ : E →+* L).toAlgebra
  haveI : IsScalarTower k E L := .of_algebraMap_eq fun c => (φ.commutes c).symm
  have e0 : Module.finrank E L = aux_sym_332 φ :=
    Algebra.finrank_eq_of_equiv_equiv φ.equivFieldRange.toRingEquiv (RingEquiv.refl L) (RingHom.ext fun _ => rfl)
  haveI : FiniteDimensional E L := Module.finite_of_finrank_pos (e0 ▸ lt_of_alg_hom_lem_17 φ)
  have hx : IsIntegral E x := .of_finite E x
  let M := IntermediateField.normalClosure E L (AlgebraicClosure L)
  let j : E →ₐ[k] M := IsScalarTower.toAlgHom k E M
  haveI : AuxNs699 k M := by
    obtain ⟨t, h1, -⟩ := AuxNs699.out (k := k) (Φ := E)
    have := (aux_le_lem_2555 (k := k) (Φ := E)).1
    have : Algebra.EssFiniteType k M := .comp k E M
    have h2 : Transcendental k (algebraMap E M t) := (transcendental_algebraMap_iff (algebraMap E M).injective).2 h1
    refine ⟨_, h2, aux_lem_3628 ?_ h2⟩
    rw [← trdeg_add_eq k E, trdeg_eq_zero (R := E) (A := M), add_zero]
    exact aux_le_lem_2555.2
  have sp : ((minpoly E x).map (algebraMap E M)).Splits := by
    rw [← minpoly.algebraMap_eq (algebraMap L M).injective]
    exact Normal.splits inferInstance _
  have e1 := sp.eq_prod_roots_of_monic ((minpoly.monic hx).map _)
  have e2 := (card_roots' ((minpoly E x).map (algebraMap E M))).trans (natDegree_map_le.trans (minpoly.natDegree_le x))
  have aux_sym_7858 : ∀ ρ ∈ ((minpoly E x).map (algebraMap E M)).roots, ∃ ψ : L →ₐ[k] M, ψ x = ρ ∧ ψ.comp φ = j := fun ρ hρ => by
    obtain ⟨σ, hσ⟩ := minpoly.exists_algEquiv_of_root' (K := E) (x := ρ) (y := algebraMap L M x) (.of_finite E _) (by
      rw [minpoly.algebraMap_eq (algebraMap L M).injective, aeval_def, ← eval_map]
      exact isRoot_of_mem_roots hρ)
    exact ⟨((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).restrictScalars k, hσ,
      AlgHom.ext ((σ : M →ₐ[E] M).comp (IsScalarTower.toAlgHom E L M)).commutes⟩
  obtain ⟨n, ρ, aux_sym_755⟩ : ∃ (n : ℕ) (ρ : Fin n → M), ((minpoly E x).map (algebraMap E M)).roots = Finset.univ.val.map ρ := by
    induction ((minpoly E x).map (algebraMap E M)).roots using Quotient.inductionOn with
    | h l => exact ⟨_, l.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩
  rw [aux_sym_755] at e1 e2 aux_sym_7858
  rw [Multiset.card_map, Finset.card_val, Finset.card_fin, e0] at e2
  choose ψ p1 p2 using fun i => aux_sym_7858 _ (Multiset.mem_map_of_mem ρ (Finset.mem_univ_val i))
  have key : ∀ (W : aux_sym_9762 k M) i, W.aux_sym_10637 (j ((minpoly E x).coeff i))
      (∑ l, if aux_sym_81 (ψ l) W = O then aux_sym_204 (ψ l) W * O.aux_sym_61 x else 0) := fun W i => by
    have h1 := coeff_sum_mem_of_finset_lem W Finset.univ ρ (fun l => if aux_sym_81 (ψ l) W = O then aux_sym_204 (ψ l) W * O.aux_sym_61 x else 0) (fun l => by
      rw [← p1]
      split_ifs with e
      · exact ⟨mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0, (iff_of_alg_hom_lem_15 _ _ _ _).2 (e ▸ O.aux_lem_9524 x)⟩
      · exact ⟨le_rfl, (iff_of_alg_hom_lem_22 _ _ _).2 (h _ e)⟩) i
    rw [Multiset.map_map] at e1
    rwa [show ∏ l, (X - C (ρ l)) = _ from e1.symm, coeff_map] at h1
  have aux_sym_4713 : ∀ l W, aux_sym_81 (ψ l) W = O → aux_sym_81 j W = aux_sym_81 φ O := fun l W e => by rw [← p2 l, aux_eq_lem_2257, e]
  refine ⟨_, minpoly.monic hx, minpoly.irreducible hx, e0 ▸ minpoly.natDegree_le x, minpoly.aeval E x,
    fun q a b => by_contra fun c => (minpoly.degree_le_of_ne_zero E x c b).not_gt a, fun i => ⟨fun v aux_sym_6589 => ?_, ?_⟩⟩
  · obtain ⟨W, rfl⟩ := aux_surjective_lem_26 j v
    have h1 := key W i
    rwa [Finset.sum_eq_zero fun l _ => if_neg fun e => aux_sym_6589 (aux_sym_4713 l W e), iff_of_alg_hom_lem_22] at h1
  have h1 : ∑ W ∈ aux_sym_124 j (aux_sym_81 φ O), ∑ l, (if aux_sym_81 (ψ l) W = O then aux_sym_204 (ψ l) W * O.aux_sym_61 x else 0) ≤
      ∑ W ∈ aux_sym_124 j (aux_sym_81 φ O), aux_sym_204 j W * (aux_sym_81 φ O).aux_sym_61 ((minpoly E x).coeff i) :=
    Finset.sum_le_sum fun W hW => by
      rw [← aux_iff_lem_755.1 hW, ← aux_eq_lem_12350]
      refine (aux_lem_1161 W (Finset.sum_nonpos fun l _ => ?_)).1 (key W i)
      split_ifs
      exacts [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) h0, le_rfl]
  have h2 : ∀ l, ∑ W ∈ aux_sym_124 j (aux_sym_81 φ O), (if aux_sym_81 (ψ l) W = O then aux_sym_204 (ψ l) W * O.aux_sym_61 x else 0) =
      aux_sym_332 (ψ l) * O.aux_sym_61 x := fun l => by
    rw [← Finset.sum_filter, ← Finset.sum_mul, ← Nat.cast_sum, ← sum_lem_28 (ψ l) O]
    congr 3
    ext W
    simp only [Finset.mem_filter, aux_iff_lem_755]
    exact ⟨fun e => e.2, fun e => ⟨aux_sym_4713 l W e, e⟩⟩
  have h3 : ∑ l, aux_sym_332 (ψ l) ≤ aux_sym_332 j := Nat.le_of_mul_le_mul_right (by
    rw [Finset.sum_mul]
    simp only [← eq_of_alg_hom_lem_243, p2, Finset.sum_const, Finset.card_fin, smul_eq_mul]
    rw [mul_comm]
    exact Nat.mul_le_mul_left _ e2) (lt_of_alg_hom_lem_17 φ)
  rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => h2 l, ← Finset.sum_mul, ← Finset.sum_mul, ← Nat.cast_sum,
    ← Nat.cast_sum, sum_lem_28] at h1
  exact le_of_mul_le_mul_left ((mul_le_mul_of_nonpos_right (Nat.cast_le.2 h3) h0).trans h1) (Nat.cast_pos.2 (lt_of_alg_hom_lem_17 j))

theorem aux_sym_302 (φ : E →ₐ[k] L) {O : aux_sym_9762 k L} {x : L} {z : E} (h : aux_sym_567 O x) (h' : aux_sym_567 (aux_sym_81 φ O) z) :
    O.aux_sym_61 x ≤ (aux_sym_81 φ O).aux_sym_61 z ∧ ((aux_sym_81 φ O).aux_sym_61 z ≤ O.aux_sym_61 x → ∃ (m : ℕ) (α β : ℕ → k), 0 < m ∧ m ≤ aux_sym_332 φ ∧
      (m = 1 → aux_sym_332 φ = 1) ∧ x ^ m + ∑ i ∈ Finset.range m, (α i • φ z + algebraMap k L (β i)) * x ^ i = 0 ∧
      (∀ α' β' : ℕ → k, ∑ i ∈ Finset.range m, (α' i • φ z + algebraMap k L (β' i)) * x ^ i = 0 →
        ∀ i < m, α' i = 0 ∧ β' i = 0) ∧
      ∀ c : k, c ^ m + ∑ i ∈ Finset.range m, β i * c ^ i = 0 → ∑ i ∈ Finset.range m, α i * c ^ i ≠ 0) := by
  obtain ⟨p, p1, p2, aux_sym_838, aux_sym_2364, aux_sym_7726, aux_sym_8279⟩ := poly_ring_hom_eq_zero_of_alg_hom_lem φ h.reg h.neg.le
  have aux_sym_4382 := O.aux_lem_29045 h.neg.ne
  have m0 := p2.natDegree_pos
  have le : O.aux_sym_61 x ≤ (aux_sym_81 φ O).aux_sym_61 z := by_contra fun n => by
    obtain ⟨q, rfl⟩ := (mem_lifts (f := algebraMap k E) p).1 ((lifts_iff_coeff_lifts p).2 fun i =>
      ((aux_sym_8279 i).1.const (by_contra fun e => n ((aux_sym_8279 i).2.trans (h'.min _ (aux_sym_8279 i).1 (not_le.1 e))))).imp fun _ => Eq.symm)
    refine aux_sym_4382 ⟨q, fun e => p1.ne_zero (by rw [e, Polynomial.map_zero]), ?_⟩
    rwa [eval₂_map, φ.comp_algebraMap] at aux_sym_2364
  refine ⟨le, fun ge => ?_⟩
  choose α β e using fun i => h'.aux_sym_378 (aux_sym_8279 i).1 (ge.trans (aux_sym_8279 i).2)
  have aux_sym_6281 : ∀ α' β' : ℕ → k, ∑ i ∈ Finset.range p.natDegree, (α' i • φ z + algebraMap k L (β' i)) * x ^ i = 0 →
      ∀ i < p.natDegree, α' i = 0 ∧ β' i = 0 := fun α' β' r i hi => by
    have h1 := congrArg (coeff · i) (aux_sym_7726 (∑ i ∈ Finset.range p.natDegree, C (α' i • z + algebraMap k E (β' i)) * X ^ i)
      (by rw [Finset.sum_range, degree_eq_natDegree p1.ne_zero]; exact degree_sum_fin_lt _)
      (by simpa [eval₂_finset_sum] using r))
    simp only [finset_sum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range, hi, if_true, coeff_zero] at h1
    have h2 : α' i = 0 := by_contra fun n => by simpa [h1] using (h'.aux_sym_3151 n (β' i)).1.neg
    exact ⟨h2, by simpa [h2] using h1⟩
  have rel : x ^ p.natDegree + ∑ i ∈ Finset.range p.natDegree, (α i • φ z + algebraMap k L (β i)) * x ^ i = 0 := by
    rw [p1.as_sum] at aux_sym_2364
    simpa [eval₂_finset_sum, e] using aux_sym_2364
  refine ⟨_, α, β, m0, aux_sym_838, fun e1 => ?_, rel, aux_sym_6281, fun c r r' => ?_⟩
  · rw [e1, Finset.sum_range_one, pow_one, pow_zero, mul_one, add_eq_zero_iff_neg_eq] at rel
    have a0 : α 0 ≠ 0 := fun n => by simpa [n, h.neg.ne] using congrArg O.aux_sym_61 rel
    obtain ⟨-, a2⟩ := h'.aux_sym_3151 a0 (β 0)
    have a3 : ∀ w, w.aux_sym_61 x = aux_sym_204 φ w * (aux_sym_81 φ w).aux_sym_61 (α 0 • z + algebraMap k E (β 0)) := fun w => by
      rw [← aux_eq_lem_12350, map_add, map_smul, φ.commutes, ← rel, aux_sym_9762.aux_sym_285]
    have aux_sym_6438 := a3 O
    rw [a2, ← le.antisymm ge, eq_comm, mul_eq_right₀ h.neg.ne] at aux_sym_6438
    rw [← sum_lem_28 φ (aux_sym_81 φ O), Finset.sum_eq_single_of_mem O (aux_iff_lem_755.2 rfl) fun w hw n => ?_]
    · exact_mod_cast aux_sym_6438
    have aux_sym_6135 := (aux_lem_1161 w le_rfl).1 (h.reg w n)
    rw [a3, aux_iff_lem_755.1 hw, a2] at aux_sym_6135
    exact absurd (mul_neg_of_pos_of_neg (Nat.cast_pos.2 (lt_of_alg_hom_lem_26 φ w)) h'.neg) aux_sym_6135.not_gt
  · have h1 : p.IsRoot (algebraMap k E c) := by
      have h2 := congrArg (algebraMap k E) r
      have h3 := congrArg (fun t => z * algebraMap k E t) r'
      rw [IsRoot, p1.as_sum]
      simp only [map_add, map_sum, map_mul, map_pow, map_zero, Finset.mul_sum, mul_zero] at h2 h3
      simp only [eval_add, eval_pow, eval_X, eval_finset_sum, eval_mul, eval_C, e, add_mul, Finset.sum_add_distrib,
        Algebra.smul_def, mul_comm _ z, mul_assoc, h3, zero_add, h2]
    rw [← eq_of_monic_of_associated (monic_X_sub_C _) p1
      ((irreducible_X_sub_C _).associated_of_dvd p2 (dvd_iff_isRoot.2 h1))] at aux_sym_2364
    exact aux_iff_lem_63.1 aux_sym_4382 c (by simpa [sub_eq_zero] using aux_sym_2364)

end
end aux_sym_10004.C
