import Proofs.Derivation.DerivationMvpolyPolyEq15
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace aux_sym_10004.aux_sym_1358
open MvPolynomial aux_sym_10583 AuxNs aux_sym_10004.AuxNs3998
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

theorem aux_sym_216 (hV : numberFieldDerivationFinrankDef) (aux_sym_5256 : auxDef_2537) {m : ℕ → ℕ} {ι : ℕ → Fin 3 → aux_sym_7951 aux_sym_7787 1} {q : ℕ → aux_sym_7951 aux_sym_7787 2}
    (hp : ∀ n, aux_sym_7730 (m n) (ι n) (q n)) (hm : Tendsto m auxDef_11078 atTop) : Core m ι := by
  intro B _ f hf
  classical
  obtain ⟨σ, T, hT, g1, tr⟩ := aux_lem_52
  obtain ⟨E, hE⟩ := σ.aux_lem_443
  obtain ⟨φ, hφ⟩ := ring_hom_eventually_eq_lem_2 (algebraMap aux_sym_7787 E)
  have n0 : ∀ a : Polynomial aux_sym_7787, a ≠ 0 → Polynomial.aeval T a ≠ 0 := fun a h e => h (transcendental_iff.1 tr a e)
  have aux_sym_6232 : ∀ i, AuxNs781 (X i : aux_sym_7951 Q 2) := fun i => (AuxNs781.mvpoly_eq_lem_164 (isHomogeneous_X _ i) (X_ne_zero i)).1
  have N := fun F h => nz aux_sym_5256 hp hm (F := F) h
  have aux_sym_3501 : ∀ n i, (aux_sym_1602 (ι n i)).natDegree ≤ m n := fun n i => (mvpoly_poly_le_lem _
    (fun j => by fin_cases j <;> simp) _).trans ((hp n).hom.1 i).totalDegree_le
  generalize hx : (fun n i => aux_sym_1602 (ι n i)) = x
  simp only [show ∀ n i, aux_sym_1602 (ι n i) = x n i from fun n i => congrFun (congrFun hx n) i] at N aux_sym_3501 ⊢
  have x0 : ∀ᶠ n in auxDef_11078, ∀ i, x n i ≠ 0 := eventually_all.2 fun i =>
    ((N _ (aux_sym_6232 i)).and (mvpoly_eventually_eq_lem_7 (K := aux_sym_7787) i)).mono fun n h e => h.1 ((congrArg _ h.2).trans ((aeval_X _ _).trans e))
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Fin 3 → E, ∀ n i,
      (w n i : σ.Q) = Polynomial.aeval T (x n i) / Polynomial.aeval T (x n 0) := by
    have : ∀ a : Polynomial aux_sym_7787, Polynomial.aeval T a ∈ E := fun a => by
      rw [Polynomial.aeval_eq_sum_range]
      exact sum_mem fun i _ => E.smul_mem (pow_mem ((hE T).2 hT) i)
    exact ⟨fun n i => ⟨_, div_mem (this _) (this _)⟩, fun _ _ => rfl⟩
  obtain ⟨ξ, hξ⟩ := eventually_eq_lem_3 w
  have ev : ∀ F : aux_sym_7951 Q 2, ∀ᶠ n in auxDef_11078, ((aux_sym_5381 (eval₂Hom φ ξ F) n : E) : σ.Q) =
      aeval (fun i => (w n i : σ.Q)) (aux_sym_158 n F) :=
    fun F => by
    induction F using MvPolynomial.induction_on with
    | C a =>
      filter_upwards [hφ a, mvpoly_eventually_eq_lem_3 (τ := Fin 3) a] with n h1 h2
      rw [eval₂Hom_C, h1, h2, aeval_C]; rfl
    | add p r a b =>
      filter_upwards [a, b, aux_lem_12587 p r, eventually_eq_lem_37 (eval₂Hom φ ξ p) (eval₂Hom φ ξ r)] with n h1 h2 h3 h4
      rw [map_add, h4, h3, map_add, ← h1, ← h2]; rfl
    | mul_X p i a =>
      filter_upwards [a, hξ, eventually_eq_of_mvpoly_lem p (X i), mvpoly_eventually_eq_lem_7 (K := aux_sym_7787) i, eventually_eq_lem_26 (eval₂Hom φ ξ p) (ξ i)] with n h1 h2 h3 h4 h5
      rw [map_mul, eval₂Hom_X', h5, h3, h4, map_mul, aeval_X, ← h1, ← h2]; rfl
  have hh : ∀ n (H : aux_sym_7951 aux_sym_7787 2) e, H.IsHomogeneous e → aeval (fun i => (w n i : σ.Q)) H =
      Polynomial.aeval T (aeval (x n) H) / Polynomial.aeval T (x n 0) ^ e := fun n H e h => by
    rw [← AlgHom.comp_apply, comp_aeval, div_eq_inv_mul, ← inv_pow, ← aeval_eq_lem_68 h]
    exact congrArg (aeval · H) (_root_.funext fun i => (hw n i).trans (div_eq_inv_mul _ _))
  let f' : Option {β // aux_sym_7980 (f β) ≠ 0} → Fin 2 → aux_sym_7951 Q 2 := fun o => o.elim (fun i => X i.succ) fun β => f β.1
  have hf' : ∀ o i, AuxNs781 (f' o i) := by rintro (_ | β) i; exacts [aux_sym_6232 _, hf _ _]
  have aux_sym_7167 : aux_sym_7980 (f' none) = 1 := by simp [f', aux_sym_7980]
  obtain ⟨D, D1, hD⟩ : ∃ D : ℕ, 1 ≤ D ∧ ∀ o i, (f' o i).totalDegree ≤ D :=
    ⟨(Finset.univ.sup fun p : _ × _ => (f' p.1 p.2).totalDegree) + 1, Nat.le_add_left _ _, fun o i =>
      (Finset.le_sup (f := fun p : _ × _ => (f' p.1 p.2).totalDegree) (Finset.mem_univ (o, i))).trans (Nat.le_succ _)⟩
  obtain ⟨τ, _, t, G, M, e, t0, hG⟩ := ennreal_finset_ne_zero_of_ring_hom_lem hV (k := Q) φ ξ
    (eventually_iff_lem_19.2 (by
      filter_upwards [hξ, x0, eventually_eq_lem_14 (K := E)] with n h1 h2 h3
      exact (congrFun h1 0).trans ((Subtype.ext ((hw n 0).trans (div_self (n0 _ (h2 0))))).trans h3.symm)))
    (fun F h c => by
      obtain ⟨n, h1, h2, h3, h4⟩ := ((ev F).and ((eventually_iff_lem_7.1 c).and ((N F h).and x0))).exists
      rw [h2, hh n _ _ (aux_lem_33040 h.2 n)] at h1
      exact div_ne_zero (n0 _ h3) (pow_ne_zero _ (n0 _ (h4 0))) h1.symm)
    f' hf' (fun o => (AuxNs781.mvpoly_eq_lem_164 (mvpoly_lem_102 (hf' o)) (by
      rcases o with _ | β
      exacts [aux_sym_7167 ▸ one_ne_zero, β.2])).1) (ε := 1 / D) (by positivity)
  let 𝓗 : Fin 3 ⊕ τ ⊕ _ × Fin 2 → aux_sym_7951 Q 2 := Sum.elim X (Sum.elim (fun l => C (t l)) fun p => f' p.1 p.2)
  let J := fun o => eval₂Hom φ ξ (aux_sym_7980 (f' o)) / eval₂Hom φ ξ (f' o 0 * f' o 1 * C (∏ l, t l))
  filter_upwards [eventually_eq_of_ring_hom_finset_lem E.val.toRingHom (G ∪ (Finset.univ.image J ∪ Finset.univ.image fun o => eval₂Hom φ ξ (𝓗 o))),
    x0, eventually_all.2 fun o => (ev (𝓗 o)).and (mvpoly_eventually_eq_lem_6 (𝓗 o)), eventually_all.2 fun o => (eventually_eq_lem_40 (eval₂Hom φ ξ (aux_sym_7980 (f' o)))
      (eval₂Hom φ ξ (f' o 0 * f' o 1 * C (∏ l, t l)))).and
      ((ev (aux_sym_7980 (f' o))).and ((ev (f' o 0 * f' o 1 * C (∏ l, t l))).and ((eventually_eq_of_mvpoly_lem (f' o 0 * f' o 1) (C (∏ l, t l))).and
        (N _ ((hf' o 0).mul (hf' o 1)))))), mvpoly_eventually_eq_lem_3 (τ := Fin 3) (∏ l, t l),
    eventually_ne_zero_lem_8 (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => t0 l),
    eventually_all.2 fun l => (mvpoly_eventually_eq_lem_3 (τ := Fin 3) (t l)).and (eventually_ne_zero_lem_8 (t0 l)), eventually_all.2 (mvpoly_eventually_eq_lem_7 (K := aux_sym_7787) (τ := Fin 3)),
    eventually_eq_of_mvpoly_lem (X 1 : aux_sym_7951 Q 2) (X 2), mvpoly_eventually_eq_lem_3 (τ := Fin 3) (1 : Q), eventually_eq_lem_14 (K := aux_sym_7787)]
    with n ⟨z, hz⟩ x0 a1 a2 a3 aux_sym_6438 aux_sym_6135 aux_sym_1912 a7 aux_sym_10581 aux_sym_6807
  have v1 : ∀ o, z.val (eval₂Hom φ ξ (𝓗 o)) = aeval (fun i => (w n i : σ.Q)) (aux_sym_158 n (𝓗 o)) := fun o =>
    (hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ o))))).2.trans
      (a1 o).1
  have v2 : ∀ o, z.val (J o) = aeval (fun i => (w n i : σ.Q)) (aux_sym_158 n (aux_sym_7980 (f' o))) /
      (aeval (fun i => (w n i : σ.Q)) (aux_sym_158 n (f' o 0 * f' o 1)) * algebraMap aux_sym_7787 σ.Q (aux_sym_5381 (∏ l, t l) n)) := fun o => by
    obtain ⟨aux_sym_8407, aux_sym_6691, aux_sym_5404, aux_sym_9087, -⟩ := a2 o
    rw [aux_sym_9087, a3, map_mul (aeval _), aeval_C] at aux_sym_5404
    rw [← aux_sym_6691, ← aux_sym_5404]
    exact (hz _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem J
      (Finset.mem_univ o))))).2.trans (congrArg Subtype.val aux_sym_8407)
  have aux_sym_2679 := fun i => n0 _ (x0 i)
  have aux_sym_6643 : (w n 0 : σ.Q) = 1 := (hw n 0).trans (div_self (aux_sym_2679 0))
  obtain ⟨c, c1, c2⟩ := hG σ z fun g hg => (hz g (Finset.mem_union_left _ hg)).imp_right fun h =>
    (hE _).1 (Set.mem_of_eq_of_mem h (Subtype.prop _))
  have aux_sym_10146 : σ.aux_decl_25 c ≤ m n := by
    have h1 := σ.aux_sym_2097 (fun o => z.val (eval₂Hom φ ξ (𝓗 o))) (fun i => (w n i : σ.Q)) (fun h => one_ne_zero (by
      have := (v1 (.inl 0)).symm.trans (congrFun h (.inl 0))
      rwa [show aux_sym_158 n (𝓗 (.inl 0)) = X 0 from aux_sym_1912 0, aeval_X, aux_sym_6643] at this)) 1 D one_ne_zero fun O hO => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun o _ => ?_
      beta_reduce
      rw [v1]
      refine aeval_le_of_mvpoly_lem_8 hO (le_trans (by rw [aux_sym_6643, map_one]) (Finset.le_sup (f := fun i => O.valuation (w n i : σ.Q))
        (Finset.mem_univ 0))) ((a1 o).2.trans_le ?_)
      rcases o with i | l | p
      exacts [(totalDegree_X i).trans_le D1, (totalDegree_C _).trans_le (Nat.zero_le _), hD _ _]
    rw [Nat.cast_one, one_mul, show (fun i => (w n i : σ.Q)) = (Polynomial.aeval T (x n 0))⁻¹ •
      fun i => Polynomial.aeval T (x n i) from _root_.funext fun i => (hw n i).trans (div_eq_inv_mul _ _),
      σ.aux_eq_lem_1261 _ (inv_ne_zero (aux_sym_2679 0))] at h1
    refine c2.trans ((mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl (aeval_le_of_poly_lem_5 g1 _ (aux_sym_3501 n))))).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_natCast D, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel (by positivity), ENNReal.ofReal_one, one_mul]
  have fin : {P : aux_sym_7787 | (∀ i, (x n i).eval P ≠ 0) ∧ ∃ o, eval (fun i => (x n i).eval P) (aux_sym_158 n (aux_sym_7980 (f' o))) ≠ 0 ∧
      (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (x n) (aux_sym_158 n (f' o 0 * f' o 1))}.Finite :=
    (Set.finite_iUnion fun o => Polynomial.finite_setOf_isRoot (a2 o).2.2.2.2).subset fun P ⟨_, o, _, h⟩ =>
      Set.mem_iUnion.2 ⟨o, Polynomial.dvd_iff_isRoot.1 ((dvd_pow_self _ two_ne_zero).trans h)⟩
  have aux_sym_4293 := aux_decl_297 hT g1 tr ⟨c, c1, aux_sym_10146⟩ x0 (aux_sym_3501 n) none aux_sym_6438 (by
      have h := v2 none
      rw [aux_sym_7167, show aux_sym_158 n (f' none 0 * f' none 1) = _ from a7, aux_sym_1912, aux_sym_1912, show aux_sym_158 n (1 : aux_sym_7951 Q 2) = _ from aux_sym_10581,
        show aux_sym_5381 (1 : Q) n = 1 from aux_sym_6807, map_one, map_one, map_mul, aeval_X, aeval_X, hw, hw] at h
      exact (congrArg (· * _) h).trans (one_div_mul_cancel (mul_ne_zero (mul_ne_zero (div_ne_zero (aux_sym_2679 1) (aux_sym_2679 0))
        (div_ne_zero (aux_sym_2679 2) (aux_sym_2679 0))) ((map_ne_zero _).2 aux_sym_6438))))
    (fun k => by
      beta_reduce
      rcases e k with i | l
      · exact .inl ⟨i.succ, (v1 (.inl i.succ)).trans (by
          rw [show aux_sym_158 n (𝓗 (.inl i.succ)) = _ from aux_sym_1912 _, aeval_X, hw])⟩
      · exact .inr ⟨_, (aux_sym_6135 l).2, (v1 (.inr (.inl l))).trans (by
          rw [show aux_sym_158 n (𝓗 (.inr (.inl l))) = _ from (aux_sym_6135 l).1, aeval_C])⟩)
    fin.toFinset fun P hP => by
      obtain ⟨h1, o, h2, b, h3⟩ := fin.mem_toFinset.1 hP
      have h := v2 o
      have h4 := n0 _ (a2 o).2.2.2.2
      have h5 := (map_ne_zero (algebraMap aux_sym_7787 σ.Q)).2 aux_sym_6438
      have aux_sym_10106 := aux_sym_2679 0
      rw [hh n _ _ (aux_lem_33040 (mvpoly_lem_102 (hf' o)) n), hh n _ _ (aux_lem_33040 ((hf' o 0).mul (hf' o 1)).2 n)] at h
      refine ⟨h1, o, aeval (x n) (aux_sym_158 n (aux_sym_7980 (f' o))) * x n 0 ^ (f' o 0 * f' o 1).totalDegree, b * (x n 0 ^
        ((f' o 0).totalDegree - 1 + ((f' o 1).totalDegree - 1)) * Polynomial.C (aux_sym_5381 (∏ l, t l) n)), ?_,
        (congrArg (· * _) h).trans ?_⟩
      · rw [Polynomial.eval_mul, Polynomial.eval_pow, aeval_eval_eq_of_mvpoly_lem_36]
        exact mul_ne_zero h2 (pow_ne_zero _ (h1 0))
      · rw [← mul_assoc _ b, ← h3, map_mul, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_C]
        field_simp
  have p0 : ∏ i, x n i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => x0 i
  refine ⟨fin.toFinset ∪ (∏ i, x n i).roots.toFinset, (Finset.card_union_le _ _).trans ?_, fun P h => ?_⟩
  · have := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (∏ i, x n i))).trans
      ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => aux_sym_3501 n i))
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  · refine Finset.mem_union.2 (or_iff_not_imp_right.2 fun c => ?_)
    have h1 : ∀ i, (x n i).eval P ≠ 0 := fun i e => c (Multiset.mem_toFinset.2 ((Polynomial.mem_roots p0).2 (by
      rw [Polynomial.IsRoot, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) e)))
    obtain ⟨β, h2, h3⟩ := h (h1 0)
    exact fin.mem_toFinset.2 ⟨h1, some ⟨β, fun e => h2 (by rw [e, mvpoly_eq_zero_lem_28, map_zero])⟩, h2, h3⟩

end
end aux_sym_10004.aux_sym_1358
