import Proofs.MatrixLinear.PolynomialRingsNs348MatrixLinearMem
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinGaloisNs2890.PolynomialRingsNs348
open MvPolynomial ArtinGaloisNs3042 PolynomialRingsNs ArtinGaloisNs2890.PolynomialRingsNs1370
open Filter hiding map map_map map_id map_one map_mul map_add map_zero map_injective map_neg map_inv map_div map_smul
noncomputable section

theorem matrix_linear_prop_of_matrix_lem (hV : ArtinGaloisStruct196) (artin_galois_prop_of_mvpoly_poly_lem_186 : IsPolynomialRingsNeZeroPred12) {m : ℕ → ℕ} {ι : ℕ → Fin 3 → MatrixLinearNs2040 ArtinGaloisStruct462 1} {q : ℕ → MatrixLinearNs2040 ArtinGaloisStruct462 2}
    (hp : ∀ n, CoreArithmeticInjNs2 (m n) (ι n) (q n)) (hm : Tendsto m convexMeasureDef_686 atTop) : Core m ι := by
  intro B _ f hf
  classical
  obtain ⟨σ, T, hT, g1, tr⟩ := coprime_eq_lem
  obtain ⟨E, hE⟩ := σ.norm_le_lem_12
  obtain ⟨φ, hφ⟩ := matrix_linear_eventually_lem_58 (algebraMap ArtinGaloisStruct462 E)
  have n0 : ∀ a : Polynomial ArtinGaloisStruct462, a ≠ 0 → Polynomial.aeval T a ≠ 0 := fun a h e => h (transcendental_iff.1 tr a e)
  have combinatorics_graph_mem_lem_228 : ∀ i, PolynomialRingsNs232 (X i : MatrixLinearNs2040 Q 2) := fun i => (PolynomialRingsNs232.tot_deg_eq_lem_24 (isHomogeneous_X _ i) (X_ne_zero i)).1
  have N := fun F h => nz artin_galois_prop_of_mvpoly_poly_lem_186 hp hm (F := F) h
  have derivDef_58 : ∀ n i, (polynomialRingsDef_188 (ι n i)).natDegree ≤ m n := fun n i => (nat_deg_tot_deg_le_of_mvpoly_poly_lem _
    (fun j => by fin_cases j <;> simp) _).trans ((hp n).hom.1 i).totalDegree_le
  generalize hx : (fun n i => polynomialRingsDef_188 (ι n i)) = x
  simp only [show ∀ n i, polynomialRingsDef_188 (ι n i) = x n i from fun n i => congrFun (congrFun hx n) i] at N derivDef_58 ⊢
  have x0 : ∀ᶠ n in convexMeasureDef_686, ∀ i, x n i ≠ 0 := eventually_all.2 fun i =>
    ((N _ (combinatorics_graph_mem_lem_228 i)).and (mvpoly_poly_deriv_eventually_lem_6 (K := ArtinGaloisStruct462) i)).mono fun n h e => h.1 ((congrArg _ h.2).trans ((aeval_X _ _).trans e))
  obtain ⟨w, hw⟩ : ∃ w : ℕ → Fin 3 → E, ∀ n i,
      (w n i : σ.Q) = Polynomial.aeval T (x n i) / Polynomial.aeval T (x n 0) := by
    have : ∀ a : Polynomial ArtinGaloisStruct462, Polynomial.aeval T a ∈ E := fun a => by
      rw [Polynomial.aeval_eq_sum_range]
      exact sum_mem fun i _ => E.smul_mem (pow_mem ((hE T).2 hT) i)
    exact ⟨fun n i => ⟨_, div_mem (this _) (this _)⟩, fun _ _ => rfl⟩
  obtain ⟨ξ, hξ⟩ := polynomial_rings_eventually_lem_4 w
  have ev : ∀ F : MatrixLinearNs2040 Q 2, ∀ᶠ n in convexMeasureDef_686, ((IsMvpolyPolyCoeffEventuallyPred (eval₂Hom φ ξ F) n : E) : σ.Q) =
      aeval (fun i => (w n i : σ.Q)) (val_mem_lem n F) :=
    fun F => by
    induction F using MvPolynomial.induction_on with
    | C a =>
      filter_upwards [hφ a, mvpoly_poly_eventually_lem_36 (τ := Fin 3) a] with n h1 h2
      rw [eval₂Hom_C, h1, h2, aeval_C]; rfl
    | add p r a b =>
      filter_upwards [a, b, polynomial_rings_eventually_of_mvpoly_poly_lem_14 p r, polynomial_rings_eventually_lem_44 (eval₂Hom φ ξ p) (eval₂Hom φ ξ r)] with n h1 h2 h3 h4
      rw [map_add, h4, h3, map_add, ← h1, ← h2]; rfl
    | mul_X p i a =>
      filter_upwards [a, hξ, polynomial_rings_eventually_of_mvpoly_poly_lem_10 p (X i), mvpoly_poly_deriv_eventually_lem_6 (K := ArtinGaloisStruct462) i, polynomial_rings_eventually_lem_20 (eval₂Hom φ ξ p) (ξ i)] with n h1 h2 h3 h4 h5
      rw [map_mul, eval₂Hom_X', h5, h3, h4, map_mul, aeval_X, ← h1, ← h2]; rfl
  have hh : ∀ n (H : MatrixLinearNs2040 ArtinGaloisStruct462 2) e, H.IsHomogeneous e → aeval (fun i => (w n i : σ.Q)) H =
      Polynomial.aeval T (aeval (x n) H) / Polynomial.aeval T (x n 0) ^ e := fun n H e h => by
    rw [← AlgHom.comp_apply, comp_aeval, div_eq_inv_mul, ← inv_pow, ← matrix_linear_eq_lem_5798 h]
    exact congrArg (aeval · H) (_root_.funext fun i => (hw n i).trans (div_eq_inv_mul _ _))
  let f' : Option {β // IsDerivExistsPred14 (f β) ≠ 0} → Fin 2 → MatrixLinearNs2040 Q 2 := fun o => o.elim (fun i => X i.succ) fun β => f β.1
  have hf' : ∀ o i, PolynomialRingsNs232 (f' o i) := by rintro (_ | β) i; exacts [combinatorics_graph_mem_lem_228 _, hf _ _]
  have mvpolyPolyDef_950 : IsDerivExistsPred14 (f' none) = 1 := by simp [f', IsDerivExistsPred14]
  obtain ⟨D, D1, hD⟩ : ∃ D : ℕ, 1 ≤ D ∧ ∀ o i, (f' o i).totalDegree ≤ D :=
    ⟨(Finset.univ.sup fun p : _ × _ => (f' p.1 p.2).totalDegree) + 1, Nat.le_add_left _ _, fun o i =>
      (Finset.le_sup (f := fun p : _ × _ => (f' p.1 p.2).totalDegree) (Finset.mem_univ (o, i))).trans (Nat.le_succ _)⟩
  obtain ⟨τ, _, t, G, M, e, t0, hG⟩ := MatrixLinearStruct162 hV (k := Q) φ ξ
    (polynomial_rings_iff_lem_360.2 (by
      filter_upwards [hξ, x0, polynomial_rings_eventually_lem_12 (K := E)] with n h1 h2 h3
      exact (congrFun h1 0).trans ((Subtype.ext ((hw n 0).trans (div_self (n0 _ (h2 0))))).trans h3.symm)))
    (fun F h c => by
      obtain ⟨n, h1, h2, h3, h4⟩ := ((ev F).and ((polynomial_rings_iff_lem_116.1 c).and ((N F h).and x0))).exists
      rw [h2, hh n _ _ (mvpoly_poly_supp_eventually_lem_16 h.2 n)] at h1
      exact div_ne_zero (n0 _ h3) (pow_ne_zero _ (n0 _ (h4 0))) h1.symm)
    f' hf' (fun o => (PolynomialRingsNs232.tot_deg_eq_lem_24 (tot_deg_prop_lem (hf' o)) (by
      rcases o with _ | β
      exacts [mvpolyPolyDef_950 ▸ one_ne_zero, β.2])).1) (ε := 1 / D) (by positivity)
  let 𝓗 : Fin 3 ⊕ τ ⊕ _ × Fin 2 → MatrixLinearNs2040 Q 2 := Sum.elim X (Sum.elim (fun l => C (t l)) fun p => f' p.1 p.2)
  let J := fun o => eval₂Hom φ ξ (IsDerivExistsPred14 (f' o)) / eval₂Hom φ ξ (f' o 0 * f' o 1 * C (∏ l, t l))
  filter_upwards [matrix_linear_mem_lem_1488 E.val.toRingHom (G ∪ (Finset.univ.image J ∪ Finset.univ.image fun o => eval₂Hom φ ξ (𝓗 o))),
    x0, eventually_all.2 fun o => (ev (𝓗 o)).and (tot_deg_eventually_of_mvpoly_poly_lem (𝓗 o)), eventually_all.2 fun o => (polynomial_rings_eventually_lem_48 (eval₂Hom φ ξ (IsDerivExistsPred14 (f' o)))
      (eval₂Hom φ ξ (f' o 0 * f' o 1 * C (∏ l, t l)))).and
      ((ev (IsDerivExistsPred14 (f' o))).and ((ev (f' o 0 * f' o 1 * C (∏ l, t l))).and ((polynomial_rings_eventually_of_mvpoly_poly_lem_10 (f' o 0 * f' o 1) (C (∏ l, t l))).and
        (N _ ((hf' o 0).mul (hf' o 1)))))), mvpoly_poly_eventually_lem_36 (τ := Fin 3) (∏ l, t l),
    polynomial_rings_eventually_lem_28 (Finset.prod_ne_zero_iff.2 fun l (_ : l ∈ Finset.univ) => t0 l),
    eventually_all.2 fun l => (mvpoly_poly_eventually_lem_36 (τ := Fin 3) (t l)).and (polynomial_rings_eventually_lem_28 (t0 l)), eventually_all.2 (mvpoly_poly_deriv_eventually_lem_6 (K := ArtinGaloisStruct462) (τ := Fin 3)),
    polynomial_rings_eventually_of_mvpoly_poly_lem_10 (X 1 : MatrixLinearNs2040 Q 2) (X 2), mvpoly_poly_eventually_lem_36 (τ := Fin 3) (1 : Q), polynomial_rings_eventually_lem_12 (K := ArtinGaloisStruct462)]
    with n ⟨z, hz⟩ x0 a1 a2 a3 polynomial_rings_le_lem_1128 polynomial_rings_le_lem_1056 polynomial_rings_exists_lem_148 a7 core_arithmetic_le_lem_6554 artin_galois_le_lem_2288
  have v1 : ∀ o, z.val (eval₂Hom φ ξ (𝓗 o)) = aeval (fun i => (w n i : σ.Q)) (val_mem_lem n (𝓗 o)) := fun o =>
    (hz _ (Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ o))))).2.trans
      (a1 o).1
  have v2 : ∀ o, z.val (J o) = aeval (fun i => (w n i : σ.Q)) (val_mem_lem n (IsDerivExistsPred14 (f' o))) /
      (aeval (fun i => (w n i : σ.Q)) (val_mem_lem n (f' o 0 * f' o 1)) * algebraMap ArtinGaloisStruct462 σ.Q (IsMvpolyPolyCoeffEventuallyPred (∏ l, t l) n)) := fun o => by
    obtain ⟨mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, -⟩ := a2 o
    rw [polynomial_rings_exists_lem_690, a3, map_mul (aeval _), aeval_C] at polynomial_rings_eq_lem_3516
    rw [← polynomial_rings_eq_lem_4406, ← polynomial_rings_eq_lem_3516]
    exact (hz _ (Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem J
      (Finset.mem_univ o))))).2.trans (congrArg Subtype.val mvpoly_poly_eq_lem_1986)
  have MatrixLinearNs766 := fun i => n0 _ (x0 i)
  have polynomial_rings_lt_lem_158 : (w n 0 : σ.Q) = 1 := (hw n 0).trans (div_self (MatrixLinearNs766 0))
  obtain ⟨c, c1, c2⟩ := hG σ z fun g hg => (hz g (Finset.mem_union_left _ hg)).imp_right fun h =>
    (hE _).1 (Set.mem_of_eq_of_mem h (Subtype.prop _))
  have matrix_linear_eq_lem_12938 : σ.convexMeasureDef_2 c ≤ m n := by
    have h1 := σ.artin_galois_le_of_val_lem (fun o => z.val (eval₂Hom φ ξ (𝓗 o))) (fun i => (w n i : σ.Q)) (fun h => one_ne_zero (by
      have := (v1 (.inl 0)).symm.trans (congrFun h (.inl 0))
      rwa [show val_mem_lem n (𝓗 (.inl 0)) = X 0 from polynomial_rings_exists_lem_148 0, aeval_X, polynomial_rings_lt_lem_158] at this)) 1 D one_ne_zero fun O hO => by
      rw [map_one, one_mul, pow_one]
      refine Finset.sup_le fun o _ => ?_
      beta_reduce
      rw [v1]
      refine val_le_of_mvpoly_poly_lem_22 hO (le_trans (by rw [polynomial_rings_lt_lem_158, map_one]) (Finset.le_sup (f := fun i => O.valuation (w n i : σ.Q))
        (Finset.mem_univ 0))) ((a1 o).2.trans_le ?_)
      rcases o with i | l | p
      exacts [(totalDegree_X i).trans_le D1, (totalDegree_C _).trans_le (Nat.zero_le _), hD _ _]
    rw [Nat.cast_one, one_mul, show (fun i => (w n i : σ.Q)) = (Polynomial.aeval T (x n 0))⁻¹ •
      fun i => Polynomial.aeval T (x n i) from _root_.funext fun i => (hw n i).trans (div_eq_inv_mul _ _),
      σ.artin_galois_ne_zero_lem_64 _ (inv_ne_zero (MatrixLinearNs766 0))] at h1
    refine c2.trans ((mul_le_mul' le_rfl (h1.trans (mul_le_mul' le_rfl (abelian_heights_le_of_nat_deg_lem_2 g1 _ (derivDef_58 n))))).trans_eq ?_)
    rw [← mul_assoc, ← ENNReal.ofReal_natCast D, ← ENNReal.ofReal_mul (by positivity),
      one_div_mul_cancel (by positivity), ENNReal.ofReal_one, one_mul]
  have fin : {P : ArtinGaloisStruct462 | (∀ i, (x n i).eval P ≠ 0) ∧ ∃ o, eval (fun i => (x n i).eval P) (val_mem_lem n (IsDerivExistsPred14 (f' o))) ≠ 0 ∧
      (Polynomial.X - Polynomial.C P) ^ 2 ∣ aeval (x n) (val_mem_lem n (f' o 0 * f' o 1))}.Finite :=
    (Set.finite_iUnion fun o => Polynomial.finite_setOf_isRoot (a2 o).2.2.2.2).subset fun P ⟨_, o, _, h⟩ =>
      Set.mem_iUnion.2 ⟨o, Polynomial.dvd_iff_isRoot.1 ((dvd_pow_self _ two_ne_zero).trans h)⟩
  have card_le_of_mvpoly_poly_lem_20 := count_2 hT g1 tr ⟨c, c1, matrix_linear_eq_lem_12938⟩ x0 (derivDef_58 n) none polynomial_rings_le_lem_1128 (by
      have h := v2 none
      rw [mvpolyPolyDef_950, show val_mem_lem n (f' none 0 * f' none 1) = _ from a7, polynomial_rings_exists_lem_148, polynomial_rings_exists_lem_148, show val_mem_lem n (1 : MatrixLinearNs2040 Q 2) = _ from core_arithmetic_le_lem_6554,
        show IsMvpolyPolyCoeffEventuallyPred (1 : Q) n = 1 from artin_galois_le_lem_2288, map_one, map_one, map_mul, aeval_X, aeval_X, hw, hw] at h
      exact (congrArg (· * _) h).trans (one_div_mul_cancel (mul_ne_zero (mul_ne_zero (div_ne_zero (MatrixLinearNs766 1) (MatrixLinearNs766 0))
        (div_ne_zero (MatrixLinearNs766 2) (MatrixLinearNs766 0))) ((map_ne_zero _).2 polynomial_rings_le_lem_1128))))
    (fun k => by
      beta_reduce
      rcases e k with i | l
      · exact .inl ⟨i.succ, (v1 (.inl i.succ)).trans (by
          rw [show val_mem_lem n (𝓗 (.inl i.succ)) = _ from polynomial_rings_exists_lem_148 _, aeval_X, hw])⟩
      · exact .inr ⟨_, (polynomial_rings_le_lem_1056 l).2, (v1 (.inr (.inl l))).trans (by
          rw [show val_mem_lem n (𝓗 (.inr (.inl l))) = _ from (polynomial_rings_le_lem_1056 l).1, aeval_C])⟩)
    fin.toFinset fun P hP => by
      obtain ⟨h1, o, h2, b, h3⟩ := fin.mem_toFinset.1 hP
      have h := v2 o
      have h4 := n0 _ (a2 o).2.2.2.2
      have h5 := (map_ne_zero (algebraMap ArtinGaloisStruct462 σ.Q)).2 polynomial_rings_le_lem_1128
      have core_arithmetic_eq_lem_23628 := MatrixLinearNs766 0
      rw [hh n _ _ (mvpoly_poly_supp_eventually_lem_16 (tot_deg_prop_lem (hf' o)) n), hh n _ _ (mvpoly_poly_supp_eventually_lem_16 ((hf' o 0).mul (hf' o 1)).2 n)] at h
      refine ⟨h1, o, aeval (x n) (val_mem_lem n (IsDerivExistsPred14 (f' o))) * x n 0 ^ (f' o 0 * f' o 1).totalDegree, b * (x n 0 ^
        ((f' o 0).totalDegree - 1 + ((f' o 1).totalDegree - 1)) * Polynomial.C (IsMvpolyPolyCoeffEventuallyPred (∏ l, t l) n)), ?_,
        (congrArg (· * _) h).trans ?_⟩
      · rw [Polynomial.eval_mul, Polynomial.eval_pow, polynomial_rings_eq_of_mvpoly_poly_lem_650]
        exact mul_ne_zero h2 (pow_ne_zero _ (h1 0))
      · rw [← mul_assoc _ b, ← h3, map_mul, map_mul, map_mul, map_pow, map_pow, Polynomial.aeval_C]
        field_simp
  have p0 : ∏ i, x n i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => x0 i
  refine ⟨fin.toFinset ∪ (∏ i, x n i).roots.toFinset, (Finset.card_union_le _ _).trans ?_, fun P h => ?_⟩
  · have := ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (∏ i, x n i))).trans
      ((Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_card_nsmul _ _ _ fun i _ => derivDef_58 n i))
    rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    omega
  · refine Finset.mem_union.2 (or_iff_not_imp_right.2 fun c => ?_)
    have h1 : ∀ i, (x n i).eval P ≠ 0 := fun i e => c (Multiset.mem_toFinset.2 ((Polynomial.mem_roots p0).2 (by
      rw [Polynomial.IsRoot, Polynomial.eval_prod]; exact Finset.prod_eq_zero (Finset.mem_univ i) e)))
    obtain ⟨β, h2, h3⟩ := h (h1 0)
    exact fin.mem_toFinset.2 ⟨h1, some ⟨β, fun e => h2 (by rw [e, mvpoly_poly_eventually_lem_26, map_zero])⟩, h2, h3⟩

end
end ArtinGaloisNs2890.PolynomialRingsNs348
