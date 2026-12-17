import Proofs.IntermediateField.IntermediateFieldDerivationMvpoly12
import Proofs.IntermediateField.IntermediateFieldValuationDerivationEqZero
set_option autoImplicit false

namespace aux_sym_9017.AuxNs5207
open Finset Function AuxNs5267.Val AuxNs5267.aux_sym_2504.J MvPolynomial
variable {k L ι σ : Type} [Field k] [Field L] [Algebra k L] {O : ValuationSubring L} {a b : L}

def aux_sym_10920 [Fintype ι] (e : ι → L) (a : L) : Prop := ∃ A : ι → ℤ, a = ∏ j, e j ^ A j
section
variable [Fintype ι] {e : ι → L}
theorem aux_sym_10920.mul (n : ∀ j, e j ≠ 0) : aux_sym_10920 e a → aux_sym_10920 e b → aux_sym_10920 e (a * b) := by
  rintro ⟨A, rfl⟩ ⟨B, rfl⟩
  exact ⟨A + B, by simp only [Pi.add_apply, zpow_add₀ (n _), prod_mul_distrib]⟩
theorem aux_sym_10920.aux_lem_492 (m : ℤ) : aux_sym_10920 e a → aux_sym_10920 e (a ^ m) := by
  rintro ⟨A, rfl⟩
  exact ⟨fun j => A j * m, by simp only [zpow_mul, prod_zpow]⟩
theorem aux_sym_10920.gen (i : ι) : aux_sym_10920 e (e i) := by
  classical
  exact ⟨Pi.single i 1, ((prod_eq_single i (fun j _ n => by rw [Pi.single_eq_of_ne n, zpow_zero]) (by simp)).trans (by simp)).symm⟩
theorem aux_sym_10920.aux_sym_79 [Fintype σ] {f : σ → L} (n : ∀ j, e j ≠ 0) (h : ∀ i, aux_sym_10920 e (f i)) : aux_sym_10920 f a → aux_sym_10920 e a := by
  rintro ⟨A, rfl⟩
  exact prod_induction _ (aux_sym_10920 e) (fun _ _ => aux_sym_10920.mul n) ⟨0, by simp⟩ fun i _ => (h i).aux_lem_492 _
end

theorem split (t : AuxNs5267.Val.Top O a) (H : Finset L) (hH : ∀ h ∈ H, h ≠ 0) : ∃ (ι : Type) (_ : Fintype ι) (e : ι → L), (∀ j, e j ≠ 0 ∧ e j ∈ O) ∧ ∏ j, e j = a ∧ ∀ h ∈ H, aux_sym_10920 e h := by
  classical
  induction H using Finset.induction_on with
  | empty => exact ⟨Unit, inferInstance, fun _ => a, fun _ => ⟨t.1, (O.valuation_le_one_iff _).1 t.2.1.le⟩, by simp, by simp⟩
  | insert h H _ ih =>
    obtain ⟨ι, _, e, p, q, r⟩ := ih fun h m => hH h (mem_insert_of_mem m)
    have h0 := hH h (mem_insert_self _ _)
    obtain ⟨j, -, l⟩ := univ.exists_min_image (fun j => O.valuation (e j)) (nonempty_iff_ne_empty.2 fun z => t.2.1.ne (by
      rw [← q, z, prod_empty, map_one]))
    obtain ⟨μ, u, v⟩ := (t.aux_decl_157 (p j).1 (by rw [← q, map_prod]; exact pow_card_le_prod _ _ _ l)).aux_lem_63 h0
    obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = h / e j ^ μ := ⟨_, rfl⟩
    have z0 := zpow_ne_zero μ (p j).1
    have aux_sym_9724 : ρ ≠ 0 := hρ ▸ div_ne_zero h0 z0
    rw [← hρ] at u v
    have p' : ∀ o : Option ι, o.elim ρ (update e j (e j / ρ)) ≠ 0 ∧ o.elim ρ (update e j (e j / ρ)) ∈ O := Option.forall.2 ⟨⟨aux_sym_9724, u⟩,
      (forall_update_iff e fun _ x => x ≠ 0 ∧ x ∈ O).2 ⟨⟨div_ne_zero (p j).1 aux_sym_9724, v⟩, fun i _ => p i⟩⟩
    have n := fun o => (p' o).1
    have g := aux_sym_10920.gen (e := fun o : Option ι => o.elim ρ (update e j (e j / ρ)))
    refine ⟨Option ι, inferInstance, _, p', ?_, ?_⟩
    · simp only [Fintype.prod_option, Option.elim]
      rw [prod_update_of_mem (mem_univ j), ← mul_assoc, mul_div_cancel₀ _ aux_sym_9724, ← q, prod_eq_mul_prod_sdiff_singleton_of_mem (mem_univ j)]
    have g' : ∀ i, aux_sym_10920 (fun o : Option ι => o.elim ρ (update e j (e j / ρ))) (e i) := fun i => by
      by_cases c : i = j
      · have e1 : ρ * update e j (e j / ρ) j = e i := by rw [update_self, mul_div_cancel₀ _ aux_sym_9724, c]
        exact e1 ▸ aux_sym_10920.mul n (g none) (g (some j))
      · exact update_of_ne c (e j / ρ) e ▸ g (some i)
    refine (forall_mem_insert _ _ _).2 ⟨?_, fun h m => (r h m).aux_sym_79 n g'⟩
    have e2 : e j ^ μ * ρ = h := by rw [hρ, mul_div_cancel₀ h z0]
    exact e2 ▸ aux_sym_10920.mul n ((g' j).aux_lem_492 μ) (g none)

variable [Fintype σ] [DecidableEq σ] {D : σ → Derivation k L L} {u z : σ → L}
theorem aux_lem_27881 (d : Derivation k L L) (Q : MvPolynomial σ k) : d (aeval u Q) = ∑ j, aeval u (pderiv j Q) • d (u j) := by
  induction Q using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_smul, sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, smul_eq_mul, map_add, add_mul, sum_add_distrib, pderiv_X, Pi.single_apply, mul_sum, mul_assoc]
    simp [apply_ite]
theorem mvpoly_aeval_eq_lem_41 (Q : MvPolynomial σ k) (i : σ) : aux_sym_7980 D (update u i (aeval u Q)) = aeval u (pderiv i Q) * aux_sym_7980 D u := by
  refine Eq.trans (congrArg Matrix.det (Matrix.ext fun s t => ?_)) (Matrix.det_updateCol_sum (Matrix.of fun a b => D a (u b)) i fun j => aeval u (pderiv j Q))
  by_cases c : t = i
  · rw [c, Matrix.updateCol_self, Matrix.of_apply, update_self, aux_lem_27881]; rfl
  · rw [Matrix.updateCol_ne c, Matrix.of_apply, update_of_ne c]; rfl
theorem aux_sym_9316 (h : aux_sym_7980 D u ≠ 0) (i : σ) : u i ≠ 0 := fun e => h (Matrix.det_eq_zero_of_column_eq_zero i fun s => by simp [e])

omit [DecidableEq σ] in
theorem rel [CharZero k] (tb : IsTranscendenceBasis k z) (o : ∀ c, algebraMap k L c ∈ O) (ne : O ≠ ⊤) (m : ∀ i, u i ∈ O) :
    ∃ (Q : MvPolynomial σ k) (i : σ), O.valuation (aeval u Q) < 1 ∧ O.valuation (aeval u (pderiv i Q)) = 1 := by
  have ad : ∀ x ∈ Algebra.adjoin k (Set.range u), x ∈ O := fun x h =>
    Algebra.adjoin_le (S := ({ O.toSubring.toSubsemiring with algebraMap_mem' := o } : Subalgebra k L)) (Set.range_subset_iff.2 m) h
  have le : ∀ Q : MvPolynomial σ k, O.valuation (aeval u Q) ≤ 1 := fun Q => (O.valuation_le_one_iff _).2 (ad _ ((Algebra.adjoin_range_eq_range_aeval k u).ge ⟨Q, rfl⟩))
  let I : Ideal (MvPolynomial σ k) := ⟨⟨⟨{Q | O.valuation (aeval u Q) < 1}, fun p q => by rw [Set.mem_ofPred_eq, map_add]; exact O.valuation.map_add_lt p q⟩, by simp⟩, fun c Q p => by
    rw [Set.mem_ofPred_eq, smul_eq_mul, map_mul, map_mul]
    exact (mul_le_of_le_one_left' (le c)).trans_lt p⟩
  by_contra! H
  have z0 : ∀ Q ∈ I, Q = 0 := fun Q q => by_contra fun n => by
    have : O.valuation (aeval u (1 : MvPolynomial σ k)) < 1 := (aux_decl_326 (I := I) (fun i Q q => (le _).lt_of_ne (H Q i q)) q n).ge Submodule.mem_top
    simp at this
  have ind : AlgebraicIndependent k u := algebraicIndependent_iff.2 fun Q q => z0 Q (show O.valuation _ < 1 by rw [q, map_zero]; exact zero_lt_one)
  obtain ⟨y, -, hy⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2 ne)
  have aux_sym_3129 : y⁻¹ ≠ 0 := inv_ne_zero fun e => hy (e ▸ zero_mem _)
  obtain ⟨q, q0, e⟩ := ((ind.isTranscendenceBasis_of_trdeg_le_of_finite tb.cardinalMk_eq_trdeg.ge).isAlgebraic.isAlgebraic y⁻¹).exists_nonzero_coeff_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero aux_sym_3129)
  obtain ⟨Q, hQ⟩ := (Algebra.adjoin_range_eq_range_aeval k u).le (q.coeff 0).2
  have aux_sym_10865 := (O.mem_or_inv_mem y).resolve_left hy
  rw [← q.X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C, add_eq_zero_iff_neg_eq] at e
  have r : Polynomial.aeval y⁻¹ q.divX ∈ O := by
    rw [Polynomial.aeval_eq_sum_range]
    exact sum_mem fun i _ => mul_mem (ad _ (q.divX.coeff i).2) (pow_mem aux_sym_10865 i)
  have hQ' : aeval u Q = -(y⁻¹ * Polynomial.aeval y⁻¹ q.divX) := hQ.trans e.symm
  refine q0 (Subtype.ext (hQ.symm.trans ?_))
  rw [z0 Q (show O.valuation _ < 1 by
    rw [hQ', Valuation.map_neg, map_mul, map_inv₀]
    exact (mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 r)).trans_lt (inv_lt_one_of_one_lt₀ (not_le.1 (mt (O.valuation_le_one_iff _).1 hy))))]
  exact map_zero _

theorem aux_sym_216 [CharZero k] (tb : IsTranscendenceBasis k z) (du : ∀ a b, D a (z b) = if a = b then 1 else 0) (o : ∀ c, algebraMap k L c ∈ O) (a0 : a ≠ 0) (m : ∀ i, u i ∈ O) :
    ∃ (l : ℕ) (e : Fin l → L) (h : σ → L), (∀ j, e j ≠ 0 ∧ e j ∈ O) ∧ aux_sym_10920 e a ∧ (∀ i, aux_sym_10920 e (h i)) ∧ aux_sym_7980 D h ≠ 0 ∧ aux_sym_7980 D u / ((∏ j, e j) * aux_sym_7980 D h / ∏ i, h i) ∈ O := by
  classical
  suffices ∃ (ι : Type) (_ : Fintype ι) (e : ι → L) (h : σ → L), (∀ j, e j ≠ 0 ∧ e j ∈ O) ∧ aux_sym_10920 e a ∧ (∀ i, aux_sym_10920 e (h i)) ∧ aux_sym_7980 D h ≠ 0 ∧ aux_sym_7980 D u / ((∏ j, e j) * aux_sym_7980 D h / ∏ i, h i) ∈ O by
    obtain ⟨ι, _, e, h, p, q, r, s, t⟩ := this
    have g : ∀ i, aux_sym_10920 (e ∘ (Fintype.equivFin ι).symm) (e i) := fun i => by simpa using aux_sym_10920.gen (e := e ∘ (Fintype.equivFin ι).symm) (Fintype.equivFin ι i)
    exact ⟨_, e ∘ (Fintype.equivFin ι).symm, h, fun j => p _, q.aux_sym_79 (fun j => (p _).1) g, fun i => (r i).aux_sym_79 (fun j => (p _).1) g, s, ((Fintype.equivFin ι).symm.prod_comp e).symm ▸ t⟩
  have aux_sym_4731 : aux_sym_7980 D z ≠ 0 := ((congrArg Matrix.det (Matrix.ext du)).trans Matrix.det_one).trans_ne one_ne_zero
  by_cases ne : O = ⊤
  · subst ne
    exact ⟨Option σ, inferInstance, fun o => o.elim a z, z, Option.forall.2 ⟨⟨a0, trivial⟩, fun i => ⟨aux_sym_9316 aux_sym_4731 i, trivial⟩⟩, aux_sym_10920.gen (e := fun o : Option σ => o.elim a z) none,
      fun i => aux_sym_10920.gen (e := fun o : Option σ => o.elim a z) (some i), aux_sym_4731, trivial⟩
  obtain ⟨x, t⟩ := aux_lem_187 (tb.comp_equiv (Fintype.equivFin σ).symm) o ne
  obtain ⟨h, b, j, t, w⟩ : ∃ (h : σ → L) (b : L), aux_sym_7980 D h ≠ 0 ∧ AuxNs5267.Val.Top O b ∧ aux_sym_7980 D u / (b * aux_sym_7980 D h / ∏ i, h i) ∈ O := by
    by_cases ju : aux_sym_7980 D u = 0
    · exact ⟨z, x, aux_sym_4731, t, by rw [ju, zero_div]; exact zero_mem _⟩
    obtain ⟨O₁, le, n1, c⟩ := t.aux_decl_670
    obtain ⟨Q, i, aux_sym_1323, aux_sym_1492⟩ := rel tb (fun c => le (o c)) n1 fun i => le (m i)
    have d0 : aeval u (pderiv i Q) ≠ 0 := O₁.valuation.ne_zero_iff.1 (aux_sym_1492.trans_ne one_ne_zero)
    have j := (mvpoly_aeval_eq_lem_41 (D := D) (u := u) Q i).trans_ne (mul_ne_zero d0 ju)
    have p0 := prod_ne_zero_iff.2 fun i (_ : i ∈ univ) => aux_sym_9316 j i
    refine ⟨_, _, j, c _ (div_ne_zero p0 d0) ?_, ?_⟩
    · rw [map_div₀, aux_sym_1492, div_one, prod_update_of_mem (mem_univ i), map_mul]
      exact (mul_le_of_le_one_right' ((O₁.valuation_le_one_iff _).2 (prod_mem fun i _ => le (m i)))).trans_lt aux_sym_1323
    · rw [mvpoly_aeval_eq_lem_41, ← mul_assoc, div_mul_cancel₀ _ d0, mul_div_cancel_left₀ _ p0, div_self ju]
      exact one_mem _
  obtain ⟨ι, _, e, p, rfl, r⟩ := split t (insert a (univ.image h)) ((forall_mem_insert _ _ _).2 ⟨a0, forall_mem_image.2 fun i _ => aux_sym_9316 j i⟩)
  exact ⟨ι, inferInstance, e, h, p, r _ (mem_insert_self _ _), fun i => r _ (mem_insert_of_mem (mem_image_of_mem h (mem_univ i))), j, w⟩

end aux_sym_9017.AuxNs5207
