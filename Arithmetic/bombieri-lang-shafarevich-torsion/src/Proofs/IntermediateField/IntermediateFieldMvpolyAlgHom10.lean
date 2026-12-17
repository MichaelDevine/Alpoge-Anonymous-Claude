module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly78
public import Proofs.MvPolynomial.MvpolyPolyMatrix83
public import Proofs.General.AuxLeLemmas21

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876.Order
open MvPolynomial aux_sym_5167.V.aux_sym_7037

section h_step_23099
variable {σ : Type}

theorem aux_sym_6714 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (hg : g ≤ g') : aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 hg h

theorem mvpoly_lem_226 (i : σ) : aux_sym_388 1 (X i : MvPolynomial σ ℤ) := (aux_lem_31905 σ σ 0 0 0 0).2.2.1 i

theorem aux_sym_413 (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  rw [← C_1]; exact (aux_lem_31905 σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem mvpoly_lem_307 {g : ℕ} {P : MvPolynomial σ ℤ} (h : aux_sym_388 g P) (i : σ) :
    aux_sym_388 (2 * g) (pderiv i P) :=
  (aux_lem_31905 σ σ g 0 P 0).2.2.2.2.2.2.2.2.1 h i

theorem sum_of_mvpoly_lem_2 {α : Type} {g : ℕ} (s : Finset α) (f : α → MvPolynomial σ ℤ) (h : ∀ i ∈ s, aux_sym_388 g (f i)) :
    aux_sym_388 (g + s.card) (∑ i ∈ s, f i) :=
  ((aux_lem_31905 σ α g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem mvpoly_sum_lem_18 {ι : Type} [Fintype ι] {g : ℕ} (hg : 1 ≤ g) :
    aux_sym_388 (g + Fintype.card ι) (∑ i, X i : MvPolynomial ι ℤ) :=
  sum_of_mvpoly_lem_2 _ _ fun i _ => aux_sym_6714 (mvpoly_lem_226 i) hg

theorem mvpoly_lem_247 (i : σ) (k : ℕ) : aux_sym_388 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (aux_lem_31905 σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (mvpoly_lem_226 i) k

end h_step_23099

section Elements
variable {G : ℕ → ℕ}

theorem aux_sym_10705 {K τ : Type} [CommRing K] {y : τ → K} {g g' : ℕ} {x : K} (h : aux_sym_9536 g y x)
    (hg : g ≤ g') : aux_sym_9536 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, aux_sym_6714 hb hg, he⟩

theorem aeval_of_mvpoly_lem_77 (hR : AuxNs32.aux_sym_309 G) (E : AuxNs1828) {g : ℕ} {ι : Type} {w : ι → E.K}
    (hw : ∀ l, aux_sym_9536 g E.y (w l)) {P : MvPolynomial ι ℤ} (hP : aux_sym_388 g P) :
    aux_sym_9536 (G g) E.y (aeval w P) :=
  (hR E g ι).1 w _ hw ⟨P, 1, hP, aux_sym_413 g, by simp, by simp⟩

theorem sum_lem_166 (hR : AuxNs32.aux_sym_309 G) (E : AuxNs1828) {g : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : ∀ l, aux_sym_9536 g E.y (w l)) (hg : 1 ≤ g) : aux_sym_9536 (G (g + Fintype.card ι)) E.y (∑ l, w l) := by
  have h := aeval_of_mvpoly_lem_77 hR E (fun l => aux_sym_10705 (hw l) (Nat.le_add_right g (Fintype.card ι)))
    (mvpoly_sum_lem_18 (ι := ι) hg)
  simpa using h

theorem aux_sym_6781 (E : AuxNs1828) {g : ℕ} {x : E.K} (h : aux_sym_9536 g E.y x) :
    IsAlgebraic (gen E.y) x := by
  obtain ⟨H, h0, -, he⟩ := h
  have h_step_32633 : ¬ AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim x E.y) := fun hi => by
    have h1 := hi.eq_zero_of_aeval_eq_zero (map (algebraMap ℤ ℚ) H) (by rw [aeval_map_algebraMap]; exact he)
    exact h0 (map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using h1))
  have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) x := by
    by_contra hx
    exact h_step_32633 (AlgebraicIndependent.option_iff.mpr ⟨E.indep, hx⟩)
  exact halg.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range E.y))

end Elements

end aux_sym_5167.AuxNs2876.Order
