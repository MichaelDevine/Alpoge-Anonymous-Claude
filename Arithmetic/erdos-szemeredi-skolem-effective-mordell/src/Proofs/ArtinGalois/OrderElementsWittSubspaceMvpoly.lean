module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinear1596
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2
public import Proofs.CoreArithmetic.EffectiveFormWittSubspaceLe

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256.Order
open MvPolynomial Arithmetic2.V.EffectiveForm

section h_step_hyp_26134
variable {σ : Type}

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (hg : g ≤ g') : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 hg h

theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) := (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 i

theorem mvpoly_poly_eq_lem_34 (g : ℕ) : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  rw [← C_1]; exact (combinatorics_graph_eq_lem_6106 σ σ g 0 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)

theorem deriv_prop_of_mvpoly_poly_lem_30 {g : ℕ} {P : MvPolynomial σ ℤ} (h : Bounded2 g P) (i : σ) :
    Bounded2 (2 * g) (pderiv i P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g 0 P 0).2.2.2.2.2.2.2.2.1 h i

theorem card_sum_mem_of_mvpoly_poly_lem_10 {α : Type} {g : ℕ} (s : Finset α) (f : α → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((combinatorics_graph_eq_lem_6106 σ α g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem mvpoly_poly_card_prop_lem_6 {ι : Type} [Fintype ι] {g : ℕ} (hg : 1 ≤ g) :
    Bounded2 (g + Fintype.card ι) (∑ i, X i : MvPolynomial ι ℤ) :=
  card_sum_mem_of_mvpoly_poly_lem_10 _ _ fun i _ => witt_subspace_prop_of_mvpoly_poly_lem_190 (mvpoly_poly_inj_le_lem_8 i) hg

theorem mvpoly_poly_prop_lem_302 (i : σ) (k : ℕ) : Bounded2 k (X i ^ k : MvPolynomial σ ℤ) := by
  simpa using (combinatorics_graph_eq_lem_6106 σ σ 1 0 (X i) 0).2.2.2.2.2.2.2.1 (mvpoly_poly_inj_le_lem_8 i) k

end h_step_hyp_26134

section Elements
variable {G : ℕ → ℕ}

theorem artin_galois_prop_lem_3028 {K τ : Type} [CommRing K] {y : τ → K} {g g' : ℕ} {x : K} (h : AlgOfSize g y x)
    (hg : g ≤ g') : AlgOfSize g' y x := by
  obtain ⟨H, h0, hb, he⟩ := h
  exact ⟨H, h0, witt_subspace_prop_of_mvpoly_poly_lem_190 hb hg, he⟩

theorem artin_galois_prop_of_mvpoly_poly_lem_342 (hR : PolynomialRingsNs10.WittSubspaceNs60 G) (E : ArtinGaloisNs758) {g : ℕ} {ι : Type} {w : ι → E.K}
    (hw : ∀ l, AlgOfSize g E.y (w l)) {P : MvPolynomial ι ℤ} (hP : Bounded2 g P) :
    AlgOfSize (G g) E.y (aeval w P) :=
  (hR E g ι).1 w _ hw ⟨P, 1, hP, mvpoly_poly_eq_lem_34 g, by simp, by simp⟩

theorem card_sum_mem_lem_58 (hR : PolynomialRingsNs10.WittSubspaceNs60 G) (E : ArtinGaloisNs758) {g : ℕ} {ι : Type} [Fintype ι] {w : ι → E.K}
    (hw : ∀ l, AlgOfSize g E.y (w l)) (hg : 1 ≤ g) : AlgOfSize (G (g + Fintype.card ι)) E.y (∑ l, w l) := by
  have h := artin_galois_prop_of_mvpoly_poly_lem_342 hR E (fun l => artin_galois_prop_lem_3028 (hw l) (Nat.le_add_right g (Fintype.card ι)))
    (mvpoly_poly_card_prop_lem_6 (ι := ι) hg)
  simpa using h

theorem artin_galois_prop_lem_1890 (E : ArtinGaloisNs758) {g : ℕ} {x : E.K} (h : AlgOfSize g E.y x) :
    IsAlgebraic (gen E.y) x := by
  obtain ⟨H, h0, -, he⟩ := h
  have h_lin_indep_not_hyp : ¬ AlgebraicIndependent ℚ (fun o : Option E.τ => o.elim x E.y) := fun hi => by
    have h1 := hi.eq_zero_of_aeval_eq_zero (map (algebraMap ℤ ℚ) H) (by rw [aeval_map_algebraMap]; exact he)
    exact h0 (map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using h1))
  have halg : IsAlgebraic (Algebra.adjoin ℚ (Set.range E.y)) x := by
    by_contra hx
    exact h_lin_indep_not_hyp (AlgebraicIndependent.option_iff.mpr ⟨E.indep, hx⟩)
  exact halg.tower_top_of_subalgebra_le (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range E.y))

end Elements

end Arithmetic2.ArtinGaloisNs1256.Order
