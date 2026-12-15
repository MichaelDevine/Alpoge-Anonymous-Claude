module
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1916
open MvPolynomial Arithmetic2.V.EffectiveForm

section Laws

variable {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem mvpoly_poly_le_lem_296 (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

private theorem mvpoly_poly_le_lem_90 : Bounded2 g (0 : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.1

private theorem mvpoly_poly_tot_deg_le_lem_60 (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Bounded2 g (C m : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g 0 0).2.2.2.1 m hm

private theorem mvpoly_poly_eq_lem_34 : Bounded2 g (1 : MvPolynomial σ ℤ) := by
  simpa using mvpoly_poly_tot_deg_le_lem_60 (σ := σ) (g := g) 1 Nat.one_le_two_pow

private theorem mvpoly_poly_tot_deg_eq_lem_20 (hP : Bounded2 g P) : Bounded2 g (-P) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.1 hP

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1126 (hP : Bounded2 g P) (hQ : Bounded2 g Q) : Bounded2 (g + 1) (P + Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P Q).2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem card_supp_le_of_mvpoly_poly_lem_30 (hP : Bounded2 g P) : P.support.card ≤ 2 ^ g :=
  (combinatorics_graph_eq_lem_6106 σ σ g g P P).2.2.2.2.2.2.2.2.2.2.1 hP

end Laws

variable {ι K : Type} [Field K] {w : ι → K} {N N' : ℕ} {x y : K}

theorem artin_galois_prop_lem_1126 (h : QuotOfSize N w x) (hN : N ≤ N') : QuotOfSize N' w x := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hx⟩ := h
  exact ⟨a, b, mvpoly_poly_le_lem_296 hN ha, mvpoly_poly_le_lem_296 hN hb, polynomial_rings_eq_lem_496, hx⟩

theorem witt_subspace_prop_of_mvpoly_poly_lem_352 {P : MvPolynomial ι ℤ} (hP : Bounded2 N P) : QuotOfSize N w (aeval w P) :=
  ⟨P, 1, hP, mvpoly_poly_eq_lem_34, by simp, by simp⟩

private theorem polynomial_rings_eq_lem_380 : QuotOfSize 0 w (0 : K) :=
  ⟨0, 1, mvpoly_poly_le_lem_90, mvpoly_poly_eq_lem_34, by simp, by simp⟩

private theorem polynomial_rings_eq_lem_1818 : QuotOfSize 0 w (1 : K) :=
  ⟨1, 1, mvpoly_poly_eq_lem_34, mvpoly_poly_eq_lem_34, by simp, by simp⟩

theorem polynomial_rings_prop_lem_1986 (hx : QuotOfSize N w x) (hy : QuotOfSize N' w y) : QuotOfSize (N + N' + 1) w (x + y) := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hx⟩ := hx
  obtain ⟨a', b', ha', hb', h_ne_zero_hyp_44, hy⟩ := hy
  refine ⟨a * b' + b * a', b * b', polynomial_rings_prop_of_mvpoly_poly_lem_1126 (polynomial_rings_prop_of_mvpoly_poly_lem_300 ha hb')
    (by simpa [Nat.add_comm] using polynomial_rings_prop_of_mvpoly_poly_lem_300 hb ha'), mvpoly_poly_le_lem_296 (by omega) (polynomial_rings_prop_of_mvpoly_poly_lem_300 hb hb'),
    by rw [map_mul]; exact mul_ne_zero polynomial_rings_eq_lem_496 h_ne_zero_hyp_44, ?_⟩
  simp only [map_add, map_mul]
  rw [← hx, ← hy]
  ring

theorem polynomial_rings_eq_lem_7334 (hx : QuotOfSize N w x) : QuotOfSize N w (-x) := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hx⟩ := hx
  exact ⟨-a, b, mvpoly_poly_tot_deg_eq_lem_20 ha, hb, polynomial_rings_eq_lem_496, by rw [map_neg, ← hx]; ring⟩

theorem polynomial_rings_prop_lem_558 (hx : QuotOfSize N w x) (hy : QuotOfSize N' w y) : QuotOfSize (N + N' + 1) w (x - y) := by
  rw [sub_eq_add_neg]
  exact polynomial_rings_prop_lem_1986 hx (polynomial_rings_eq_lem_7334 hy)

theorem polynomial_rings_prop_lem_2034 (hx : QuotOfSize N w x) (hy : QuotOfSize N' w y) : QuotOfSize (N + N') w (x * y) := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hx⟩ := hx
  obtain ⟨a', b', ha', hb', h_ne_zero_hyp_44, hy⟩ := hy
  refine ⟨a * a', b * b', polynomial_rings_prop_of_mvpoly_poly_lem_300 ha ha', polynomial_rings_prop_of_mvpoly_poly_lem_300 hb hb',
    by rw [map_mul]; exact mul_ne_zero polynomial_rings_eq_lem_496 h_ne_zero_hyp_44, ?_⟩
  simp only [map_mul]
  rw [← hx, ← hy]
  ring

theorem polynomial_rings_prop_lem_1580 (hx : QuotOfSize N w x) (hy : QuotOfSize N' w y) (h0 : y ≠ 0) :
    QuotOfSize (N + N') w (x / y) := by
  obtain ⟨a, b, ha, hb, polynomial_rings_eq_lem_496, hx⟩ := hx
  obtain ⟨a', b', ha', hb', h_ne_zero_hyp_44, hy⟩ := hy
  have ha0 : aeval w a' ≠ 0 := by rw [← hy]; exact mul_ne_zero h_ne_zero_hyp_44 h0
  refine ⟨a * b', b * a', polynomial_rings_prop_of_mvpoly_poly_lem_300 ha hb', polynomial_rings_prop_of_mvpoly_poly_lem_300 hb ha',
    by rw [map_mul]; exact mul_ne_zero polynomial_rings_eq_lem_496 ha0, ?_⟩
  simp only [map_mul]
  rw [← hx, ← hy, div_eq_mul_inv]
  linear_combination (aeval w b * aeval w b' * x) * mul_inv_cancel₀ h0

theorem card_sum_prop_of_mvpoly_poly_lem_2 {β : Type} (s : Finset β) (f : β → K) (h : ∀ j ∈ s, QuotOfSize N w (f j)) :
    QuotOfSize (s.card * (N + 1)) w (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (polynomial_rings_eq_lem_380 : QuotOfSize 0 w (0 : K))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj]
    have hs := polynomial_rings_prop_lem_1986 (h j (Finset.mem_insert_self j s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))
    exact artin_galois_prop_lem_1126 hs (le_of_eq (by ring))

private theorem polynomial_rings_eq_lem_3424 (hx : QuotOfSize N w x) (k : ℕ) : QuotOfSize (k * N) w (x ^ k) := by
  induction k with
  | zero => simpa using (polynomial_rings_eq_lem_1818 : QuotOfSize 0 w (1 : K))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact polynomial_rings_prop_lem_2034 ih hx

private theorem sum_prod_mem_lem_146 {β : Type} (s : Finset β) (f : β → K) (g : β → ℕ)
    (h : ∀ j ∈ s, QuotOfSize (g j) w (f j)) : QuotOfSize (∑ j ∈ s, g j) w (∏ j ∈ s, f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (polynomial_rings_eq_lem_1818 : QuotOfSize 0 w (1 : K))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    exact polynomial_rings_prop_lem_2034 (h j (Finset.mem_insert_self j s)) (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem polynomial_rings_prop_of_mvpoly_poly_lem_554 {σ : Type} {M : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 M P) (u : σ → K)
    (hu : ∀ j, QuotOfSize N w (u j)) : QuotOfSize (2 ^ M * (M * N + M + 1)) w (aeval u P) := by
  classical
  have h_abs_hyp_36 : ∀ α ∈ P.support, QuotOfSize (M * N + M) w (aeval u (monomial α (P.coeff α))) := by
    intro α hα
    rw [aeval_monomial]
    have hc : QuotOfSize M w (algebraMap ℤ K (P.coeff α)) := by
      have hC : Bounded2 M (C (P.coeff α) : MvPolynomial ι ℤ) :=
        mvpoly_poly_tot_deg_le_lem_60 _ ((Finset.single_le_sum (f := fun a => (P.coeff a).natAbs)
          (fun a _ => Nat.zero_le _) hα).trans hP.2)
      simpa [aeval_C] using witt_subspace_prop_of_mvpoly_poly_lem_352 (w := w) hC
    have mvpoly_poly_tot_deg_le_lem_206 : QuotOfSize ((∑ j ∈ α.support, α j) * N) w (α.prod fun j e => u j ^ e) := by
      rw [Finset.sum_mul]
      exact sum_prod_mem_lem_146 _ _ _ fun j _ => polynomial_rings_eq_lem_3424 (hu j) (α j)
    have IsPolyCoeffNatDegLePred6 : (∑ j ∈ α.support, α j) ≤ M := (le_totalDegree hα).trans hP.1
    have hle := Nat.mul_le_mul_right N IsPolyCoeffNatDegLePred6
    exact artin_galois_prop_lem_1126 (polynomial_rings_prop_lem_2034 hc mvpoly_poly_tot_deg_le_lem_206) (by omega)
  rw [P.as_sum, map_sum]
  exact artin_galois_prop_lem_1126 (card_sum_prop_of_mvpoly_poly_lem_2 _ _ h_abs_hyp_36) (Nat.mul_le_mul_right _ (card_supp_le_of_mvpoly_poly_lem_30 hP))

end Corollaries.LogCotangent.MatrixLinearNs1916
