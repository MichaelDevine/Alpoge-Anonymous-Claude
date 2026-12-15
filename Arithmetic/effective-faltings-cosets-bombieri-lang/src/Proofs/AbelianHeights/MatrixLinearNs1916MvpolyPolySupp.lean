module
public import Proofs.AbelianHeights.LogCotangentCoeffHeight
public import Proofs.PolynomialRings.EffectiveFormCoreArithmeticNs3170
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Corollaries.LogCotangent.MatrixLinearNs1916
open NumberField Height MvPolynomial Arithmetic2.V.EffectiveForm

variable {k : Type} [Field k] {r : ℕ} {κ : Type} [Fintype κ]

abbrev MvpolyPolySuppStruct10 (π : κ → MvPolynomial (Fin (r + 1)) k) : Type := Σ i, (π i).support

def mvpolyPolyCoeffDef_42 (π : κ → MvPolynomial (Fin (r + 1)) k) (j : MvpolyPolySuppStruct10 π) : k := (π j.1).coeff j.2

def mvpolyPolyDef_1390 (π : κ → MvPolynomial (Fin (r + 1)) k) (i : κ) : MvPolynomial (MvpolyPolySuppStruct10 π ⊕ Fin (r + 1)) ℤ :=
  ∑ α : (π i).support, X (Sum.inl ⟨i, α⟩) * rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) 1)

open scoped Classical in
private def IsCardLePred110 (n e : ℕ) : Finset (Fin (n + 1) →₀ ℕ) :=
  (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (e + 1)).image Finsupp.equivFunOnFinite.symm

private theorem mvpoly_poly_card_le_lem_36 (n e : ℕ) : (IsCardLePred110 n e).card ≤ (e + 1) ^ (n + 1) := by
  classical
  unfold IsCardLePred110
  refine Finset.card_image_le.trans ?_
  simp [Fintype.card_piFinset, Finset.prod_const]

private theorem card_supp_le_of_mvpoly_poly_lem_30 {p : MvPolynomial (Fin (r + 1)) k} {d : ℕ} (hp : p.totalDegree ≤ d) :
    p.support.card ≤ (d + 1) ^ (r + 1) := by
  classical
  have hsub : p.support ⊆ IsCardLePred110 r d := by
    intro m hm
    refine Finset.mem_image.2 ⟨m, Fintype.mem_piFinset.2 fun l => ?_, by simp⟩
    have h := ((Finsupp.le_degree l m).trans (le_totalDegree hm)).trans hp
    rw [Finset.mem_range]
    omega
  exact (Finset.card_le_card hsub).trans (mvpoly_poly_card_le_lem_36 r d)

theorem abelian_heights_eq_of_mvpoly_poly_lem_30 (π : κ → MvPolynomial (Fin (r + 1)) k) (i : κ) (L : Type) [CommRing L] [Algebra k L]
    (x : Fin (r + 1) → L) :
    aeval (Sum.elim (fun j => algebraMap k L (mvpolyPolyCoeffDef_42 π j)) x) (mvpolyPolyDef_1390 π i) = aeval x (π i) := by
  classical
  unfold mvpolyPolyDef_1390
  simp only [map_sum, map_mul, aeval_X, Sum.elim_inl, aeval_rename, Sum.elim_comp_inr, aeval_monomial, map_one,
    one_mul, mvpolyPolyCoeffDef_42]
  conv_rhs => rw [(π i).as_sum]
  rw [map_sum]
  simp only [aeval_monomial]
  exact Finset.sum_coe_sort (π i).support
    (fun α => algebraMap k L ((π i).coeff α) * α.prod fun n e => x n ^ e)

theorem abelian_heights_prop_of_mvpoly_poly_lem_60 (π : κ → MvPolynomial (Fin (r + 1)) k) {d : ℕ} (hd : ∀ i, (π i).totalDegree ≤ d)
    (i : κ) : Bounded2 ((d + 2) ^ (r + 2)) (mvpolyPolyDef_1390 π i) := by
  classical
  have h_abs_hyp_36 : ∀ α ∈ (Finset.univ : Finset (π i).support), Bounded2 (1 + d)
      (X (Sum.inl ⟨i, α⟩) * rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) :
        MvPolynomial (MvpolyPolySuppStruct10 π ⊕ Fin (r + 1)) ℤ) := by
    intro α _
    have hm : Bounded2 d (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) := by
      refine ⟨?_, ?_⟩
      · rw [totalDegree_monomial _ one_ne_zero]
        exact (le_totalDegree α.2).trans (hd i)
      · rw [support_monomial, if_neg one_ne_zero, Finset.sum_singleton, coeff_monomial, if_pos rfl]
        simpa using Nat.one_le_two_pow
    obtain ⟨-, -, hX, -, -, -, hmul, -⟩ := combinatorics_graph_eq_lem_6106 (MvpolyPolySuppStruct10 π ⊕ Fin (r + 1)) (MvpolyPolySuppStruct10 π ⊕ Fin (r + 1))
      1 d (X (Sum.inl ⟨i, α⟩)) (rename Sum.inr (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)))
    obtain ⟨-, -, -, -, -, -, -, -, -, h_eq_hyp_9790, -⟩ := combinatorics_graph_eq_lem_6106 (Fin (r + 1)) (MvpolyPolySuppStruct10 π ⊕ Fin (r + 1)) d d
      (monomial (α : Fin (r + 1) →₀ ℕ) (1 : ℤ)) 0
    exact hmul (hX _) (h_eq_hyp_9790 hm Sum.inr)
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hsum, -⟩ := combinatorics_graph_eq_lem_6106 (MvpolyPolySuppStruct10 π ⊕ Fin (r + 1)) (π i).support
    (1 + d) 0 0 0
  have h := (hsum Finset.univ _ h_abs_hyp_36).1
  rw [Finset.card_univ, Fintype.card_coe] at h
  have hle : 1 + d + (π i).support.card ≤ (d + 2) ^ (r + 2) := by
    have hc := card_supp_le_of_mvpoly_poly_lem_30 (hd i)
    have hA : (d + 1) ^ (r + 1) ≤ (d + 2) ^ (r + 1) := Nat.pow_le_pow_left (by omega) _
    have hA1 : 1 ≤ (d + 2) ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    nlinarith
  exact ⟨h.1.trans hle, h.2.trans (Nat.pow_le_pow_right two_pos hle)⟩

theorem card_le_of_mvpoly_poly_lem_6 (π : κ → MvPolynomial (Fin (r + 1)) k) {d : ℕ} (hd : ∀ i, (π i).totalDegree ≤ d) :
    Fintype.card (MvpolyPolySuppStruct10 π) ≤ Fintype.card κ * (d + 1) ^ (r + 1) := by
  classical
  rw [Fintype.card_sigma]
  calc ∑ i, Fintype.card (π i).support ≤ ∑ _i : κ, (d + 1) ^ (r + 1) :=
        Finset.sum_le_sum fun i _ => by rw [Fintype.card_coe]; exact card_supp_le_of_mvpoly_poly_lem_30 (hd i)
    _ = Fintype.card κ * (d + 1) ^ (r + 1) := by simp

theorem log_height_sum_eq_of_mvpoly_poly_lem [NumberField k] (π : κ → MvPolynomial (Fin (r + 1)) k) :
    ∑ j, logHeight₁ (mvpolyPolyCoeffDef_42 π j) = ∑ i, coeffHeight (π i) := by
  unfold mvpolyPolyCoeffDef_42 coeffHeight
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact Finset.sum_coe_sort (π i).support (fun α => logHeight₁ ((π i).coeff α))

end Corollaries.LogCotangent.MatrixLinearNs1916
