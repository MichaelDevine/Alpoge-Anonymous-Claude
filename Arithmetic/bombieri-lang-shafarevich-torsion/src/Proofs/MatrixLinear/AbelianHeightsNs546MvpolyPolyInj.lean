module
public import Proofs.AbelianHeights.AbelianHeightsNs546AbelianHeightsNe
public import Proofs.PolynomialRings.AbelianHeightsNs546WittSubspaceMvpoly
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.AbelianHeightsNs546
open MvPolynomial Arithmetic2.V.EffectiveForm Fintype

namespace MatrixLinearNs1770

section ConvexMeasureNs2232
variable {σ τ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}

private theorem mvpoly_poly_inj_le_lem_8 (i : σ) : Bounded2 1 (X i : MvPolynomial σ ℤ) :=
  (combinatorics_graph_eq_lem_6106 σ σ 0 0 0 0).2.2.1 i

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_300 (hP : Bounded2 g P) (hQ : Bounded2 g' Q) : Bounded2 (g + g') (P * Q) :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem polynomial_rings_prop_of_mvpoly_poly_lem_1020 (f : σ → τ) (hP : Bounded2 g P) : Bounded2 g (rename f P) :=
  (combinatorics_graph_eq_lem_6106 σ τ g 0 P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem card_sum_mem_of_mvpoly_poly_lem_10 (s : Finset τ) (f : τ → MvPolynomial σ ℤ) (h : ∀ i ∈ s, Bounded2 g (f i)) :
    Bounded2 (g + s.card) (∑ i ∈ s, f i) :=
  ((combinatorics_graph_eq_lem_6106 σ τ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

private theorem det_card_prop_of_mvpoly_poly_lem_8 [Fintype τ] [DecidableEq τ] (M : Matrix τ τ (MvPolynomial σ ℤ))
    (h : ∀ i j, Bounded2 g (M i j)) : Bounded2 (card τ * (g + card τ)) M.det :=
  (combinatorics_graph_eq_lem_6106 σ τ g 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

end ConvexMeasureNs2232

variable {𝒞 : Cone} {g : ℕ} (𝓗 : WittSubspaceLawsNs2 𝒞 g) {τ : Type}

private def mvpolyPolyDef_1210 (a₀ : 𝒞.θ) (c : 𝓗.E) (q : τ × 𝓗.E) :
    MvPolynomial ((𝒞.θ ⊕ 𝒞.η) ⊕ τ × (𝒞.θ ⊕ 𝒞.η)) ℤ :=
  ∑ c', rename Sum.inl (𝓗.R a₀ c q.2 c') * X (Sum.inr (q.1, Sum.inl c'))

private def mvpolyPolyDef_1414 (a₀ : 𝒞.θ) {k : ℕ} (col : Fin k → τ × 𝓗.E) (row : Fin k → 𝓗.E) :
    MvPolynomial ((𝒞.θ ⊕ 𝒞.η) ⊕ τ × (𝒞.θ ⊕ 𝒞.η)) ℤ :=
  (Matrix.of fun i j => mvpolyPolyDef_1210 𝓗 a₀ (row i) (col j)).det

private theorem matrix_linear_eq_lem_4336 {S : Type} [CommRing S] (a₀ : 𝒞.θ) (x : 𝒞.θ ⊕ 𝒞.η → S)
    (v : τ → 𝒞.θ ⊕ 𝒞.η → S) {k : ℕ} (col : Fin k → τ × 𝓗.E) (row : Fin k → 𝓗.E) :
    aeval (Sum.elim x fun q : τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) (mvpolyPolyDef_1414 𝓗 a₀ col row) =
      IsSubmoduleMatrixDetExistsPred2 (fun c q => 𝓗.derivDef_2 x a₀ (v q.1) c q.2) col row := by
  rw [mvpolyPolyDef_1414, AlgHom.map_det]
  unfold IsSubmoduleMatrixDetExistsPred2
  congr 1
  ext i j
  simp [mvpolyPolyDef_1210, WittSubspaceLawsNs2.derivDef_2, aeval_rename]

private theorem matrix_linear_prop_lem_2362 {s : ℕ} (hS : 𝓗.Sized2 s) (a₀ : 𝒞.θ) {k : ℕ} (col : Fin k → τ × 𝓗.E)
    (row : Fin k → 𝓗.E) : Bounded2 (k * (s + 1 + card 𝒞.θ + k)) (mvpolyPolyDef_1414 𝓗 a₀ col row) := by
  have hp : ∀ c (q : τ × 𝓗.E), Bounded2 (s + 1 + card 𝒞.θ) (mvpolyPolyDef_1210 𝓗 a₀ c q) := fun c q =>
    card_sum_mem_of_mvpoly_poly_lem_10 Finset.univ _ fun c' _ =>
      polynomial_rings_prop_of_mvpoly_poly_lem_300 (polynomial_rings_prop_of_mvpoly_poly_lem_1020 Sum.inl (hS.forms.2.2.1 a₀ c q.2 c')) (mvpoly_poly_inj_le_lem_8 _)
  have h := det_card_prop_of_mvpoly_poly_lem_8 (Matrix.of fun i j => mvpolyPolyDef_1210 𝓗 a₀ (row i) (col j)) fun i j => hp (row i) (col j)
  rw [Fintype.card_fin] at h
  exact h

private theorem matrix_linear_eq_zero_lem_1316 {ε κ S : Type} [Fintype ε] [CommRing S] (N : ε → κ → S) {k : ℕ}
    (hk : card ε < k) (col : Fin k → κ) : IsSubmoduleMatrixDetExistsPred2 N col = 0 := by
  funext row
  have artin_galois_le_lem_3434 : ¬ Function.Injective row := fun h => by
    have := Fintype.card_le_of_injective row h
    simp at this
    omega
  obtain ⟨i, j, hij, coeff_ne_zero_of_val_lem⟩ := Function.not_injective_iff.mp artin_galois_le_lem_3434
  show (Matrix.of fun i j => N (row i) (col j)).det = 0
  exact Matrix.det_zero_of_row_eq coeff_ne_zero_of_val_lem (by funext l; simp [hij])

private theorem matrix_linear_ne_zero_lem_200 {ε κ S : Type} [CommRing S] [Nontrivial S] (N : ε → κ → S)
    (col : Fin 0 → κ) : IsSubmoduleMatrixDetExistsPred2 N col ≠ 0 := fun h => by
  have := congrFun h Fin.elim0
  simp [IsSubmoduleMatrixDetExistsPred2, Matrix.det_isEmpty] at this

end MatrixLinearNs1770

open MatrixLinearNs1770 in
public theorem matrix_linear_eq_lem_12792 : MatrixLinearNs1770 := by
  intro G hG hT s e g 𝒞 𝓗 E _ F _ _ w a₀ T deriv_sum_eq_of_coeff_lem x v hS artin_galois_eq_lem_7136 hgen
  classical
  obtain ⟨⟨hL, -⟩, -⟩ := hT
  have h_mem_hyp_2498 : PolynomialRingsNs10.CoreArithmeticNs1630 G := hL.1
  have h_step_hyp_4118 : PolynomialRingsNs10.IsArtinGaloisEqPred4 G := hL.2.2.2.2.2.2.2.1
  have h_step_hyp_58122 : PolynomialRingsNs10.IsMvpolyPolyExistsPred G := hL.2.2.2.2.2.2.2.2.1
  set CombinatoricsGraphNs300 := fun c (q : E.τ × 𝓗.E) => 𝓗.derivDef_2 w a₀ (fun l => deriv_sum_eq_of_coeff_lem q.1 (w l)) c q.2
  set MatrixLinearNs814 := fun c (q : E.τ × 𝓗.E) => 𝓗.derivDef_2 x a₀ (v q.1) c q.2
  let CoreArithmeticNs1482 : ℕ → Prop := fun k => ∃ col : Fin k → E.τ × 𝓗.E, IsSubmoduleMatrixDetExistsPred2 CombinatoricsGraphNs300 col ≠ 0
  set k := Nat.findGreatest CoreArithmeticNs1482 (card 𝓗.E)
  have h_le_hyp_464 : k ≤ card 𝓗.E := Nat.findGreatest_le _
  obtain ⟨col, hcol⟩ : CoreArithmeticNs1482 k := Nat.findGreatest_spec (Nat.zero_le _) ⟨Fin.elim0, matrix_linear_ne_zero_lem_200 CombinatoricsGraphNs300 _⟩
  have hw1 : ∀ col' : Fin (k + 1) → E.τ × 𝓗.E, IsSubmoduleMatrixDetExistsPred2 CombinatoricsGraphNs300 col' = 0 := by
    intro col'
    by_cases h : k + 1 ≤ card 𝓗.E
    · by_contra coeff_ne_zero_of_val_lem
      exact Nat.findGreatest_is_greatest (Nat.lt_succ_self k) h ⟨col', coeff_ne_zero_of_val_lem⟩
    · exact matrix_linear_eq_zero_lem_1316 CombinatoricsGraphNs300 (by omega) col'
  have hx1 : ∀ col' : Fin (k + 1) → E.τ × 𝓗.E, IsSubmoduleMatrixDetExistsPred2 MatrixLinearNs814 col' = 0 := by
    intro col'
    funext row
    exact (matrix_linear_eq_lem_4336 𝓗 a₀ x v col' row).symm.trans (hgen.mvpoly_poly_eq_lem_874 _
      ((matrix_linear_eq_lem_4336 𝓗 a₀ w (fun t l => deriv_sum_eq_of_coeff_lem t (w l)) col' row).trans (congrFun (hw1 col') row)))
  obtain ⟨h_step_hyp_474, h_step_hyp_24364⟩ := Function.ne_iff.mp hcol
  by_cases hx0 : IsSubmoduleMatrixDetExistsPred2 MatrixLinearNs814 col h_step_hyp_474 = 0
  · left
    have hnum := hS.matrix_linear_le_lem_2140
    have he1 : e ≤ G e := (hG.core_arithmetic_le_lem_36 e).le
    have matrix_linear_eq_lem_6442 : e ≤ G^[2] e := hG.core_arithmetic_le_lem_262 2 e
    have h_le_hyp_12062 : G e ≤ G^[2] e := hG.core_arithmetic_le_lem_2330 (i := 1) (by norm_num) le_rfl
    have hz : ∀ l, AlgOfSize (G^[2] e) E.y
        ((Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => deriv_sum_eq_of_coeff_lem q.1 (w q.2)) l) := by
      rintro (l | ⟨t, l⟩)
      · exact abelian_heights_prop_lem_178 matrix_linear_eq_lem_6442 (hgen.lin_indep_exists_lem.2.2 l)
      · have hc := (h_mem_hyp_2498 E e (w (.inl a₀)) (w (.inl a₀)) (hgen.lin_indep_exists_lem.2.2 _) (hgen.lin_indep_exists_lem.2.2 _)).2.2.2.2.2
        have sumDef_588 : E.ConvexMeasureNs1988 (G e) fun i => deriv_sum_eq_of_coeff_lem t (E.y i) := by
          refine ⟨hgen.lin_indep_exists_lem.1.trans he1, hgen.lin_indep_exists_lem.1.trans he1, fun i => ?_⟩
          show AlgOfSize (G e) E.y (deriv_sum_eq_of_coeff_lem t (E.y i))
          rw [hgen.dual t i]
          split_ifs
          · simpa using hc 1 (by simp [Nat.one_le_two_pow])
          · simpa using hc 0 (by simp)
        exact h_step_hyp_4118 E (G e) (deriv_sum_eq_of_coeff_lem t) (w l) sumDef_588 (abelian_heights_prop_lem_178 he1 (hgen.lin_indep_exists_lem.2.2 l))
    have hcard : card 𝒞.θ ≤ s := by
      have : card 𝒞.θ ≤ card (𝒞.θ ⊕ 𝒞.η) := by simp [Fintype.card_sum]
      omega
    have h_eq_hyp_6070 : 3 * e + 1 ≤ G e := by
      have h1 := hG.2 e
      have h2 : (e + 2) ^ 2 ≤ (e + 2) ^ (e + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have hsize : k * (s + 1 + card 𝒞.θ + k) ≤ G^[2] e :=
      hG.tensor_liouville_le_lem_8 (i := 1) (x := k) (y := s + 1 + card 𝒞.θ + k) (by show k ≤ G e; omega)
        (by show s + 1 + card 𝒞.θ + k ≤ G e; omega)
    have hb := witt_subspace_prop_of_mvpoly_poly_lem_190 hsize (matrix_linear_prop_lem_2362 𝓗 hS a₀ col h_step_hyp_474)
    have coeff_ne_zero_of_val_lem : aeval (Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => deriv_sum_eq_of_coeff_lem q.1 (w q.2)) (mvpolyPolyDef_1414 𝓗 a₀ col h_step_hyp_474) ≠ 0 := by
      exact (matrix_linear_eq_lem_4336 𝓗 a₀ w (fun t l => deriv_sum_eq_of_coeff_lem t (w l)) col h_step_hyp_474).trans_ne h_step_hyp_24364
    obtain ⟨H, h_ne_zero_hyp_280, h_step_hyp_60686, h_step_hyp_24646⟩ := h_step_hyp_58122 E (G^[2] e) _ (Sum.elim w fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => deriv_sum_eq_of_coeff_lem q.1 (w q.2))
      (Sum.inl ∘ Sum.inl ∘ T) _
      (funext fun t => congrFun hgen.free t) hz hb coeff_ne_zero_of_val_lem
    have val_fld_4290 : G (G^[2] e) ≤ G^[9] e := by
      rw [← Function.iterate_succ_apply' G 2 e]
      exact hG.core_arithmetic_le_lem_2330 (by norm_num) le_rfl
    refine ⟨H, h_ne_zero_hyp_280, witt_subspace_prop_of_mvpoly_poly_lem_190 val_fld_4290 h_step_hyp_60686, ?_⟩
    have witt_subspace_eq_zero_lem_174 : aeval (Sum.elim x fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) (mvpolyPolyDef_1414 𝓗 a₀ col h_step_hyp_474) = 0 :=
      (matrix_linear_eq_lem_4336 𝓗 a₀ x v col h_step_hyp_474).trans hx0
    have hH := h_step_hyp_24646 F (Sum.elim x fun q : E.τ × (𝒞.θ ⊕ 𝒞.η) => v q.1 q.2) hgen.mvpoly_poly_eq_lem_874 witt_subspace_eq_zero_lem_174
    simpa only [Function.comp_def, Sum.elim_inl] using hH
  · exact Or.inr ⟨k, col, ⟨hcol, hw1⟩, ⟨fun h => hx0 (congrFun h h_step_hyp_474), hx1⟩⟩

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.AbelianHeightsNs546
