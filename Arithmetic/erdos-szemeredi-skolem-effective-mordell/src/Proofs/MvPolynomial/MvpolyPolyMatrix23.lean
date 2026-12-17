module
public import Proofs.MvPolynomial.MvpolyPolyMatrix64
public import Proofs.MvPolynomial.MvpolyPolyMatrixLt

@[expose] public section

noncomputable section

namespace aux_sym_5167.AuxNs2876

open MvPolynomial Matrix Polynomial Fintype

variable {k : Type} [Field k] {n : ℕ} {ι : Type}

def auxDef_546 (D : ℕ) (z : ι × Fin D → MvPolynomial (Fin n) k) : ι → MvPolynomial (Fin (n + 1)) k :=
  fun i => (finSuccEquiv k n).symm (polySumDef_30 D z i)

theorem eq_of_mvpoly_lem_78 (D : ℕ) (z : ι × Fin D → MvPolynomial (Fin n) k) (i : ι) :
    finSuccEquiv k n (auxDef_546 D z i) = polySumDef_30 D z i := by
  simp [auxDef_546]

theorem mvpoly_eq_zero_lem_18 (D : ℕ) : auxDef_546 D (0 : ι × Fin D → MvPolynomial (Fin n) k) = 0 := by
  funext i
  simp [auxDef_546, aux_eq_zero_lem_1797]

theorem eq_of_mvpoly_lem_126 (D : ℕ) (z w : ι × Fin D → MvPolynomial (Fin n) k) :
    auxDef_546 D (z + w) = auxDef_546 D z + auxDef_546 D w := by
  funext i
  simp [auxDef_546, aux_eq_lem_15172]

theorem poly_eq_of_mvpoly_lem_25 (D : ℕ) (ρ : MvPolynomial (Fin n) k) (z : ι × Fin D → MvPolynomial (Fin n) k) :
    auxDef_546 D (ρ • z) = (finSuccEquiv k n).symm (Polynomial.C ρ) • auxDef_546 D z := by
  funext i
  simp [auxDef_546, aux_eq_lem_10827]

theorem mvpoly_le_lem_105 {D B : ℕ} {z : ι × Fin D → MvPolynomial (Fin n) k}
    (hz : ∀ p, (z p).totalDegree ≤ B) (i : ι) : (auxDef_546 D z i).totalDegree ≤ D + B := by
  refine (mvpoly_poly_le_of_coeff_lem_4 _ B fun s => ?_).trans
    (Nat.add_le_add_right (Polynomial.natDegree_le_of_degree_le (aux_lt_lem_1173 D z i).le) B)
  rw [coeff_lt_lem_7]
  split_ifs
  · exact hz _
  · simp

theorem eq_of_mvpoly_lem_87 {D : ℕ} {y : ι → MvPolynomial (Fin (n + 1)) k}
    (hy : ∀ i, (finSuccEquiv k n (y i)).degree < D) :
    auxDef_546 D (coeffDef_3 D fun i => finSuccEquiv k n (y i)) = y := by
  funext i
  simp only [auxDef_546]
  rw [eq_of_poly_lem_227 hy]
  simp

variable [Fintype ι]

theorem eq_of_mvpoly_matrix_lem_8 {μ : Type} (c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k))
    (u : ι → MvPolynomial (Fin (n + 1)) k) (m : μ) :
    finSuccEquiv k n ((c *ᵥ u) m) = (c.map (finSuccEquiv k n) *ᵥ fun i => finSuccEquiv k n (u i)) m := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

omit [Fintype ι] in
theorem poly_le_of_mvpoly_matrix_lem {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (m : μ) (i : ι) : (c.map (finSuccEquiv k n) m i).natDegree ≤ E := by
  rw [Matrix.map_apply, natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ _).trans (hc m i)

theorem eq_of_mvpoly_matrix_lem_25 {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {D E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (z : ι × Fin D → MvPolynomial (Fin n) k) :
    c *ᵥ auxDef_546 D z = auxDef_546 (D + E) (matrixCoeffDef_6 D E (c.map (finSuccEquiv k n)) *ᵥ z) := by
  funext m
  apply (finSuccEquiv k n).injective
  rw [eq_of_mvpoly_matrix_lem_8, eq_of_mvpoly_lem_78]
  simp only [eq_of_mvpoly_lem_78]
  rw [eq_of_poly_matrix_lem_4 (poly_le_of_mvpoly_matrix_lem hc)]

theorem of_mvpoly_matrix_lem_15 {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)}
    {D E : ℕ} (hc : ∀ m i, (c m i).totalDegree ≤ E) {y : ι → MvPolynomial (Fin (n + 1)) k}
    (hy : ∀ i, (finSuccEquiv k n (y i)).degree < D) :
    matrixCoeffDef_6 D E (c.map (finSuccEquiv k n)) *ᵥ coeffDef_3 D (fun i => finSuccEquiv k n (y i)) =
      coeffDef_3 (D + E) (fun m => finSuccEquiv k n ((c *ᵥ y) m)) := by
  rw [eq_of_poly_matrix_lem_5 (poly_le_of_mvpoly_matrix_lem hc) hy]
  congr 1
  funext m
  rw [eq_of_mvpoly_matrix_lem_8]

omit [Fintype ι] in
theorem mvpoly_le_of_matrix_lem_2 {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {D E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (p : μ × Fin (D + E)) (q : ι × Fin D) :
    (matrixCoeffDef_6 D E (c.map (finSuccEquiv k n)) p q).totalDegree ≤ E := by
  unfold matrixCoeffDef_6
  split_ifs
  · exact (mvpoly_coeff_le_lem_21 _ _).trans (hc _ _)
  · simp

theorem aux_le_lem_8810 {t s g : ℕ} (ht : t ≤ g) (hs : s ≤ g) :
    t * (g ^ 2 + g ^ 2) + s * g ^ 2 ≤ 10 * (g + 1) ^ 3 := by
  have h1 : t * (g ^ 2 + g ^ 2) ≤ g * (g ^ 2 + g ^ 2) := Nat.mul_le_mul_right _ ht
  have h2 : s * g ^ 2 ≤ g * g ^ 2 := Nat.mul_le_mul_right _ hs
  have h3 : g ^ 3 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ g) 3
  have h4 : g * (g ^ 2 + g ^ 2) + g * g ^ 2 = 3 * g ^ 3 := by ring
  omega

theorem aux_le_lem_5654 (g : ℕ) : g ^ 2 + g ^ 2 ≤ 10 * (g + 1) ^ 3 := by
  have h1 : g ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ g) 2
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
  omega

theorem of_mvpoly_matrix_lem_10 (aux_sym_2075 : AuxNs6186) {β : ℕ → ℕ} (hβ : mvpolyMatrixCardDef_10 n β) [Infinite k] {μ : Type}
    [Fintype μ] [DecidableEq ι] {g : ℕ} (A : Matrix μ ι (MvPolynomial (Fin (n + 1)) k))
    (hι : card ι ≤ g) (T : Finset ι) (Δ : MvPolynomial (Fin (n + 1)) k)
    (a : Matrix T μ (MvPolynomial (Fin (n + 1)) k))
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) (h_step_43949 : Δ.totalDegree ≤ g ^ 2)
    (ha : ∀ i m, (a i m).totalDegree ≤ g ^ 2) (hc : ∀ i j, ((a * A) i j).totalDegree ≤ g ^ 2)
    (hdiag : ∀ i j : T, (a * A) i j = if i = j then Δ else 0)
    (aux_sym_5181 : ∀ x, (a * A) *ᵥ x = 0 → A *ᵥ x = 0) :
    AuxNs3572 A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3) := by
  classical
  have hG := aux_le_lem_5654 g
  have hcard : card (T × Fin (g ^ 2 + g ^ 2)) + card (ι × Fin (g ^ 2)) ≤ 10 * (g + 1) ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    exact aux_le_lem_8810 ((Finset.card_le_univ T).trans hι) hι
  have h_step_2799 := hβ (10 * (g + 1) ^ 3) k (T × Fin (g ^ 2 + g ^ 2)) (ι × Fin (g ^ 2))
    (matrixCoeffDef_6 (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n))) hcard
    (fun p q => (mvpoly_le_of_matrix_lem_2 hc p q).trans (by omega))
  constructor
  · intro x hx
    have hcx : (a * A) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    obtain ⟨y, hy, h_step_47632, h_step_26873⟩ := aux_lem_11190 aux_sym_2075 hΔ hdiag h_step_43949 hc x 0 (fun i => by simp) hcx
    have hy0 : matrixCoeffDef_6 (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n)) *ᵥ
        coeffDef_3 (g ^ 2) (fun i => finSuccEquiv k n (y i)) = 0 := by
      rw [of_mvpoly_matrix_lem_15 hc h_step_47632, hy]
      funext p
      simp [coeffDef_3]
    have hmem := h_step_2799.1 _ hy0
    have hsub : {v | (a * A) *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ g ^ 2} ⊆
        {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3} :=
      fun v aux_sym_6589 => ⟨aux_sym_5181 v aux_sym_6589.1, fun i => (aux_sym_6589.2 i).trans (by omega)⟩
    rw [← sub_add_cancel x y]
    refine add_mem (Submodule.span_mono hsub h_step_26873) ?_
    rw [← eq_of_mvpoly_lem_87 h_step_47632]
    generalize coeffDef_3 (g ^ 2) (fun i => finSuccEquiv k n (y i)) = w at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem w hw =>
      refine Submodule.subset_span ⟨aux_sym_5181 _ ?_, fun i => (mvpoly_le_lem_105 hw.2 i).trans (by omega)⟩
      rw [eq_of_mvpoly_matrix_lem_25 hc, hw.1, mvpoly_eq_zero_lem_18]
    | zero => rw [mvpoly_eq_zero_lem_18]; exact Submodule.zero_mem _
    | add w w' _ _ h h' => rw [eq_of_mvpoly_lem_126]; exact add_mem h h'
    | smul ρ w _ h => rw [poly_eq_of_mvpoly_lem_25]; exact Submodule.smul_mem _ _ h
  · intro x e hxe
    have hab : ∀ i, ((a *ᵥ (A *ᵥ x)) i).totalDegree ≤ e + g ^ 2 := by
      intro i
      show (∑ m, a i m * (A *ᵥ x) m).totalDegree ≤ e + g ^ 2
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => (totalDegree_mul _ _).trans ?_)
      have := ha i m
      have := hxe m
      omega
    have h_step_37375 : ∀ i : T, ∃ q r, (a *ᵥ (A *ᵥ x)) i = Δ * q + r ∧
        q.totalDegree ≤ ((a *ᵥ (A *ᵥ x)) i).totalDegree ∧ r.totalDegree ≤ ((a *ᵥ (A *ᵥ x)) i).totalDegree ∧
        (r = 0 ∨ r.degreeOf 0 < Δ.totalDegree) := fun i => aux_sym_2075 k n Δ _ hΔ
    choose q r hqr hq hr hr0 using h_step_37375
    set Q : ι → MvPolynomial (Fin (n + 1)) k := fun j => if h : j ∈ T then q ⟨j, h⟩ else 0 with hQ
    have h_step_36346 : (a * A) *ᵥ Q = fun i => Δ * q i := by
      funext i
      rw [finset_sum_eq_of_mvpoly_lem_6 hdiag,
        Finset.sum_eq_zero fun j hj => by simp [hQ, (Finset.mem_filter.mp hj).2], add_zero]
      simp [hQ]
    have hcx : (a * A) *ᵥ x = a *ᵥ (A *ᵥ x) := (Matrix.mulVec_mulVec x a A).symm
    have h_step_49192 : (a * A) *ᵥ (x - Q) = r := by
      rw [Matrix.mulVec_sub, hcx, h_step_36346]
      funext i
      simp only [Pi.sub_apply]
      rw [hqr i]
      ring
    obtain ⟨y, hy, h_step_47632, -⟩ := aux_lem_11190 aux_sym_2075 hΔ hdiag h_step_43949 hc (x - Q) r
      (fun i => lt_of_mvpoly_lem_3 (hr0 i)) h_step_49192
    have hrhs : ∀ p, ((matrixCoeffDef_6 (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n)) *ᵥ
        coeffDef_3 (g ^ 2) (fun i => finSuccEquiv k n (y i))) p).totalDegree ≤ e + g ^ 2 := by
      intro p
      rw [of_mvpoly_matrix_lem_15 hc h_step_47632, hy]
      simp only [coeffDef_3]
      exact (mvpoly_coeff_le_lem_21 _ _).trans ((hr p.1).trans (hab p.1))
    obtain ⟨z, hz, h_step_36819⟩ := h_step_2799.2 _ (e + g ^ 2) hrhs
    have aux_sym_10160 : (a * A) *ᵥ auxDef_546 (g ^ 2) z = r := by
      rw [eq_of_mvpoly_matrix_lem_25 hc, hz, of_mvpoly_matrix_lem_15 hc h_step_47632, hy]
      refine eq_of_mvpoly_lem_87 fun i => (lt_of_mvpoly_lem_3 (hr0 i)).trans_le ?_
      exact_mod_cast h_step_43949.trans (Nat.le_add_right _ _)
    refine ⟨Q + auxDef_546 (g ^ 2) z, ?_, fun i => ?_⟩
    · have h0 : (a * A) *ᵥ (Q + auxDef_546 (g ^ 2) z - x) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_add, aux_sym_10160, h_step_36346, hcx]
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
        rw [hqr i]
        ring
      have h1 := aux_sym_5181 _ h0
      rw [Matrix.mulVec_sub, sub_eq_zero] at h1
      exact h1
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp only [hQ]
        split_ifs with h
        · exact (hq _).trans ((hab _).trans (by omega))
        · simp
      · exact (mvpoly_le_lem_105 h_step_36819 i).trans (by omega)

end aux_sym_5167.AuxNs2876
