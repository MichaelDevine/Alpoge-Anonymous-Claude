module
public import Proofs.PolynomialRings.PolynomialMvpolyPoly92
public import Proofs.MatrixLinear.ArtinGaloisNs1256DegLt22

@[expose] public section

noncomputable section

namespace Arithmetic2.ArtinGaloisNs1256

open MvPolynomial Matrix Polynomial Fintype

variable {k : Type} [Field k] {n : ℕ} {ι : Type}

def mvpolyPolyMvpolyDef_18 (D : ℕ) (z : ι × Fin D → MvPolynomial (Fin n) k) : ι → MvPolynomial (Fin (n + 1)) k :=
  fun i => (finSuccEquiv k n).symm (matrixSumDef_20 D z i)

theorem matrix_linear_eq_of_mvpoly_poly_lem_136 (D : ℕ) (z : ι × Fin D → MvPolynomial (Fin n) k) (i : ι) :
    finSuccEquiv k n (mvpolyPolyMvpolyDef_18 D z i) = matrixSumDef_20 D z i := by
  simp [mvpolyPolyMvpolyDef_18]

theorem mvpoly_poly_eq_zero_lem_102 (D : ℕ) : mvpolyPolyMvpolyDef_18 D (0 : ι × Fin D → MvPolynomial (Fin n) k) = 0 := by
  funext i
  simp [mvpolyPolyMvpolyDef_18, coeff_eq_zero_lem_306]

theorem matrix_linear_eq_of_mvpoly_poly_lem_248 (D : ℕ) (z w : ι × Fin D → MvPolynomial (Fin n) k) :
    mvpolyPolyMvpolyDef_18 D (z + w) = mvpolyPolyMvpolyDef_18 D z + mvpolyPolyMvpolyDef_18 D w := by
  funext i
  simp [mvpolyPolyMvpolyDef_18, polynomial_rings_eq_lem_6766]

theorem poly_eq_of_mvpoly_lem_142 (D : ℕ) (ρ : MvPolynomial (Fin n) k) (z : ι × Fin D → MvPolynomial (Fin n) k) :
    mvpolyPolyMvpolyDef_18 D (ρ • z) = (finSuccEquiv k n).symm (Polynomial.C ρ) • mvpolyPolyMvpolyDef_18 D z := by
  funext i
  simp [mvpolyPolyMvpolyDef_18, polynomial_rings_eq_lem_4814]

theorem tot_deg_le_of_mvpoly_poly_lem_104 {D B : ℕ} {z : ι × Fin D → MvPolynomial (Fin n) k}
    (hz : ∀ p, (z p).totalDegree ≤ B) (i : ι) : (mvpolyPolyMvpolyDef_18 D z i).totalDegree ≤ D + B := by
  refine (nat_deg_tot_deg_le_of_mvpoly_poly_lem_24 _ B fun s => ?_).trans
    (Nat.add_le_add_right (Polynomial.natDegree_le_of_degree_le (coeff_deg_lt_lem_6 D z i).le) B)
  rw [polynomial_rings_lt_of_coeff_lem]
  split_ifs
  · exact hz _
  · simp

theorem matrix_linear_eq_of_mvpoly_poly_lem_164 {D : ℕ} {y : ι → MvPolynomial (Fin (n + 1)) k}
    (hy : ∀ i, (finSuccEquiv k n (y i)).degree < D) :
    mvpolyPolyMvpolyDef_18 D (mvpolyPolyDef_92 D fun i => finSuccEquiv k n (y i)) = y := by
  funext i
  simp only [mvpolyPolyMvpolyDef_18]
  rw [polynomial_rings_eq_of_deg_lem_10 hy]
  simp

variable [Fintype ι]

theorem matrix_linear_eq_of_mvpoly_poly_lem_204 {μ : Type} (c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k))
    (u : ι → MvPolynomial (Fin (n + 1)) k) (m : μ) :
    finSuccEquiv k n ((c *ᵥ u) m) = (c.map (finSuccEquiv k n) *ᵥ fun i => finSuccEquiv k n (u i)) m := by
  simp [Matrix.mulVec, dotProduct, map_sum, map_mul]

omit [Fintype ι] in
theorem nat_deg_le_of_mvpoly_poly_lem_16 {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (m : μ) (i : ι) : (c.map (finSuccEquiv k n) m i).natDegree ≤ E := by
  rw [Matrix.map_apply, natDegree_finSuccEquiv]
  exact (degreeOf_le_totalDegree _ _).trans (hc m i)

theorem matrix_linear_eq_of_mvpoly_poly_lem_452 {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {D E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (z : ι × Fin D → MvPolynomial (Fin n) k) :
    c *ᵥ mvpolyPolyMvpolyDef_18 D z = mvpolyPolyMvpolyDef_18 (D + E) (IsMatrixCoeffMatrixLePred D E (c.map (finSuccEquiv k n)) *ᵥ z) := by
  funext m
  apply (finSuccEquiv k n).injective
  rw [matrix_linear_eq_of_mvpoly_poly_lem_204, matrix_linear_eq_of_mvpoly_poly_lem_136]
  simp only [matrix_linear_eq_of_mvpoly_poly_lem_136]
  rw [polynomial_rings_eq_of_matrix_nat_deg_lem (nat_deg_le_of_mvpoly_poly_lem_16 hc)]

theorem matrix_linear_eq_of_mvpoly_poly_lem_252 {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)}
    {D E : ℕ} (hc : ∀ m i, (c m i).totalDegree ≤ E) {y : ι → MvPolynomial (Fin (n + 1)) k}
    (hy : ∀ i, (finSuccEquiv k n (y i)).degree < D) :
    IsMatrixCoeffMatrixLePred D E (c.map (finSuccEquiv k n)) *ᵥ mvpolyPolyDef_92 D (fun i => finSuccEquiv k n (y i)) =
      mvpolyPolyDef_92 (D + E) (fun m => finSuccEquiv k n ((c *ᵥ y) m)) := by
  rw [polynomial_rings_eq_of_matrix_deg_lem (nat_deg_le_of_mvpoly_poly_lem_16 hc) hy]
  congr 1
  funext m
  rw [matrix_linear_eq_of_mvpoly_poly_lem_204]

omit [Fintype ι] in
theorem tot_deg_le_of_mvpoly_poly_lem_36 {μ : Type} {c : Matrix μ ι (MvPolynomial (Fin (n + 1)) k)} {D E : ℕ}
    (hc : ∀ m i, (c m i).totalDegree ≤ E) (p : μ × Fin (D + E)) (q : ι × Fin D) :
    (IsMatrixCoeffMatrixLePred D E (c.map (finSuccEquiv k n)) p q).totalDegree ≤ E := by
  unfold IsMatrixCoeffMatrixLePred
  split_ifs
  · exact (coeff_tot_deg_le_of_mvpoly_poly_lem_14 _ _).trans (hc _ _)
  · simp

theorem matrix_linear_le_lem_2058 {t s g : ℕ} (ht : t ≤ g) (hs : s ≤ g) :
    t * (g ^ 2 + g ^ 2) + s * g ^ 2 ≤ 10 * (g + 1) ^ 3 := by
  have h1 : t * (g ^ 2 + g ^ 2) ≤ g * (g ^ 2 + g ^ 2) := Nat.mul_le_mul_right _ ht
  have h2 : s * g ^ 2 ≤ g * g ^ 2 := Nat.mul_le_mul_right _ hs
  have h3 : g ^ 3 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_left (Nat.le_succ g) 3
  have h4 : g * (g ^ 2 + g ^ 2) + g * g ^ 2 = 3 * g ^ 3 := by ring
  omega

theorem matrix_linear_le_lem_1316 (g : ℕ) : g ^ 2 + g ^ 2 ≤ 10 * (g + 1) ^ 3 := by
  have h1 : g ^ 2 ≤ (g + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ g) 2
  have h2 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right (Nat.succ_pos g) (by norm_num)
  omega

theorem matrix_linear_prop_of_mvpoly_poly_lem_160 (log_height_le_lem_26 : PolynomialRingsNs2084) {β : ℕ → ℕ} (hβ : IsMvpolyPolyMatrixLePred8 n β) [Infinite k] {μ : Type}
    [Fintype μ] [DecidableEq ι] {g : ℕ} (A : Matrix μ ι (MvPolynomial (Fin (n + 1)) k))
    (hι : card ι ≤ g) (T : Finset ι) (Δ : MvPolynomial (Fin (n + 1)) k)
    (a : Matrix T μ (MvPolynomial (Fin (n + 1)) k))
    (hΔ : Δ.coeff (Finsupp.single 0 Δ.totalDegree) ≠ 0) (h_tot_deg_le_hyp_74 : Δ.totalDegree ≤ g ^ 2)
    (ha : ∀ i m, (a i m).totalDegree ≤ g ^ 2) (hc : ∀ i j, ((a * A) i j).totalDegree ≤ g ^ 2)
    (hdiag : ∀ i j : T, (a * A) i j = if i = j then Δ else 0)
    (det_exists_lem_30 : ∀ x, (a * A) *ᵥ x = 0 → A *ᵥ x = 0) :
    MatrixLinearNs1432 A (β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3) := by
  classical
  have hG := matrix_linear_le_lem_1316 g
  have hcard : card (T × Fin (g ^ 2 + g ^ 2)) + card (ι × Fin (g ^ 2)) ≤ 10 * (g + 1) ^ 3 := by
    simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
    exact matrix_linear_le_lem_2058 ((Finset.card_le_univ T).trans hι) hι
  have h_exists_hyp_20 := hβ (10 * (g + 1) ^ 3) k (T × Fin (g ^ 2 + g ^ 2)) (ι × Fin (g ^ 2))
    (IsMatrixCoeffMatrixLePred (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n))) hcard
    (fun p q => (tot_deg_le_of_mvpoly_poly_lem_36 hc p q).trans (by omega))
  constructor
  · intro x hx
    have hcx : (a * A) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
    obtain ⟨y, hy, h_step_hyp_53816, h_mem_hyp_2074⟩ := mvpoly_poly_submodule_exists_lem_10 log_height_le_lem_26 hΔ hdiag h_tot_deg_le_hyp_74 hc x 0 (fun i => by simp) hcx
    have hy0 : IsMatrixCoeffMatrixLePred (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n)) *ᵥ
        mvpolyPolyDef_92 (g ^ 2) (fun i => finSuccEquiv k n (y i)) = 0 := by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_252 hc h_step_hyp_53816, hy]
      funext p
      simp [mvpolyPolyDef_92]
    have hmem := h_exists_hyp_20.1 _ hy0
    have hsub : {v | (a * A) *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ g ^ 2} ⊆
        {v | A *ᵥ v = 0 ∧ ∀ i, (v i).totalDegree ≤ β (10 * (g + 1) ^ 3) + 10 * (g + 1) ^ 3} :=
      fun v core_arithmetic_eq_lem_15176 => ⟨det_exists_lem_30 v core_arithmetic_eq_lem_15176.1, fun i => (core_arithmetic_eq_lem_15176.2 i).trans (by omega)⟩
    rw [← sub_add_cancel x y]
    refine add_mem (Submodule.span_mono hsub h_mem_hyp_2074) ?_
    rw [← matrix_linear_eq_of_mvpoly_poly_lem_164 h_step_hyp_53816]
    generalize mvpolyPolyDef_92 (g ^ 2) (fun i => finSuccEquiv k n (y i)) = w at hmem ⊢
    induction hmem using Submodule.span_induction with
    | mem w hw =>
      refine Submodule.subset_span ⟨det_exists_lem_30 _ ?_, fun i => (tot_deg_le_of_mvpoly_poly_lem_104 hw.2 i).trans (by omega)⟩
      rw [matrix_linear_eq_of_mvpoly_poly_lem_452 hc, hw.1, mvpoly_poly_eq_zero_lem_102]
    | zero => rw [mvpoly_poly_eq_zero_lem_102]; exact Submodule.zero_mem _
    | add w w' _ _ h h' => rw [matrix_linear_eq_of_mvpoly_poly_lem_248]; exact add_mem h h'
    | smul ρ w _ h => rw [poly_eq_of_mvpoly_lem_142]; exact Submodule.smul_mem _ _ h
  · intro x e hxe
    have hab : ∀ i, ((a *ᵥ (A *ᵥ x)) i).totalDegree ≤ e + g ^ 2 := by
      intro i
      show (∑ m, a i m * (A *ᵥ x) m).totalDegree ≤ e + g ^ 2
      refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun m _ => (totalDegree_mul _ _).trans ?_)
      have := ha i m
      have := hxe m
      omega
    have h_step_hyp_42360 : ∀ i : T, ∃ q r, (a *ᵥ (A *ᵥ x)) i = Δ * q + r ∧
        q.totalDegree ≤ ((a *ᵥ (A *ᵥ x)) i).totalDegree ∧ r.totalDegree ≤ ((a *ᵥ (A *ᵥ x)) i).totalDegree ∧
        (r = 0 ∨ r.degreeOf 0 < Δ.totalDegree) := fun i => log_height_le_lem_26 k n Δ _ hΔ
    choose q r hqr hq hr hr0 using h_step_hyp_42360
    set Q : ι → MvPolynomial (Fin (n + 1)) k := fun j => if h : j ∈ T then q ⟨j, h⟩ else 0 with hQ
    have h_eq_hyp_6320 : (a * A) *ᵥ Q = fun i => Δ * q i := by
      funext i
      rw [sum_mem_of_mvpoly_poly_lem_50 hdiag,
        Finset.sum_eq_zero fun j hj => by simp [hQ, (Finset.mem_filter.mp hj).2], add_zero]
      simp [hQ]
    have hcx : (a * A) *ᵥ x = a *ᵥ (A *ᵥ x) := (Matrix.mulVec_mulVec x a A).symm
    have h_eq_hyp_8606 : (a * A) *ᵥ (x - Q) = r := by
      rw [Matrix.mulVec_sub, hcx, h_eq_hyp_6320]
      funext i
      simp only [Pi.sub_apply]
      rw [hqr i]
      ring
    obtain ⟨y, hy, h_step_hyp_53816, -⟩ := mvpoly_poly_submodule_exists_lem_10 log_height_le_lem_26 hΔ hdiag h_tot_deg_le_hyp_74 hc (x - Q) r
      (fun i => deg_lt_of_mvpoly_poly_lem_2 (hr0 i)) h_eq_hyp_8606
    have hrhs : ∀ p, ((IsMatrixCoeffMatrixLePred (g ^ 2) (g ^ 2) ((a * A).map (finSuccEquiv k n)) *ᵥ
        mvpolyPolyDef_92 (g ^ 2) (fun i => finSuccEquiv k n (y i))) p).totalDegree ≤ e + g ^ 2 := by
      intro p
      rw [matrix_linear_eq_of_mvpoly_poly_lem_252 hc h_step_hyp_53816, hy]
      simp only [mvpolyPolyDef_92]
      exact (coeff_tot_deg_le_of_mvpoly_poly_lem_14 _ _).trans ((hr p.1).trans (hab p.1))
    obtain ⟨z, hz, h_nat_deg_lt_hyp_22⟩ := h_exists_hyp_20.2 _ (e + g ^ 2) hrhs
    have prop_fld_2202 : (a * A) *ᵥ mvpolyPolyMvpolyDef_18 (g ^ 2) z = r := by
      rw [matrix_linear_eq_of_mvpoly_poly_lem_452 hc, hz, matrix_linear_eq_of_mvpoly_poly_lem_252 hc h_step_hyp_53816, hy]
      refine matrix_linear_eq_of_mvpoly_poly_lem_164 fun i => (deg_lt_of_mvpoly_poly_lem_2 (hr0 i)).trans_le ?_
      exact_mod_cast h_tot_deg_le_hyp_74.trans (Nat.le_add_right _ _)
    refine ⟨Q + mvpolyPolyMvpolyDef_18 (g ^ 2) z, ?_, fun i => ?_⟩
    · have h0 : (a * A) *ᵥ (Q + mvpolyPolyMvpolyDef_18 (g ^ 2) z - x) = 0 := by
        rw [Matrix.mulVec_sub, Matrix.mulVec_add, prop_fld_2202, h_eq_hyp_6320, hcx]
        funext i
        simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply]
        rw [hqr i]
        ring
      have h1 := det_exists_lem_30 _ h0
      rw [Matrix.mulVec_sub, sub_eq_zero] at h1
      exact h1
    · refine (totalDegree_add _ _).trans (max_le ?_ ?_)
      · simp only [hQ]
        split_ifs with h
        · exact (hq _).trans ((hab _).trans (by omega))
        · simp
      · exact (tot_deg_le_of_mvpoly_poly_lem_104 h_nat_deg_lt_hyp_22 i).trans (by omega)

end Arithmetic2.ArtinGaloisNs1256
