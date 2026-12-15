module
public import Proofs.MatrixLinear.ArtinGaloisNs1256MatrixLinearNs1432
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart2

@[expose] public section

noncomputable section
namespace Arithmetic2.ArtinGaloisNs1256.PolynomialRingsNs80
open MvPolynomial Arithmetic2.V.EffectiveForm Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def IsPolynomialRingsIffPred2 (σ : Type) [Fintype σ] [DecidableEq σ] (k : ℕ) : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (k + 1)).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem card_iff_lem_2 {k : ℕ} {s : σ →₀ ℕ} : s ∈ IsPolynomialRingsIffPred2 σ k ↔ ∀ i, s i ≤ k := by
  rw [IsPolynomialRingsIffPred2, Finset.mem_map_equiv]
  simp [Fintype.mem_piFinset]

theorem mvpoly_poly_card_le_lem_18 (k : ℕ) : (IsPolynomialRingsIffPred2 σ k).card = (k + 1) ^ Fintype.card σ := by
  simp [IsPolynomialRingsIffPred2]

theorem polynomial_rings_mem_of_mvpoly_poly_lem_168 {R : Type} [CommSemiring R] {p : MvPolynomial σ R} {k : ℕ}
    (hp : p.totalDegree ≤ k) {s : σ →₀ ℕ} (hs : s ∈ p.support) : s ∈ IsPolynomialRingsIffPred2 σ k :=
  card_iff_lem_2.mpr fun i => ((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree p
      i)).trans hp

def matrixMvpolyPolyDef {μ ι : Type} (A : Matrix μ ι (MvPolynomial σ ℤ)) (k k' : ℕ) :
    Matrix (μ × IsPolynomialRingsIffPred2 σ k') (ι × IsPolynomialRingsIffPred2 σ k) ℤ :=
  fun p q => (A p.1 q.1 * monomial (q.2 : σ →₀ ℕ) 1).coeff p.2

def mvpolyPolyProdDef {Λ ι : Type} [CommRing Λ] (k : ℕ) (c : ι × IsPolynomialRingsIffPred2 σ k → Λ) : ι → MvPolynomial σ Λ :=
  fun i => ∑ s : IsPolynomialRingsIffPred2 σ k, monomial (s : σ →₀ ℕ) (c (i, s))

def mvpolyPolyDef_92 {Λ ι : Type} [CommRing Λ] (k : ℕ) (x : ι → MvPolynomial σ Λ) : ι × IsPolynomialRingsIffPred2 σ k → Λ
    :=
  fun p => (x p.1).coeff p.2

theorem polynomial_rings_eq_of_mvpoly_poly_lem_216 {Λ ι : Type} [CommRing Λ] {k : ℕ} {x : ι → MvPolynomial σ Λ}
    (hx : ∀ i, (x i).totalDegree ≤ k) : mvpolyPolyProdDef k (mvpolyPolyDef_92 k x) = x := by
  funext i
  calc mvpolyPolyProdDef k (mvpolyPolyDef_92 k x) i = ∑ s ∈ IsPolynomialRingsIffPred2 σ k, monomial s ((x i).coeff s) :=
        Finset.sum_coe_sort (IsPolynomialRingsIffPred2 σ k) fun s => monomial s ((x i).coeff s)
    _ = ∑ s ∈ (x i).support, monomial s ((x i).coeff s) :=
        (Finset.sum_subset (fun s hs => polynomial_rings_mem_of_mvpoly_poly_lem_168 (hx i) hs)
          fun s _ hs => by rw [notMem_support_iff.mp hs, monomial_zero]).symm
    _ = x i := (as_sum (x i)).symm

theorem mvpoly_poly_sum_eq_lem_58 {Λ ι κ : Type} [CommRing Λ] [Fintype κ] (k : ℕ) (a : κ → Λ)
    (w : κ → ι × IsPolynomialRingsIffPred2 σ k → Λ) :
    mvpolyPolyProdDef k (∑ j, a j • w j) = ∑ j, (C (a j) : MvPolynomial σ Λ) • mvpolyPolyProdDef k (w j) := by
  funext i
  simp only [mvpolyPolyProdDef, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum,
      C_mul_monomial]
  exact Finset.sum_comm

theorem polynomial_rings_eq_lem_298 {Λ ι : Type} [CommRing Λ] (k : ℕ) (c : ι × IsPolynomialRingsIffPred2 σ k → ℤ) (i : ι) :
    mvpolyPolyIdealDef_42 Λ (mvpolyPolyProdDef k c i) = mvpolyPolyProdDef k (fun q => (c q : Λ)) i := by
  simp [mvpolyPolyProdDef, mvpolyPolyIdealDef_42, map_monomial]

theorem coeff_prop_of_mvpoly_poly_lem_16 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ
    ℤ))
    (k : ℕ) (c : ι × IsPolynomialRingsIffPred2 σ k → Λ) (m : μ) (t : σ →₀ ℕ) :
    ((A.map (mvpolyPolyIdealDef_42 Λ) *ᵥ mvpolyPolyProdDef k c) m).coeff t =
      ∑ q : ι × IsPolynomialRingsIffPred2 σ k, ((A m q.1 * monomial (q.2 : σ →₀ ℕ) 1).coeff t : Λ) * c q := by
  simp only [mulVec, dotProduct, Matrix.map_apply, mvpolyPolyProdDef, Finset.mul_sum, coeff_sum,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_mul_monomial', coeff_mul_monomial']
  split_ifs <;> simp [mvpolyPolyIdealDef_42, coeff_map]

theorem coeff_eq_of_mvpoly_poly_lem_398 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ
    ℤ))
    (k k' : ℕ) (c : ι × IsPolynomialRingsIffPred2 σ k → Λ) (m : μ) (t : IsPolynomialRingsIffPred2 σ k') :
    ((matrixMvpolyPolyDef A k k').map (Int.cast : ℤ → Λ) *ᵥ c) (m, t) = ((A.map (mvpolyPolyIdealDef_42 Λ) *ᵥ mvpolyPolyProdDef k c)
        m).coeff t := by
  rw [coeff_prop_of_mvpoly_poly_lem_16]
  rfl

theorem coeff_eq_zero_of_mvpoly_poly_lem_30 {p : MvPolynomial σ ℤ} {g k : ℕ} (hp : p.totalDegree ≤ g) {s : σ →₀
    ℕ}
    (hs : s ∈ IsPolynomialRingsIffPred2 σ k) {t : σ →₀ ℕ} (ht : t ∉ IsPolynomialRingsIffPred2 σ (k + g)) : (p * monomial s
        1).coeff t = 0 := by
  rw [coeff_mul_monomial']
  split_ifs with hst
  · rw [mul_one]
    by_contra h
    apply ht
    rw [card_iff_lem_2]
    intro i
    have h1 := card_iff_lem_2.mp (polynomial_rings_mem_of_mvpoly_poly_lem_168 hp (mem_support_iff.mpr h)) i
    have h2 := card_iff_lem_2.mp hs i
    have h3 := Finsupp.le_def.1 hst i
    rw [Finsupp.tsub_apply] at h1
    omega
  · rfl

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_268 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] {A : Matrix μ ι (MvPolynomial
    σ ℤ)}
    {g k : ℕ} (hA : ∀ m i, (A m i).totalDegree ≤ g) {c : ι × IsPolynomialRingsIffPred2 σ k → Λ}
    (hc : (matrixMvpolyPolyDef A k (k + g)).map (Int.cast : ℤ → Λ) *ᵥ c = 0) : A.map (mvpolyPolyIdealDef_42 Λ) *ᵥ mvpolyPolyProdDef k
        c = 0 := by
  funext m
  refine MvPolynomial.ext _ _ fun t => ?_
  rw [Pi.zero_apply]
  by_cases ht : t ∈ IsPolynomialRingsIffPred2 σ (k + g)
  · have := congrFun hc (m, ⟨t, ht⟩)
    rw [coeff_eq_of_mvpoly_poly_lem_398] at this
    simpa using this
  · rw [coeff_prop_of_mvpoly_poly_lem_16, Finset.sum_eq_zero fun q _ => by
      rw [coeff_eq_zero_of_mvpoly_poly_lem_30 (hA m q.1) q.2.2 ht, Int.cast_zero, zero_mul]]
    simp

omit [Fintype σ] [DecidableEq σ] in
theorem mvpoly_poly_matrix_eq_zero_lem (p : MvPolynomial σ ℤ) : mvpolyPolyIdealDef_42 ℤ p = p := by
  simp [mvpolyPolyIdealDef_42, MvPolynomial.map_id]

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_254 {μ ι : Type} [Fintype ι] {A : Matrix μ ι (MvPolynomial σ ℤ)} {g k
    : ℕ}
    (hA : ∀ m i, (A m i).totalDegree ≤ g) {c : ι × IsPolynomialRingsIffPred2 σ k → ℤ} (hc : matrixMvpolyPolyDef A k (k +
        g) *ᵥ c = 0) :
    A *ᵥ mvpolyPolyProdDef k c = 0 := by
  have hT : (matrixMvpolyPolyDef A k (k + g)).map (Int.cast : ℤ → ℤ) = matrixMvpolyPolyDef A k (k + g) :=
    Matrix.ext fun _ _ => Int.cast_id
  have h := polynomial_rings_eq_zero_of_mvpoly_poly_lem_268 (Λ := ℤ) hA (c := c) (by rw [hT]; exact hc)
  have hA' : A.map (mvpolyPolyIdealDef_42 ℤ) = A := Matrix.ext fun m i => mvpoly_poly_matrix_eq_zero_lem (A m i)
  rwa [hA'] at h

theorem polynomial_rings_eq_zero_of_mvpoly_poly_lem_110 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] {A : Matrix μ ι
    (MvPolynomial σ ℤ)}
    {k : ℕ} {x : ι → MvPolynomial σ Λ} (hx : ∀ i, (x i).totalDegree ≤ k) (hAx : A.map (mvpolyPolyIdealDef_42 Λ) *ᵥ
        x = 0)
    (k' : ℕ) : (matrixMvpolyPolyDef A k k').map (Int.cast : ℤ → Λ) *ᵥ mvpolyPolyDef_92 k x = 0 := by
  funext p
  obtain ⟨m, t⟩ := p
  rw [coeff_eq_of_mvpoly_poly_lem_398, polynomial_rings_eq_of_mvpoly_poly_lem_216 hx, hAx]
  simp

omit [Fintype σ] [DecidableEq σ] in
theorem coeff_le_of_mvpoly_poly_lem_60 {g : ℕ} {p : MvPolynomial σ ℤ} (hp : Bounded2 g p) (u : σ →₀ ℕ) :
    (p.coeff u).natAbs ≤ 2 ^ g := by
  by_cases hu : u ∈ p.support
  · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun a _ => Nat.zero_le _)
      hu).trans hp.2
  · rw [notMem_support_iff.mp hu]; simp

theorem abs_le_of_mvpoly_poly_lem_10 {μ ι : Type} {A : Matrix μ ι (MvPolynomial σ ℤ)} {g k k' : ℕ}
    (hA : ∀ m i, Bounded2 g (A m i)) (p : μ × IsPolynomialRingsIffPred2 σ k') (q : ι × IsPolynomialRingsIffPred2 σ k) :
    |matrixMvpolyPolyDef A k k' p q| ≤ 2 ^ g := by
  simp only [matrixMvpolyPolyDef, coeff_mul_monomial']
  split_ifs
  · rw [mul_one, Int.abs_eq_natAbs]
    exact_mod_cast coeff_le_of_mvpoly_poly_lem_60 (hA _ _) _
  · simp

theorem card_prop_lem_24 {ι : Type} {k K : ℕ} (c : ι × IsPolynomialRingsIffPred2 σ k → ℤ) (hc : ∀ q, (c q).natAbs ≤
    2 ^ K) (i : ι) :
    Bounded2 (K + Fintype.card σ * k + (k + 1) ^ Fintype.card σ) (mvpolyPolyProdDef k c i) := by
  have h_step_hyp_18768 : ∀ s : IsPolynomialRingsIffPred2 σ k, Bounded2 (K + Fintype.card σ * k) (monomial (s : σ →₀ ℕ) (c (i,
      s))) := by
    intro s
    rw [monomial_eq, Finsupp.prod]
    have hC : Bounded2 K (C (c (i, s)) : MvPolynomial σ ℤ) := (combinatorics_graph_eq_lem_6106 σ σ K K 0 0).2.2.2.1 _
        (hc _)
    have hX : ∀ j ∈ (s : σ →₀ ℕ).support, Bounded2 k ((X j : MvPolynomial σ ℤ) ^ (s : σ →₀ ℕ) j) :=
        by
      intro j _
      have h1 := (combinatorics_graph_eq_lem_6106 σ σ 1 1 (X j) 0).2.2.2.2.2.2.2.1 ((combinatorics_graph_eq_lem_6106 σ σ 1 1 0 0).2.2.1 j)
        ((s : σ →₀ ℕ) j)
      rw [mul_one] at h1
      exact (combinatorics_graph_eq_lem_6106 σ σ _ _ _ 0).1 (card_iff_lem_2.mp s.2 j) h1
    have hP := ((combinatorics_graph_eq_lem_6106 σ σ k k 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (s : σ →₀ ℕ).support
      (fun j => (X j : MvPolynomial σ ℤ) ^ (s : σ →₀ ℕ) j) hX).2
    have hP' : Bounded2 (Fintype.card σ * k) (∏ j ∈ (s : σ →₀ ℕ).support, (X j : MvPolynomial σ ℤ) ^
        (s : σ →₀ ℕ) j) :=
      (combinatorics_graph_eq_lem_6106 σ σ _ _ _ 0).1 (Nat.mul_le_mul_right k (Finset.card_le_univ _)) hP
    exact (combinatorics_graph_eq_lem_6106 σ σ K _ _ _).2.2.2.2.2.2.1 hC hP'
  have hsum := ((combinatorics_graph_eq_lem_6106 σ (IsPolynomialRingsIffPred2 σ k) (K + Fintype.card σ * k) 0 0
      0).2.2.2.2.2.2.2.2.2.2.2.2.1
    Finset.univ (fun s : IsPolynomialRingsIffPred2 σ k => monomial (s : σ →₀ ℕ) (c (i, s))) fun s _ => h_step_hyp_18768 s).1
  rw [Finset.card_univ, Fintype.card_coe, mvpoly_poly_card_le_lem_18] at hsum
  exact hsum

end Arithmetic2.ArtinGaloisNs1256.PolynomialRingsNs80
