module
public import Proofs.MvPolynomial.MvpolyMatrixDet82
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876.AuxNs310
open MvPolynomial aux_sym_5167.V.aux_sym_7037 Matrix

variable {σ : Type} [Fintype σ] [DecidableEq σ]

def finsetFinsuppDef (σ : Type) [Fintype σ] [DecidableEq σ] (k : ℕ) : Finset (σ →₀ ℕ) :=
  (Fintype.piFinset fun _ : σ => Finset.range (k + 1)).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem aux_iff_lem_180 {k : ℕ} {s : σ →₀ ℕ} : s ∈ finsetFinsuppDef σ k ↔ ∀ i, s i ≤ k := by
  rw [finsetFinsuppDef, Finset.mem_map_equiv]
  simp [Fintype.mem_piFinset]

theorem card_eq_lem_48 (k : ℕ) : (finsetFinsuppDef σ k).card = (k + 1) ^ Fintype.card σ := by
  simp [finsetFinsuppDef]

theorem mem_of_mvpoly_lem_73 {R : Type} [CommSemiring R] {p : MvPolynomial σ R} {k : ℕ}
    (hp : p.totalDegree ≤ k) {s : σ →₀ ℕ} (hs : s ∈ p.support) : s ∈ finsetFinsuppDef σ k :=
  aux_iff_lem_180.mpr fun i => ((monomial_le_degreeOf i hs).trans (degreeOf_le_totalDegree p
      i)).trans hp

def auxDef_48 {μ ι : Type} (A : Matrix μ ι (MvPolynomial σ ℤ)) (k k' : ℕ) :
    Matrix (μ × finsetFinsuppDef σ k') (ι × finsetFinsuppDef σ k) ℤ :=
  fun p q => (A p.1 q.1 * monomial (q.2 : σ →₀ ℕ) 1).coeff p.2

def aux_sym_131 {Λ ι : Type} [CommRing Λ] (k : ℕ) (c : ι × finsetFinsuppDef σ k → Λ) : ι → MvPolynomial σ Λ :=
  fun i => ∑ s : finsetFinsuppDef σ k, monomial (s : σ →₀ ℕ) (c (i, s))

def coeffDef_3 {Λ ι : Type} [CommRing Λ] (k : ℕ) (x : ι → MvPolynomial σ Λ) : ι × finsetFinsuppDef σ k → Λ
    :=
  fun p => (x p.1).coeff p.2

theorem eq_of_mvpoly_lem_51 {Λ ι : Type} [CommRing Λ] {k : ℕ} {x : ι → MvPolynomial σ Λ}
    (hx : ∀ i, (x i).totalDegree ≤ k) : aux_sym_131 k (coeffDef_3 k x) = x := by
  funext i
  calc aux_sym_131 k (coeffDef_3 k x) i = ∑ s ∈ finsetFinsuppDef σ k, monomial s ((x i).coeff s) :=
        Finset.sum_coe_sort (finsetFinsuppDef σ k) fun s => monomial s ((x i).coeff s)
    _ = ∑ s ∈ (x i).support, monomial s ((x i).coeff s) :=
        (Finset.sum_subset (fun s hs => mem_of_mvpoly_lem_73 (hx i) hs)
          fun s _ hs => by rw [notMem_support_iff.mp hs, monomial_zero]).symm
    _ = x i := (as_sum (x i)).symm

theorem mvpoly_sum_eq_lem_16 {Λ ι κ : Type} [CommRing Λ] [Fintype κ] (k : ℕ) (a : κ → Λ)
    (w : κ → ι × finsetFinsuppDef σ k → Λ) :
    aux_sym_131 k (∑ j, a j • w j) = ∑ j, (C (a j) : MvPolynomial σ Λ) • aux_sym_131 k (w j) := by
  funext i
  simp only [aux_sym_131, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, Finset.mul_sum,
      C_mul_monomial]
  exact Finset.sum_comm

theorem aux_eq_lem_749 {Λ ι : Type} [CommRing Λ] (k : ℕ) (c : ι × finsetFinsuppDef σ k → ℤ) (i : ι) :
    aux_sym_1546 Λ (aux_sym_131 k c i) = aux_sym_131 k (fun q => (c q : Λ)) i := by
  simp [aux_sym_131, aux_sym_1546, map_monomial]

theorem coeff_sum_of_mvpoly_lem {Λ μ ι : Type} [CommRing Λ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ
    ℤ))
    (k : ℕ) (c : ι × finsetFinsuppDef σ k → Λ) (m : μ) (t : σ →₀ ℕ) :
    ((A.map (aux_sym_1546 Λ) *ᵥ aux_sym_131 k c) m).coeff t =
      ∑ q : ι × finsetFinsuppDef σ k, ((A m q.1 * monomial (q.2 : σ →₀ ℕ) 1).coeff t : Λ) * c q := by
  simp only [mulVec, dotProduct, Matrix.map_apply, aux_sym_131, Finset.mul_sum, coeff_sum,
      Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun s _ => ?_
  rw [coeff_mul_monomial', coeff_mul_monomial']
  split_ifs <;> simp [aux_sym_1546, coeff_map]

theorem coeff_eq_of_mvpoly_matrix_lem_2 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] (A : Matrix μ ι (MvPolynomial σ
    ℤ))
    (k k' : ℕ) (c : ι × finsetFinsuppDef σ k → Λ) (m : μ) (t : finsetFinsuppDef σ k') :
    ((auxDef_48 A k k').map (Int.cast : ℤ → Λ) *ᵥ c) (m, t) = ((A.map (aux_sym_1546 Λ) *ᵥ aux_sym_131 k c)
        m).coeff t := by
  rw [coeff_sum_of_mvpoly_lem]
  rfl

theorem coeff_eq_zero_of_mvpoly_lem_11 {p : MvPolynomial σ ℤ} {g k : ℕ} (hp : p.totalDegree ≤ g) {s : σ →₀
    ℕ}
    (hs : s ∈ finsetFinsuppDef σ k) {t : σ →₀ ℕ} (ht : t ∉ finsetFinsuppDef σ (k + g)) : (p * monomial s
        1).coeff t = 0 := by
  rw [coeff_mul_monomial']
  split_ifs with hst
  · rw [mul_one]
    by_contra h
    apply ht
    rw [aux_iff_lem_180]
    intro i
    have h1 := aux_iff_lem_180.mp (mem_of_mvpoly_lem_73 hp (mem_support_iff.mpr h)) i
    have h2 := aux_iff_lem_180.mp hs i
    have h3 := Finsupp.le_def.1 hst i
    rw [Finsupp.tsub_apply] at h1
    omega
  · rfl

theorem eq_zero_of_mvpoly_matrix_lem_10 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] {A : Matrix μ ι (MvPolynomial
    σ ℤ)}
    {g k : ℕ} (hA : ∀ m i, (A m i).totalDegree ≤ g) {c : ι × finsetFinsuppDef σ k → Λ}
    (hc : (auxDef_48 A k (k + g)).map (Int.cast : ℤ → Λ) *ᵥ c = 0) : A.map (aux_sym_1546 Λ) *ᵥ aux_sym_131 k
        c = 0 := by
  funext m
  refine MvPolynomial.ext _ _ fun t => ?_
  rw [Pi.zero_apply]
  by_cases ht : t ∈ finsetFinsuppDef σ (k + g)
  · have := congrFun hc (m, ⟨t, ht⟩)
    rw [coeff_eq_of_mvpoly_matrix_lem_2] at this
    simpa using this
  · rw [coeff_sum_of_mvpoly_lem, Finset.sum_eq_zero fun q _ => by
      rw [coeff_eq_zero_of_mvpoly_lem_11 (hA m q.1) q.2.2 ht, Int.cast_zero, zero_mul]]
    simp

omit [Fintype σ] [DecidableEq σ] in
theorem eq_of_mvpoly_lem_24 (p : MvPolynomial σ ℤ) : aux_sym_1546 ℤ p = p := by
  simp [aux_sym_1546, MvPolynomial.map_id]

theorem eq_zero_of_mvpoly_matrix_lem_8 {μ ι : Type} [Fintype ι] {A : Matrix μ ι (MvPolynomial σ ℤ)} {g k
    : ℕ}
    (hA : ∀ m i, (A m i).totalDegree ≤ g) {c : ι × finsetFinsuppDef σ k → ℤ} (hc : auxDef_48 A k (k +
        g) *ᵥ c = 0) :
    A *ᵥ aux_sym_131 k c = 0 := by
  have hT : (auxDef_48 A k (k + g)).map (Int.cast : ℤ → ℤ) = auxDef_48 A k (k + g) :=
    Matrix.ext fun _ _ => Int.cast_id
  have h := eq_zero_of_mvpoly_matrix_lem_10 (Λ := ℤ) hA (c := c) (by rw [hT]; exact hc)
  have hA' : A.map (aux_sym_1546 ℤ) = A := Matrix.ext fun m i => eq_of_mvpoly_lem_24 (A m i)
  rwa [hA'] at h

theorem eq_zero_of_mvpoly_matrix_lem_5 {Λ μ ι : Type} [CommRing Λ] [Fintype ι] {A : Matrix μ ι
    (MvPolynomial σ ℤ)}
    {k : ℕ} {x : ι → MvPolynomial σ Λ} (hx : ∀ i, (x i).totalDegree ≤ k) (hAx : A.map (aux_sym_1546 Λ) *ᵥ
        x = 0)
    (k' : ℕ) : (auxDef_48 A k k').map (Int.cast : ℤ → Λ) *ᵥ coeffDef_3 k x = 0 := by
  funext p
  obtain ⟨m, t⟩ := p
  rw [coeff_eq_of_mvpoly_matrix_lem_2, eq_of_mvpoly_lem_51 hx, hAx]
  simp

omit [Fintype σ] [DecidableEq σ] in
theorem coeff_le_of_mvpoly_lem_32 {g : ℕ} {p : MvPolynomial σ ℤ} (hp : aux_sym_388 g p) (u : σ →₀ ℕ) :
    (p.coeff u).natAbs ≤ 2 ^ g := by
  by_cases hu : u ∈ p.support
  · exact (Finset.single_le_sum (f := fun a => (p.coeff a).natAbs) (fun a _ => Nat.zero_le _)
      hu).trans hp.2
  · rw [notMem_support_iff.mp hu]; simp

theorem le_of_mvpoly_matrix_lem {μ ι : Type} {A : Matrix μ ι (MvPolynomial σ ℤ)} {g k k' : ℕ}
    (hA : ∀ m i, aux_sym_388 g (A m i)) (p : μ × finsetFinsuppDef σ k') (q : ι × finsetFinsuppDef σ k) :
    |auxDef_48 A k k' p q| ≤ 2 ^ g := by
  simp only [auxDef_48, coeff_mul_monomial']
  split_ifs
  · rw [mul_one, Int.abs_eq_natAbs]
    exact_mod_cast coeff_le_of_mvpoly_lem_32 (hA _ _) _
  · simp

theorem card_lem_49 {ι : Type} {k K : ℕ} (c : ι × finsetFinsuppDef σ k → ℤ) (hc : ∀ q, (c q).natAbs ≤
    2 ^ K) (i : ι) :
    aux_sym_388 (K + Fintype.card σ * k + (k + 1) ^ Fintype.card σ) (aux_sym_131 k c i) := by
  have h_step_16576 : ∀ s : finsetFinsuppDef σ k, aux_sym_388 (K + Fintype.card σ * k) (monomial (s : σ →₀ ℕ) (c (i,
      s))) := by
    intro s
    rw [monomial_eq, Finsupp.prod]
    have hC : aux_sym_388 K (C (c (i, s)) : MvPolynomial σ ℤ) := (aux_lem_31905 σ σ K K 0 0).2.2.2.1 _
        (hc _)
    have hX : ∀ j ∈ (s : σ →₀ ℕ).support, aux_sym_388 k ((X j : MvPolynomial σ ℤ) ^ (s : σ →₀ ℕ) j) :=
        by
      intro j _
      have h1 := (aux_lem_31905 σ σ 1 1 (X j) 0).2.2.2.2.2.2.2.1 ((aux_lem_31905 σ σ 1 1 0 0).2.2.1 j)
        ((s : σ →₀ ℕ) j)
      rw [mul_one] at h1
      exact (aux_lem_31905 σ σ _ _ _ 0).1 (aux_iff_lem_180.mp s.2 j) h1
    have hP := ((aux_lem_31905 σ σ k k 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 (s : σ →₀ ℕ).support
      (fun j => (X j : MvPolynomial σ ℤ) ^ (s : σ →₀ ℕ) j) hX).2
    have hP' : aux_sym_388 (Fintype.card σ * k) (∏ j ∈ (s : σ →₀ ℕ).support, (X j : MvPolynomial σ ℤ) ^
        (s : σ →₀ ℕ) j) :=
      (aux_lem_31905 σ σ _ _ _ 0).1 (Nat.mul_le_mul_right k (Finset.card_le_univ _)) hP
    exact (aux_lem_31905 σ σ K _ _ _).2.2.2.2.2.2.1 hC hP'
  have hsum := ((aux_lem_31905 σ (finsetFinsuppDef σ k) (K + Fintype.card σ * k) 0 0
      0).2.2.2.2.2.2.2.2.2.2.2.2.1
    Finset.univ (fun s : finsetFinsuppDef σ k => monomial (s : σ →₀ ℕ) (c (i, s))) fun s _ => h_step_16576 s).1
  rw [Finset.card_univ, Fintype.card_coe, card_eq_lem_48] at hsum
  exact hsum

end aux_sym_5167.AuxNs2876.AuxNs310
