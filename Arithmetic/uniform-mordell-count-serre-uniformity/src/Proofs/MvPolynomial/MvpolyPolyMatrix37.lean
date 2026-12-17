module
public import Proofs.MvPolynomial.MvpolyPolyMatrix67
import Proofs.MvPolynomial.MvpolyFinsetCoeffLe2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

namespace AuxNs3550

def aux_decl_775 {R : Type} [Ring R] (q : Polynomial R) : Matrix (Fin q.natDegree) (Fin q.natDegree) R :=
  fun i k => if (i : ℕ) + 1 = k then 1 else if (i : ℕ) + 1 = q.natDegree then -q.coeff k else 0

theorem aux_lem_1462 {R K : Type} [CommRing R] [Field K] (φ : R →+* K) (q : Polynomial R) (hq : q.Monic)
    (α : K) (hα : q.eval₂ φ α = 0) (i : Fin q.natDegree) :
    ∑ k : Fin q.natDegree, φ (aux_decl_775 q i k) * α ^ (k : ℕ) = α ^ ((i : ℕ) + 1) := by
  by_cases hd : (i : ℕ) + 1 = q.natDegree
  · have hk : ∀ k : Fin q.natDegree, φ (aux_decl_775 q i k) * α ^ (k : ℕ) = -(φ (q.coeff k) * α ^ (k : ℕ)) := by
      intro k
      have aux_sym_8036 : (i : ℕ) + 1 ≠ k := by omega
      simp only [aux_decl_775, aux_sym_8036, eq_true hd, ↓reduceIte, map_neg, neg_mul]
    rw [Finset.sum_congr rfl fun k _ => hk k, Finset.sum_neg_distrib,
      Fin.sum_univ_eq_sum_range (fun k => φ (q.coeff k) * α ^ k)]
    rw [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, Polynomial.Monic.coeff_natDegree hq, map_one,
      one_mul] at hα
    rw [hd]
    linear_combination -hα
  · have hlt : (i : ℕ) + 1 < q.natDegree := by omega
    rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, hlt⟩]
    · simp [aux_decl_775]
    · intro k _ hk
      have aux_sym_8036 : (i : ℕ) + 1 ≠ k := fun h => hk (Fin.ext h.symm)
      simp [aux_decl_775, aux_sym_8036, hd]
    · simp

theorem eval_eq_zero_of_matrix_lem {K ι : Type} [Field K] [Fintype ι] [DecidableEq ι] (M : Matrix ι ι K) (u : ι → K)
    (hu : u ≠ 0) (μ : K) (hM : M.mulVec u = μ • u) : M.charpoly.eval μ = 0 := by
  rw [Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨u, hu, ?_⟩
  rw [Matrix.sub_mulVec, hM]
  funext x
  simp [Matrix.scalar_apply]

theorem aux_lem_33424 {σ : Type} {g : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g Q) :
    aux_sym_388 (g + 1) (P + Q) := by
  refine ⟨(totalDegree_add P Q).trans (max_le (hP.1.trans (Nat.le_succ g)) (hQ.1.trans (Nat.le_succ g))), ?_⟩
  have h := aux_sym_5167.aux_sym_10678.AuxNs6472.le_of_mvpoly_lem_32 P Q
  have h' : aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 P + aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 Q ≤ 2 ^ (g + 1) := by
    have := Nat.add_le_add hP.2 hQ.2
    rw [pow_succ]
    unfold aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18
    omega
  exact h.trans h'

theorem aux_lem_8754 {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P) (hQ : aux_sym_388 g' Q) :
    aux_sym_388 (g + g') (P * Q) := by
  refine ⟨(totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), ?_⟩
  refine (aux_sym_5167.aux_sym_10678.AuxNs6472.le_of_mvpoly_lem_131 P Q).trans ?_
  rw [pow_add]
  exact Nat.mul_le_mul hP.2 hQ.2

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) :
    aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem mvpoly_lem_83 {σ : Type} (g : ℕ) : aux_sym_388 g (0 : MvPolynomial σ ℤ) := by
  simp [aux_sym_388]

theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

theorem of_mvpoly_poly_lem_80 {σ : Type} {n : ℕ} (q : Polynomial (MvPolynomial σ ℤ)) (hq : ∀ k, aux_sym_388 n (q.coeff k))
    (i k : Fin q.natDegree) : aux_sym_388 n (aux_decl_775 q i k) := by
  unfold aux_decl_775
  split_ifs
  · exact aux_sym_413 n
  · refine ⟨by rw [totalDegree_neg]; exact (hq k).1, ?_⟩
    have h := aux_sym_5167.aux_sym_10678.AuxNs6472.eq_of_mvpoly_lem_133 (q.coeff k)
    unfold aux_sym_5167.aux_sym_10678.AuxNs6472.mvpolyCoeffSumDef_18 at h
    rw [h]
    exact (hq k).2
  · exact mvpoly_lem_83 n

def matrixDef_30 {R ι κ : Type} [Semiring R] [DecidableEq ι] [DecidableEq κ] (A : Matrix ι ι R) (B : Matrix κ κ R) :
    Matrix (ι × κ) (ι × κ) R :=
  fun p q => (if p.2 = q.2 then A p.1 q.1 else 0) + if p.1 = q.1 then B p.2 q.2 else 0

def matrixDef_194 {R ι κ : Type} [Semiring R] (A : Matrix ι ι R) (B : Matrix κ κ R) : Matrix (ι × κ) (ι × κ) R :=
  fun p q => A p.1 q.1 * B p.2 q.2

theorem matrix_eq_of_ring_hom_sum_lem {R K ι κ : Type} [CommRing R] [Field K] [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] (φ : R →+* K) (A : Matrix ι ι R) (B : Matrix κ κ R) (a : ι → K) (b : κ → K) (l m : K)
    (hA : ∀ i, ∑ k, φ (A i k) * a k = l * a i) (hB : ∀ j, ∑ k, φ (B j k) * b k = m * b j) :
    ((matrixDef_30 A B).map φ).mulVec (fun p => a p.1 * b p.2) = (l + m) • fun p => a p.1 * b p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, matrixDef_30, Fintype.sum_prod_type, map_add, add_mul,
    Finset.sum_add_distrib, apply_ite φ, map_zero, ite_mul, zero_mul, Pi.smul_apply, smul_eq_mul]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have e₁ : ∑ x, φ (A p.1 x) * (a x * b p.2) = (∑ x, φ (A p.1 x) * a x) * b p.2 := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => by ring
  have e₂ : ∑ x, φ (B p.2 x) * (a p.1 * b x) = a p.1 * ∑ x, φ (B p.2 x) * b x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [e₁, e₂, hA, hB]
  ring

theorem matrix_eq_of_ring_hom_sum_lem_2 {R K ι κ : Type} [CommRing R] [Field K] [Fintype ι] [Fintype κ] (φ : R →+* K)
    (A : Matrix ι ι R) (B : Matrix κ κ R) (a : ι → K) (b : κ → K) (l m : K)
    (hA : ∀ i, ∑ k, φ (A i k) * a k = l * a i) (hB : ∀ j, ∑ k, φ (B j k) * b k = m * b j) :
    ((matrixDef_194 A B).map φ).mulVec (fun p => a p.1 * b p.2) = (l * m) • fun p => a p.1 * b p.2 := by
  funext p
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, matrixDef_194, Fintype.sum_prod_type, map_mul,
    Pi.smul_apply, smul_eq_mul]
  have e : ∑ x : ι, ∑ y : κ, φ (A p.1 x) * φ (B p.2 y) * (a x * b y) =
      (∑ x : ι, φ (A p.1 x) * a x) * ∑ y : κ, φ (B p.2 y) * b y := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  rw [e, hA, hB]
  ring

end AuxNs3550

theorem aux_lem_16710 : AuxNs3550 := by
  intro τ K _ y n V W α β hV hW hVn h_step_2295 hα hβ
  classical
  have hpos : ∀ q : Polynomial (MvPolynomial τ ℤ), q.Monic → ∀ x : K, q.eval₂ (aeval y).toRingHom x = 0 →
      0 < q.natDegree := by
    intro q hq x hx
    refine Nat.pos_of_ne_zero fun h0 => ?_
    simp [Polynomial.eq_one_of_monic_natDegree_zero hq h0] at hx
  have hd₁ := hpos V hV α hα
  have hd₂ := hpos W hW β hβ
  have hn : 1 ≤ n := hd₁.trans_le hVn.1
  have hu : (fun p : Fin V.natDegree × Fin W.natDegree => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) ≠ 0 := by
    intro h
    have := congrFun h (⟨0, hd₁⟩, ⟨0, hd₂⟩)
    simp at this
  have h₁ : ∀ i, ∑ k, (aeval y).toRingHom (AuxNs3550.aux_decl_775 V i k) * α ^ (k : ℕ) = α * α ^ (i : ℕ) :=
    fun i => by rw [AuxNs3550.aux_lem_1462 _ V hV α hα i, pow_succ']
  have h₂ : ∀ j, ∑ k, (aeval y).toRingHom (AuxNs3550.aux_decl_775 W j k) * β ^ (k : ℕ) = β * β ^ (j : ℕ) :=
    fun j => by rw [AuxNs3550.aux_lem_1462 _ W hW β hβ j, pow_succ']
  have aux_sym_5102 : ∀ (M : Matrix (Fin V.natDegree × Fin W.natDegree) (Fin V.natDegree × Fin W.natDegree)
      (MvPolynomial τ ℤ)) (μ : K),
      (M.map (aeval y).toRingHom).mulVec (fun p => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) =
        μ • (fun p => α ^ (p.1 : ℕ) * β ^ (p.2 : ℕ)) →
      (Matrix.reindex finProdFinEquiv finProdFinEquiv M).charpoly.eval₂ (aeval y).toRingHom μ = 0 := by
    intro M μ hM
    rw [Matrix.charpoly_reindex, ← Polynomial.eval_map, ← Matrix.charpoly_map]
    exact AuxNs3550.eval_eq_zero_of_matrix_lem _ _ hu μ hM
  have hC₁ := AuxNs3550.of_mvpoly_poly_lem_80 V hVn.2
  have hC₂ := AuxNs3550.of_mvpoly_poly_lem_80 W h_step_2295.2
  have hz := AuxNs3550.mvpoly_lem_83 (σ := τ) n
  refine ⟨V.natDegree * W.natDegree,
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (AuxNs3550.matrixDef_30 (AuxNs3550.aux_decl_775 V) (AuxNs3550.aux_decl_775 W)),
    Matrix.reindex finProdFinEquiv finProdFinEquiv
      (AuxNs3550.matrixDef_194 (AuxNs3550.aux_decl_775 V) (AuxNs3550.aux_decl_775 W)),
    ?_, fun i j => ⟨?_, ?_⟩,
    aux_sym_5102 _ _ (AuxNs3550.matrix_eq_of_ring_hom_sum_lem _ _ _ _ _ α β h₁ h₂),
    aux_sym_5102 _ _ (AuxNs3550.matrix_eq_of_ring_hom_sum_lem_2 _ _ _ _ _ α β h₁ h₂)⟩
  · rw [pow_two]
    exact Nat.mul_le_mul hVn.1 h_step_2295.1
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, AuxNs3550.matrixDef_30]
    refine AuxNs3550.aux_sym_6714 (g := n + 1) (by omega) (AuxNs3550.aux_lem_33424 ?_ ?_)
    · split_ifs
      · exact hC₁ _ _
      · exact hz
    · split_ifs
      · exact hC₂ _ _
      · exact hz
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, AuxNs3550.matrixDef_194]
    rw [two_mul]
    exact AuxNs3550.aux_lem_8754 (hC₁ _ _) (hC₂ _ _)

end aux_sym_5167.V.aux_sym_7037.AuxNs32
