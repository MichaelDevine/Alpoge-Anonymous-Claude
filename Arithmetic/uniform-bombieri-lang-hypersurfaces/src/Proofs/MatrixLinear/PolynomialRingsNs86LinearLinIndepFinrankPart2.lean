module
public import Proofs.MatrixLinear.PolynomialRingsNs86MatrixLinear144Part2
public import Proofs.CombinatoricsGraph.EffectiveFormMvpolyPolySuppPart3

@[expose] public section

noncomputable section
namespace MatrixLinearNs360.PolynomialRingsNs86
open MvPolynomial MatrixLinearNs360.EffectiveForm
open Fintype (card)

namespace MatrixLinearLinearNs2

section Linear
variable {K m n : Type} [Field K] [Fintype m] [Fintype n]

theorem lin_indep_prop_of_finrank_submodule_lem_2 {V : Type} [AddCommGroup V] [Module K V] (v : n → V) {k : ℕ}
    (hk : k ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ s : Fin k → n, LinearIndependent K (v ∘ s) := by
  obtain ⟨κ', a, ha, mvpoly_poly_submodule_exists_lem_6, hli⟩ := exists_linearIndependent' K v
  have : Finite κ' := Finite.of_injective a ha
  have : Fintype κ' := Fintype.ofFinite κ'
  rw [← mvpoly_poly_submodule_exists_lem_6, finrank_span_eq_card hli] at hk
  let e : Fin k ↪ κ' := (Fin.castLEEmb hk).trans (Fintype.equivFin κ').symm.toEmbedding
  exact ⟨a ∘ e, hli.comp e e.injective⟩

omit [Fintype m] in
theorem matrix_linear_le_of_matrix_det_lem_26 (A : Matrix m n K) {k : ℕ} (r : Fin k → m) (s : Fin k → n)
    (h : (A.submatrix r s).det ≠ 0) : k ≤ A.rank := by
  have := A.rank_submatrix_le r s
  rwa [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at this

theorem det_exists_of_matrix_lem_4 (A : Matrix m n K) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ (r : Fin k → m) (s : Fin k → n), (A.submatrix r s).det ≠ 0 := by
  rw [A.rank_eq_finrank_span_cols] at hk
  obtain ⟨s, hs⟩ := lin_indep_prop_of_finrank_submodule_lem_2 A.col hk
  have hB : (A.submatrix id s).rank = k := by
    rw [← Matrix.rank_transpose]
    have : LinearIndependent K (Matrix.transpose (A.submatrix id s)).row := hs
    rw [this.rank_matrix, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_row] at hB
  obtain ⟨r, hr⟩ := lin_indep_prop_of_finrank_submodule_lem_2 (A.submatrix id s).row hB.ge
  refine ⟨r, s, ?_⟩
  have : LinearIndependent K (A.submatrix r s).row := hr
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp this)).ne_zero

def wittSubspaceDef_318 {R : Type} {p q : Type} (A : Matrix p q R) (e : p → R) : Matrix p (Option q) R :=
  Matrix.of fun i o => o.elim (e i) (A i)

omit [Fintype m] [Fintype n] in
theorem submodule_eq_of_matrix_lem_14 (A : Matrix m n K) (e : m → K) :
    Submodule.span K (Set.range (wittSubspaceDef_318 A e).col) = Submodule.span K (insert e (Set.range A.col)) := by
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Option.exists]
  exact or_congr eq_comm Iff.rfl

theorem submodule_iff_of_matrix_lem (A : Matrix m n K) (e : m → K) :
    e ∈ Submodule.span K (Set.range A.col) ↔ (wittSubspaceDef_318 A e).rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols A, Matrix.rank_eq_finrank_span_cols (wittSubspaceDef_318 A e), submodule_eq_of_matrix_lem_14]
  constructor
  · intro h
    rw [Submodule.span_insert_eq_span h]
  · intro h
    by_contra he
    have hlt : Submodule.span K (Set.range A.col) < Submodule.span K (insert e (Set.range A.col)) := by
      refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) fun heq => he ?_
      rw [heq]
      exact Submodule.subset_span (Set.mem_insert _ _)
    exact absurd h (not_le.mpr (Submodule.finrank_lt_finrank_of_lt hlt))

end Linear

section FinrankStruct144
variable {γ : Type}

theorem witt_subspace_prop_of_mvpoly_poly_lem_190 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded2 g P) : Bounded2 g' P :=
  (combinatorics_graph_eq_lem_6106 σ σ g g' P P).1 h hP

theorem det_prop_of_mvpoly_poly_lem_8 {g : ℕ} {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ)) (hA : ∀ i j, Bounded2 g (A i j))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) : Bounded2 (k * (g + k)) (A.submatrix r s).det := by
  have := (combinatorics_graph_eq_lem_6106 γ (Fin k) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (A.submatrix r s) fun i j => hA _ _
  simpa using this

theorem det_eq_of_mvpoly_poly_lem_12 {L : Type} [Field L] (c : γ → L) {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) :
    aeval c (A.submatrix r s).det = ((A.map (aeval c)).submatrix r s).det := by
  rw [Matrix.submatrix_map]
  exact AlgHom.map_det (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] L) _

theorem matrix_linear_eq_of_matrix_lem_860 {R S p q : Type} (f : R → S) (A : Matrix p q R) (e : p → R) :
    (wittSubspaceDef_318 A e).map f = wittSubspaceDef_318 (A.map f) fun i => f (e i) := by
  ext i o
  cases o <;> rfl

theorem mvpoly_poly_exists_lem_88 {m n : Type} [Fintype m] [Fintype n] (g : ℕ) {Ω : Type} [Field Ω]
    (A : Matrix m n (MvPolynomial γ ℤ)) (e : m → MvPolynomial γ ℤ) (hA : ∀ i j, Bounded2 g (A i j))
    (he : ∀ i, Bounded2 g (e i)) (c : γ → Ω) :
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), (∃ k ≤ card m + 1, Bounded2 (k * (g + k)) μ) ∧
      aeval c μ ≠ 0 ∧ (∀ r ∈ R, (∃ k ≤ card m + 1, Bounded2 (k * (g + k)) r) ∧ aeval c r = 0) ∧
      ∀ (L : Type) [Field L] (c' : γ → L), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        ((fun i => aeval c' (e i)) ∈ Submodule.span L (Set.range (A.map (aeval c')).col) ↔
          (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)) := by
  classical
  have h_step_hyp_12108 : ∀ i o, Bounded2 g (wittSubspaceDef_318 A e i o) := fun i o => by cases o <;> simp [wittSubspaceDef_318, he, hA]
  obtain ⟨j, hj⟩ : ∃ j, (A.map (aeval c)).rank = j := ⟨_, rfl⟩
  have hjm : j ≤ card m := hj ▸ Matrix.rank_le_card_height _
  by_cases core_arithmetic_prop_lem_2620 : (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)
  · have h_le_hyp_8994 := (submodule_iff_of_matrix_lem _ _).mp core_arithmetic_prop_lem_2620
    rw [hj] at h_le_hyp_8994
    obtain ⟨r, s, hrs⟩ := det_exists_of_matrix_lem_4 (A.map (aeval c)) hj.ge
    refine ⟨(A.submatrix r s).det, Finset.univ.image fun matrixLinearDef_666 : (Fin (j + 1) → m) × (Fin (j + 1) → Option n) =>
      ((wittSubspaceDef_318 A e).submatrix matrixLinearDef_666.1 matrixLinearDef_666.2).det, ⟨j, by omega, det_prop_of_mvpoly_poly_lem_8 A hA r s⟩,
      by rwa [det_eq_of_mvpoly_poly_lem_12], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, det_prop_of_mvpoly_poly_lem_8 _ h_step_hyp_12108 r' s'⟩, ?_⟩
      rw [det_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_matrix_lem_860]
      by_contra h
      have := matrix_linear_le_of_matrix_det_lem_26 _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [core_arithmetic_prop_lem_2620, iff_true]
      rw [submodule_iff_of_matrix_lem]
      rw [det_eq_of_mvpoly_poly_lem_12] at hμ
      have h1 := matrix_linear_le_of_matrix_det_lem_26 _ r s hμ
      have h2 : (wittSubspaceDef_318 (A.map (aeval c')) fun i => aeval c' (e i)).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := det_exists_of_matrix_lem_4 _ (not_lt.mp h)
        apply h'
        rw [← matrix_linear_eq_of_matrix_lem_860, ← det_eq_of_mvpoly_poly_lem_12]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega
  · have h_le_hyp_8994 : j + 1 ≤ (wittSubspaceDef_318 (A.map (aeval c)) fun i => aeval c (e i)).rank := by
      rw [submodule_iff_of_matrix_lem, hj] at core_arithmetic_prop_lem_2620
      omega
    obtain ⟨r, s, hrs⟩ := det_exists_of_matrix_lem_4 _ h_le_hyp_8994
    refine ⟨((wittSubspaceDef_318 A e).submatrix r s).det, Finset.univ.image fun matrixLinearDef_666 : (Fin (j + 1) → m) × (Fin (j + 1) → n) =>
      (A.submatrix matrixLinearDef_666.1 matrixLinearDef_666.2).det, ⟨j + 1, by omega, det_prop_of_mvpoly_poly_lem_8 _ h_step_hyp_12108 r s⟩,
      by rwa [det_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_matrix_lem_860], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, det_prop_of_mvpoly_poly_lem_8 _ hA r' s'⟩, ?_⟩
      rw [det_eq_of_mvpoly_poly_lem_12]
      by_contra h
      have := matrix_linear_le_of_matrix_det_lem_26 _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [core_arithmetic_prop_lem_2620, iff_false]
      rw [submodule_iff_of_matrix_lem]
      rw [det_eq_of_mvpoly_poly_lem_12, matrix_linear_eq_of_matrix_lem_860] at hμ
      have h1 := matrix_linear_le_of_matrix_det_lem_26 _ r s hμ
      have h2 : (A.map (aeval c')).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := det_exists_of_matrix_lem_4 _ (not_lt.mp h)
        apply h'
        rw [← det_eq_of_mvpoly_poly_lem_12]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega

end FinrankStruct144

section h_step_hyp_11092
variable {ι κ : Type} [Fintype ι]

def sumDef_510 {b : ℕ} (a : ι → Fin b) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => (a l : ℕ)

@[simp] theorem inj_eq_lem_104 {b : ℕ} (a : ι → Fin b) (l : ι) : sumDef_510 a l = a l := by
  simp [sumDef_510]

theorem inj_exists_lem_54 {b : ℕ} : Function.Injective (sumDef_510 : (ι → Fin b) → ι →₀ ℕ) := by
  intro a a' h
  funext l
  exact Fin.ext (by simpa using DFunLike.congr_fun h l)

theorem mvpoly_poly_matrix_eq_lem_50 {b : ℕ} (s : ι →₀ ℕ) (hs : ∀ l, s l < b) : ∃ a : ι → Fin b, sumDef_510 a = s :=
  ⟨fun l => ⟨s l, hs l⟩, by ext l; simp⟩

def matrixMvpolyPolyDef_10 {S : Type} [CommSemiring S] (N D : ℕ) (P : κ → MvPolynomial ι S) :
    Matrix (ι → Fin (D + 1)) (κ × (ι → Fin (N + 1))) S :=
  Matrix.of fun β ia => (monomial (sumDef_510 ia.2) 1 * P ia.1).coeff (sumDef_510 β)

def mvpolyPolyCoeffDef_2 (S : Type) [CommSemiring S] (D : ℕ) : (ι → Fin (D + 1)) → S :=
  fun β => (1 : MvPolynomial ι S).coeff (sumDef_510 β)

theorem matrix_linear_eq_of_mvpoly_poly_lem_42 {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (N D : ℕ)
    (P : κ → MvPolynomial ι S) : (matrixMvpolyPolyDef_10 N D P).map f = matrixMvpolyPolyDef_10 N D fun i => map f (P i) := by
  ext β ia
  rw [Matrix.map_apply, matrixMvpolyPolyDef_10, matrixMvpolyPolyDef_10, Matrix.of_apply, Matrix.of_apply, ← coeff_map, map_mul,
    map_monomial, map_one]

theorem matrix_linear_eq_lem_8656 {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (D : ℕ) (β : ι → Fin (D + 1)) :
    f (mvpolyPolyCoeffDef_2 S D β) = mvpolyPolyCoeffDef_2 T D β := by
  rw [mvpolyPolyCoeffDef_2, mvpolyPolyCoeffDef_2, ← coeff_map, map_one]

def mvpolyPolyCoeffDef_22 [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (x : κ × (ι → Fin (N + 1)) → K) (i : κ) : MvPolynomial ι K :=
  ∑ α, monomial (sumDef_510 α) (x (i, α))

theorem coeff_sum_eq_of_mvpoly_poly_lem_8 [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N D : ℕ} (P : κ → MvPolynomial ι K)
    (x : κ × (ι → Fin (N + 1)) → K) (β : ι → Fin (D + 1)) :
    (matrixMvpolyPolyDef_10 N D P).mulVec x β = (∑ i, mvpolyPolyCoeffDef_22 x i * P i).coeff (sumDef_510 β) := by
  simp only [Matrix.mulVec, dotProduct, matrixMvpolyPolyDef_10, Matrix.of_apply, mvpolyPolyCoeffDef_22, Fintype.sum_prod_type,
    Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> ring

theorem coeff_eq_zero_of_mvpoly_poly_lem_58 {K : Type} [CommSemiring K] {N g : ℕ} {P : MvPolynomial ι K}
    (hP : P.totalDegree ≤ g) (α : ι → Fin (N + 1)) (r : K) {s : ι →₀ ℕ} {l : ι} (hl : N + g < s l) :
    (monomial (sumDef_510 α) r * P).coeff s = 0 := by
  rw [coeff_monomial_mul']
  split_ifs with h
  · have : P.coeff (s - sumDef_510 α) = 0 := by
      by_contra coeff_ne_zero_of_val_lem
      have hd := (Finsupp.le_degree l (s - sumDef_510 α)).trans
        ((le_totalDegree (mem_support_iff.mpr coeff_ne_zero_of_val_lem)).trans hP)
      have := (α l).isLt
      rw [Finsupp.tsub_apply, inj_eq_lem_104] at hd
      omega
    rw [this, mul_zero]
  · rfl

theorem sum_eq_of_mvpoly_poly_lem_20 [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N g : ℕ} (P : κ → MvPolynomial ι K)
    (hP : ∀ i, (P i).totalDegree ≤ g) (x : κ × (ι → Fin (N + 1)) → K)
    (hx : (matrixMvpolyPolyDef_10 N (N + g) P).mulVec x = mvpolyPolyCoeffDef_2 K (N + g)) : ∑ i, mvpolyPolyCoeffDef_22 x i * P i = 1 := by
  ext s
  by_cases hs : ∀ l, s l < N + g + 1
  · obtain ⟨β, rfl⟩ := mvpoly_poly_matrix_eq_lem_50 s hs
    rw [← coeff_sum_eq_of_mvpoly_poly_lem_8, hx]
    rfl
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    have hs0 : (0 : ι →₀ ℕ) ≠ s := by
      rintro rfl
      simp at hl
    rw [coeff_one, ite_eq_right hs0]
    simp only [mvpolyPolyCoeffDef_22, Finset.sum_mul, coeff_sum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => coeff_eq_zero_of_mvpoly_poly_lem_58 (N := N) (hP i) α _ (l := l) (by omega)

theorem matrix_linear_prop_of_mvpoly_poly_lem_320 [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (H : κ → MvPolynomial ι K)
    (hH : ∀ i, (H i).totalDegree ≤ N) (i : κ) :
    mvpolyPolyCoeffDef_22 (N := N) (fun ia => (H ia.1).coeff (sumDef_510 ia.2)) i = H i := by
  ext s
  simp only [mvpolyPolyCoeffDef_22, coeff_sum, coeff_monomial]
  by_cases hs : ∀ l, s l < N + 1
  · obtain ⟨α, rfl⟩ := mvpoly_poly_matrix_eq_lem_50 s hs
    rw [Finset.sum_eq_single α (fun α' _ h => ite_eq_right fun h' => h (inj_exists_lem_54 h'))
      (fun h => absurd (Finset.mem_univ α) h), ite_eq_left rfl]
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    rw [Finset.sum_eq_zero fun α _ => ite_eq_right ?_]
    · by_contra coeff_ne_zero_of_val_lem
      have hd := (Finsupp.le_degree l s).trans ((le_totalDegree (mem_support_iff.mpr (Ne.symm coeff_ne_zero_of_val_lem))).trans (hH i))
      omega
    · rintro rfl
      have := (α l).isLt
      rw [inj_eq_lem_104] at hl
      omega

end h_step_hyp_11092

section System
variable {γ ι : Type}

def matrixLinearDef_654 (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial γ ℤ) :=
  sumAlgEquiv ℤ ι γ (rename Sum.swap Q)

def mvpolyPolyMvpolyDef_304 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι L :=
  aeval (Sum.elim (fun v => C (c v)) X) Q

theorem matrix_linear_eq_of_mvpoly_poly_lem_202 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    map (aeval c).toRingHom (matrixLinearDef_654 Q) = mvpolyPolyMvpolyDef_304 c Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [matrixLinearDef_654, mvpolyPolyMvpolyDef_304]
  | add p q hp hq => simp only [matrixLinearDef_654, mvpolyPolyMvpolyDef_304, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [matrixLinearDef_654, mvpolyPolyMvpolyDef_304, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem matrix_linear_eq_of_mvpoly_poly_lem_166 {L : Type} [CommRing L] (c : γ → L) (y : ι → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    eval y (mvpolyPolyMvpolyDef_304 c Q) = aeval (Sum.elim c y) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [mvpolyPolyMvpolyDef_304]
  | add p q hp hq => simp only [mvpolyPolyMvpolyDef_304, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [mvpolyPolyMvpolyDef_304, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem tot_deg_le_of_mvpoly_poly_lem_366 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    (mvpolyPolyMvpolyDef_304 c Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [mvpolyPolyMvpolyDef_304, Q.as_sum, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  rw [aeval_monomial]
  refine (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  calc (s.prod fun v e => Sum.elim (fun v => C (c v)) X v ^ e).totalDegree
      ≤ ∑ v ∈ s.support, (Sum.elim (fun v => C (c v)) (X : ι → MvPolynomial ι L) v ^ s v).totalDegree :=
        totalDegree_finsetProd _ _
    _ ≤ ∑ v ∈ s.support, s v := Finset.sum_le_sum fun v _ => by
        refine (totalDegree_pow _ _).trans ?_
        rcases v with v | v
        · simp
        · rcases subsingleton_or_nontrivial L with hL | hL
          · rw [Subsingleton.elim (Sum.elim (fun v => C (c v)) X (Sum.inr v) : MvPolynomial ι L) 0]
            simp
          · simp
    _ ≤ Q.totalDegree := le_totalDegree hs

end System

section IsMvpolyPolyExistsPred234
variable {γ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype ι] [DecidableEq ι] in
theorem coeff_prop_of_mvpoly_poly_lem_78 {g : ℕ} {Q : MvPolynomial (γ ⊕ ι) ℤ} (hQ : Bounded2 g Q) (a : ι →₀ ℕ) :
    Bounded2 g ((matrixLinearDef_654 Q).coeff a) :=
  (combinatorics_graph_eq_lem_6106 ι γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
    ((combinatorics_graph_eq_lem_6106 (γ ⊕ ι) (ι ⊕ γ) g g Q 0).2.2.2.2.2.2.2.2.2.1 hQ Sum.swap) a

theorem mvpoly_poly_tot_deg_iff_lem_2 {M M' : ℕ} (h : M ≤ M') (g : ℕ) : matrixLinearDef_144 M g ≤ matrixLinearDef_144 M' g :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem matrix_linear_iff_of_mvpoly_poly_lem_28 (h_le_hyp_12420 : IsMvpolyPolyIdealEqZeroPred) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {M g : ℕ}
    (hM : card ι ≤ M) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (hY : ∀ i, (Y i).totalDegree ≤ g) (c : γ → Ω) :
    IsMvpolyPolyExistsPred234 Y c ↔ (fun β => aeval c (mvpolyPolyCoeffDef_2 (ι := ι) (MvPolynomial γ ℤ) (matrixLinearDef_144 M g + g) β)) ∉
      Submodule.span Ω (Set.range ((matrixMvpolyPolyDef_10 (matrixLinearDef_144 M g) (matrixLinearDef_144 M g + g)
        fun i => matrixLinearDef_654 (Y i)).map (aeval c)).col) := by
  set N := matrixLinearDef_144 M g
  set P : κ → MvPolynomial ι Ω := fun i => mvpolyPolyMvpolyDef_304 c (Y i) with h_step_hyp_50862
  have hP : ∀ i, (P i).totalDegree ≤ g := fun i => (tot_deg_le_of_mvpoly_poly_lem_366 c (Y i)).trans (hY i)
  have h_eq_hyp_8270 : (matrixMvpolyPolyDef_10 N (N + g) fun i => matrixLinearDef_654 (Y i)).map (aeval c) = matrixMvpolyPolyDef_10 N (N + g) P := by
    rw [show (⇑(aeval c) : MvPolynomial γ ℤ → Ω) = ⇑(aeval c).toRingHom from rfl, matrix_linear_eq_of_mvpoly_poly_lem_42]
    simp only [matrix_linear_eq_of_mvpoly_poly_lem_202, h_step_hyp_50862]
  have abelianHeightsDef_556 : (fun β => aeval c (mvpolyPolyCoeffDef_2 (ι := ι) (MvPolynomial γ ℤ) (N + g) β)) = mvpolyPolyCoeffDef_2 Ω (N + g) :=
    funext fun β => matrix_linear_eq_lem_8656 (aeval c).toRingHom _ β
  rw [h_eq_hyp_8270, abelianHeightsDef_556, ← Matrix.range_mulVecLin, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨y, hy⟩ ⟨x, hx⟩
    have h1 := congrArg (eval y) (sum_eq_of_mvpoly_poly_lem_20 P hP x hx)
    simp [h_step_hyp_50862, matrix_linear_eq_of_mvpoly_poly_lem_166, hy] at h1
  · intro hx
    by_contra h_exists_hyp_20
    apply hx
    obtain ⟨H, hH, hsum⟩ := h_le_hyp_12420 Ω ι κ g P hP (by
      intro y
      by_contra core_arithmetic_eq_lem_7230
      push Not at core_arithmetic_eq_lem_7230
      apply h_exists_hyp_20
      obtain ⟨sumDef_200, hy0⟩ : ∃ sumDef_200 : ι → Ω, algebraMap Ω (AlgebraicClosure Ω) ∘ sumDef_200 = y := by
        choose sumDef_200 hy0 using fun l => IsSepClosed.algebraMap_surjective Ω (AlgebraicClosure Ω) (y l)
        exact ⟨sumDef_200, funext hy0⟩
      have key : ∀ p : MvPolynomial ι Ω, aeval (algebraMap Ω (AlgebraicClosure Ω) ∘ sumDef_200) p =
          algebraMap Ω (AlgebraicClosure Ω) (eval sumDef_200 p) := fun p => by
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p v hp => simp [hp]
      refine ⟨sumDef_200, fun i => ?_⟩
      have h := core_arithmetic_eq_lem_7230 i
      rw [← hy0, key, map_eq_zero_iff _ (algebraMap Ω (AlgebraicClosure Ω)).injective, h_step_hyp_50862,
        matrix_linear_eq_of_mvpoly_poly_lem_166] at h
      exact h)
    refine ⟨fun ia => (H ia.1).coeff (sumDef_510 ia.2), funext fun β => ?_⟩
    rw [coeff_sum_eq_of_mvpoly_poly_lem_8]
    have hc : ∀ i, mvpolyPolyCoeffDef_22 (N := N) (fun ia => (H ia.1).coeff (sumDef_510 ia.2)) i = H i :=
      matrix_linear_prop_of_mvpoly_poly_lem_320 H fun i => (hH i).trans (mvpoly_poly_tot_deg_iff_lem_2 hM g)
    simp only [hc, hsum]
    rfl

theorem matrix_linear_le_lem_1626 {M g k : ℕ} (hk : k ≤ (matrixLinearDef_144 M g + g + 1) ^ M + 1) :
    k * (g + k) ≤ matrixLinearDef_702 M g - 1 := by
  unfold matrixLinearDef_702
  obtain ⟨B, hB⟩ : ∃ B, B = g + M + 3 := ⟨_, rfl⟩
  rw [← hB]
  have deriv_coeff_nat_deg_le_lem_6 : ∀ e, 1 ≤ B ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have h1 : matrixLinearDef_144 M g + g + 1 ≤ B ^ (M + 4) := by
    have ha : matrixLinearDef_144 M g ≤ B ^ (M + 3) := by
      rw [matrixLinearDef_144, pow_succ' B (M + 2)]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hb : g + 1 ≤ B ^ (M + 3) := (show g + 1 ≤ B by omega).trans (Nat.le_self_pow (by omega) _)
    calc matrixLinearDef_144 M g + g + 1 ≤ 2 * B ^ (M + 3) := by omega
      _ ≤ B * B ^ (M + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ (M + 4) := (pow_succ' B (M + 3)).symm
  have hS : (matrixLinearDef_144 M g + g + 1) ^ M ≤ B ^ ((M + 4) * M) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 M
  have hk' : k ≤ B ^ ((M + 4) * M + 1) := by
    rw [pow_succ]
    have := deriv_coeff_nat_deg_le_lem_6 ((M + 4) * M)
    nlinarith
  have hgk : g + k ≤ B ^ ((M + 4) * M + 2) := by
    rw [pow_succ]
    have := deriv_coeff_nat_deg_le_lem_6 ((M + 4) * M + 1)
    nlinarith
  have mvpoly_poly_tot_deg_le_lem_206 : k * (g + k) ≤ B ^ (2 * ((M + 4) * M) + 3) := by
    calc k * (g + k) ≤ B ^ ((M + 4) * M + 1) * B ^ ((M + 4) * M + 2) := Nat.mul_le_mul hk' hgk
      _ = B ^ (2 * ((M + 4) * M) + 3) := by rw [← pow_add]; ring_nf
  have matrix_linear_eq_lem_5150 : 2 * ((M + 4) * M) + 3 < 4 * (M + 2) ^ 3 := by nlinarith [Nat.zero_le (M ^ 3), Nat.zero_le (M ^ 2)]
  have hlt : B ^ (2 * ((M + 4) * M) + 3) < B ^ (4 * (M + 2) ^ 3) := Nat.pow_lt_pow_right (by omega) matrix_linear_eq_lem_5150
  omega

end IsMvpolyPolyExistsPred234

end MatrixLinearLinearNs2

open MatrixLinearLinearNs2 in
theorem matrix_linear_eq_lem_12290 : IsMatrixLinearEqPred666 := by
  intro h_le_hyp_12420 γ ι κ Ω _ _ _ _ _ M g Y c hM hY
  classical
  set N := matrixLinearDef_144 M g
  have hA : ∀ β ia, Bounded2 g ((matrixMvpolyPolyDef_10 N (N + g) fun i => matrixLinearDef_654 (Y i)) β ia) := by
    intro β ia
    simp only [matrixMvpolyPolyDef_10, Matrix.of_apply, coeff_monomial_mul', one_mul]
    split_ifs
    · exact coeff_prop_of_mvpoly_poly_lem_78 (hY ia.1) _
    · exact (combinatorics_graph_eq_lem_6106 γ γ g g 0 0).2.1
  have he : ∀ β, Bounded2 g (mvpolyPolyCoeffDef_2 (ι := ι) (MvPolynomial γ ℤ) (N + g) β) := by
    intro β
    simp only [mvpolyPolyCoeffDef_2, coeff_one]
    split_ifs
    · rw [← C_1]
      exact (combinatorics_graph_eq_lem_6106 γ γ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · exact (combinatorics_graph_eq_lem_6106 γ γ g g 0 0).2.1
  obtain ⟨μ, R, ⟨k, hk, hμB⟩, h_step_hyp_6602, hR, h_step_hyp_50286⟩ := mvpoly_poly_exists_lem_88 g _ _ hA he c
  have hcard : card (ι → Fin (N + g + 1)) + 1 ≤ (N + g + 1) ^ M + 1 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hM) 1
  have h_tot_deg_le_hyp_96 : ∀ i, (Y i).totalDegree ≤ g := fun i => (hY i).1
  refine ⟨μ, R, witt_subspace_prop_of_mvpoly_poly_lem_190 (matrix_linear_le_lem_1626 (hk.trans hcard)) hμB, h_step_hyp_6602, fun r hr => ?_,
    fun Ω' _ _ _ c' h1 h2 => ?_⟩
  · obtain ⟨⟨k', hk', hB⟩, hrc⟩ := hR r hr
    exact ⟨witt_subspace_prop_of_mvpoly_poly_lem_190 ((matrix_linear_le_lem_1626 (hk'.trans hcard)).trans (Nat.sub_le _ _)) hB, hrc⟩
  · rw [matrix_linear_iff_of_mvpoly_poly_lem_28 h_le_hyp_12420 hM Y h_tot_deg_le_hyp_96 c', matrix_linear_iff_of_mvpoly_poly_lem_28 h_le_hyp_12420 hM Y h_tot_deg_le_hyp_96 c]
    exact not_congr (h_step_hyp_50286 Ω' c' h1 h2)

end MatrixLinearNs360.PolynomialRingsNs86
