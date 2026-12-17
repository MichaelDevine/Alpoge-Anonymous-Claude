module

public import Proofs.NumberField.NumberFieldMvpolyFinrank63
public import Proofs.MvPolynomial.MvpolyPolyMatrix83

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs333
open MvPolynomial aux_sym_4157 aux_sym_5167.V.aux_sym_7037
open Fintype (card)

namespace AuxNs1504

section Linear
variable {K m n : Type} [Field K] [Fintype m] [Fintype n]

theorem lin_indep_exists_of_finrank_submodule_lem {V : Type} [AddCommGroup V] [Module K V] (v : n → V) {k : ℕ}
    (hk : k ≤ Module.finrank K (Submodule.span K (Set.range v))) :
    ∃ s : Fin k → n, LinearIndependent K (v ∘ s) := by
  obtain ⟨κ', a, ha, aux_sym_2720, hli⟩ := exists_linearIndependent' K v
  have : Finite κ' := Finite.of_injective a ha
  have : Fintype κ' := Fintype.ofFinite κ'
  rw [← aux_sym_2720, finrank_span_eq_card hli] at hk
  let e : Fin k ↪ κ' := (Fin.castLEEmb hk).trans (Fintype.equivFin κ').symm.toEmbedding
  exact ⟨a ∘ e, hli.comp e e.injective⟩

omit [Fintype m] in
theorem le_of_matrix_det_lem_17 (A : Matrix m n K) {k : ℕ} (r : Fin k → m) (s : Fin k → n)
    (h : (A.submatrix r s).det ≠ 0) : k ≤ A.rank := by
  have := A.rank_submatrix_le r s
  rwa [Matrix.rank_of_det_ne_zero h, Fintype.card_fin] at this

theorem det_ne_zero_of_matrix_lem_18 (A : Matrix m n K) {k : ℕ} (hk : k ≤ A.rank) :
    ∃ (r : Fin k → m) (s : Fin k → n), (A.submatrix r s).det ≠ 0 := by
  rw [A.rank_eq_finrank_span_cols] at hk
  obtain ⟨s, hs⟩ := lin_indep_exists_of_finrank_submodule_lem A.col hk
  have hB : (A.submatrix id s).rank = k := by
    rw [← Matrix.rank_transpose]
    have : LinearIndependent K (Matrix.transpose (A.submatrix id s)).row := hs
    rw [this.rank_matrix, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_row] at hB
  obtain ⟨r, hr⟩ := lin_indep_exists_of_finrank_submodule_lem (A.submatrix id s).row hB.ge
  refine ⟨r, s, ?_⟩
  have : LinearIndependent K (A.submatrix r s).row := hr
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_rows_iff_isUnit.mp this)).ne_zero

def auxDef_3856 {R : Type} {p q : Type} (A : Matrix p q R) (e : p → R) : Matrix p (Option q) R :=
  Matrix.of fun i o => o.elim (e i) (A i)

omit [Fintype m] [Fintype n] in
theorem submodule_eq_of_matrix_lem_5 (A : Matrix m n K) (e : m → K) :
    Submodule.span K (Set.range (auxDef_3856 A e).col) = Submodule.span K (insert e (Set.range A.col)) := by
  congr 1
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Option.exists]
  exact or_congr eq_comm Iff.rfl

theorem submodule_iff_of_matrix_lem (A : Matrix m n K) (e : m → K) :
    e ∈ Submodule.span K (Set.range A.col) ↔ (auxDef_3856 A e).rank ≤ A.rank := by
  rw [Matrix.rank_eq_finrank_span_cols A, Matrix.rank_eq_finrank_span_cols (auxDef_3856 A e), submodule_eq_of_matrix_lem_5]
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

section ringHomDef_176
variable {γ : Type}

theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  (aux_lem_31905 σ σ g g' P P).1 h hP

theorem det_of_mvpoly_matrix_lem_6 {g : ℕ} {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ)) (hA : ∀ i j, aux_sym_388 g (A i j))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) : aux_sym_388 (k * (g + k)) (A.submatrix r s).det := by
  have := (aux_lem_31905 γ (Fin k) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 (A.submatrix r s) fun i j => hA _ _
  simpa using this

theorem det_aeval_eq_of_mvpoly_lem_3 {L : Type} [Field L] (c : γ → L) {p q : Type} (A : Matrix p q (MvPolynomial γ ℤ))
    {k : ℕ} (r : Fin k → p) (s : Fin k → q) :
    aeval c (A.submatrix r s).det = ((A.map (aeval c)).submatrix r s).det := by
  rw [Matrix.submatrix_map]
  exact AlgHom.map_det (aeval c : MvPolynomial γ ℤ →ₐ[ℤ] L) _

theorem eq_of_matrix_lem_572 {R S p q : Type} (f : R → S) (A : Matrix p q R) (e : p → R) :
    (auxDef_3856 A e).map f = auxDef_3856 (A.map f) fun i => f (e i) := by
  ext i o
  cases o <;> rfl

theorem mvpoly_submodule_iff_of_matrix_lem {m n : Type} [Fintype m] [Fintype n] (g : ℕ) {Ω : Type} [Field Ω]
    (A : Matrix m n (MvPolynomial γ ℤ)) (e : m → MvPolynomial γ ℤ) (hA : ∀ i j, aux_sym_388 g (A i j))
    (he : ∀ i, aux_sym_388 g (e i)) (c : γ → Ω) :
    ∃ (μ : MvPolynomial γ ℤ) (R : Finset (MvPolynomial γ ℤ)), (∃ k ≤ card m + 1, aux_sym_388 (k * (g + k)) μ) ∧
      aeval c μ ≠ 0 ∧ (∀ r ∈ R, (∃ k ≤ card m + 1, aux_sym_388 (k * (g + k)) r) ∧ aeval c r = 0) ∧
      ∀ (L : Type) [Field L] (c' : γ → L), aeval c' μ ≠ 0 → (∀ r ∈ R, aeval c' r = 0) →
        ((fun i => aeval c' (e i)) ∈ Submodule.span L (Set.range (A.map (aeval c')).col) ↔
          (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)) := by
  classical
  have h_step_10671 : ∀ i o, aux_sym_388 g (auxDef_3856 A e i o) := fun i o => by cases o <;> simp [auxDef_3856, he, hA]
  obtain ⟨j, hj⟩ : ∃ j, (A.map (aeval c)).rank = j := ⟨_, rfl⟩
  have hjm : j ≤ card m := hj ▸ Matrix.rank_le_card_height _
  by_cases aux_sym_7472 : (fun i => aeval c (e i)) ∈ Submodule.span Ω (Set.range (A.map (aeval c)).col)
  · have h_step_32157 := (submodule_iff_of_matrix_lem _ _).mp aux_sym_7472
    rw [hj] at h_step_32157
    obtain ⟨r, s, hrs⟩ := det_ne_zero_of_matrix_lem_18 (A.map (aeval c)) hj.ge
    refine ⟨(A.submatrix r s).det, Finset.univ.image fun aux_sym_4713 : (Fin (j + 1) → m) × (Fin (j + 1) → Option n) =>
      ((auxDef_3856 A e).submatrix aux_sym_4713.1 aux_sym_4713.2).det, ⟨j, by omega, det_of_mvpoly_matrix_lem_6 A hA r s⟩,
      by rwa [det_aeval_eq_of_mvpoly_lem_3], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, det_of_mvpoly_matrix_lem_6 _ h_step_10671 r' s'⟩, ?_⟩
      rw [det_aeval_eq_of_mvpoly_lem_3, eq_of_matrix_lem_572]
      by_contra h
      have := le_of_matrix_det_lem_17 _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [aux_sym_7472, iff_true]
      rw [submodule_iff_of_matrix_lem]
      rw [det_aeval_eq_of_mvpoly_lem_3] at hμ
      have h1 := le_of_matrix_det_lem_17 _ r s hμ
      have h2 : (auxDef_3856 (A.map (aeval c')) fun i => aeval c' (e i)).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := det_ne_zero_of_matrix_lem_18 _ (not_lt.mp h)
        apply h'
        rw [← eq_of_matrix_lem_572, ← det_aeval_eq_of_mvpoly_lem_3]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega
  · have h_step_32157 : j + 1 ≤ (auxDef_3856 (A.map (aeval c)) fun i => aeval c (e i)).rank := by
      rw [submodule_iff_of_matrix_lem, hj] at aux_sym_7472
      omega
    obtain ⟨r, s, hrs⟩ := det_ne_zero_of_matrix_lem_18 _ h_step_32157
    refine ⟨((auxDef_3856 A e).submatrix r s).det, Finset.univ.image fun aux_sym_4713 : (Fin (j + 1) → m) × (Fin (j + 1) → n) =>
      (A.submatrix aux_sym_4713.1 aux_sym_4713.2).det, ⟨j + 1, by omega, det_of_mvpoly_matrix_lem_6 _ h_step_10671 r s⟩,
      by rwa [det_aeval_eq_of_mvpoly_lem_3, eq_of_matrix_lem_572], ?_, ?_⟩
    · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index, Prod.exists]
      rintro _ r' s' rfl
      refine ⟨⟨j + 1, by omega, det_of_mvpoly_matrix_lem_6 _ hA r' s'⟩, ?_⟩
      rw [det_aeval_eq_of_mvpoly_lem_3]
      by_contra h
      have := le_of_matrix_det_lem_17 _ r' s' h
      omega
    · intro L _ c' hμ hR
      simp only [aux_sym_7472, iff_false]
      rw [submodule_iff_of_matrix_lem]
      rw [det_aeval_eq_of_mvpoly_lem_3, eq_of_matrix_lem_572] at hμ
      have h1 := le_of_matrix_det_lem_17 _ r s hμ
      have h2 : (A.map (aeval c')).rank < j + 1 := by
        by_contra h
        obtain ⟨r', s', h'⟩ := det_ne_zero_of_matrix_lem_18 _ (not_lt.mp h)
        apply h'
        rw [← det_aeval_eq_of_mvpoly_lem_3]
        exact hR _ (Finset.mem_image.mpr ⟨(r', s'), Finset.mem_univ _, rfl⟩)
      omega

end ringHomDef_176

section h_step_9742
variable {ι κ : Type} [Fintype ι]

def auxDef_10911 {b : ℕ} (a : ι → Fin b) : ι →₀ ℕ := Finsupp.equivFunOnFinite.symm fun l => (a l : ℕ)

@[simp] theorem aux_eq_lem_2627 {b : ℕ} (a : ι → Fin b) (l : ι) : auxDef_10911 a l = a l := by
  simp [auxDef_10911]

theorem aux_injective_lem_374 {b : ℕ} : Function.Injective (auxDef_10911 : (ι → Fin b) → ι →₀ ℕ) := by
  intro a a' h
  funext l
  exact Fin.ext (by simpa using DFunLike.congr_fun h l)

theorem aux_eq_lem_9385 {b : ℕ} (s : ι →₀ ℕ) (hs : ∀ l, s l < b) : ∃ a : ι → Fin b, auxDef_10911 a = s :=
  ⟨fun l => ⟨s l, hs l⟩, by ext l; simp⟩

def aux_sym_5295 {S : Type} [CommSemiring S] (N D : ℕ) (P : κ → MvPolynomial ι S) :
    Matrix (ι → Fin (D + 1)) (κ × (ι → Fin (N + 1))) S :=
  Matrix.of fun β ia => (monomial (auxDef_10911 ia.2) 1 * P ia.1).coeff (auxDef_10911 β)

def auxDef_1412 (S : Type) [CommSemiring S] (D : ℕ) : (ι → Fin (D + 1)) → S :=
  fun β => (1 : MvPolynomial ι S).coeff (auxDef_10911 β)

theorem eq_of_mvpoly_ring_hom_lem_3 {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (N D : ℕ)
    (P : κ → MvPolynomial ι S) : (aux_sym_5295 N D P).map f = aux_sym_5295 N D fun i => map f (P i) := by
  ext β ia
  rw [Matrix.map_apply, aux_sym_5295, aux_sym_5295, Matrix.of_apply, Matrix.of_apply, ← coeff_map, map_mul,
    map_monomial, map_one]

theorem eq_of_ring_hom_lem_276 {S T : Type} [CommSemiring S] [CommSemiring T] (f : S →+* T) (D : ℕ) (β : ι → Fin (D + 1)) :
    f (auxDef_1412 S D β) = auxDef_1412 T D β := by
  rw [auxDef_1412, auxDef_1412, ← coeff_map, map_one]

def mvpolySumDef_20 [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (x : κ × (ι → Fin (N + 1)) → K) (i : κ) : MvPolynomial ι K :=
  ∑ α, monomial (auxDef_10911 α) (x (i, α))

theorem matrix_coeff_eq_of_mvpoly_lem [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N D : ℕ} (P : κ → MvPolynomial ι K)
    (x : κ × (ι → Fin (N + 1)) → K) (β : ι → Fin (D + 1)) :
    (aux_sym_5295 N D P).mulVec x β = (∑ i, mvpolySumDef_20 x i * P i).coeff (auxDef_10911 β) := by
  simp only [Matrix.mulVec, dotProduct, aux_sym_5295, Matrix.of_apply, mvpolySumDef_20, Fintype.sum_prod_type,
    Finset.sum_mul, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => ?_
  rw [coeff_monomial_mul', coeff_monomial_mul']
  split_ifs <;> ring

theorem coeff_eq_zero_of_mvpoly_lem_17 {K : Type} [CommSemiring K] {N g : ℕ} {P : MvPolynomial ι K}
    (hP : P.totalDegree ≤ g) (α : ι → Fin (N + 1)) (r : K) {s : ι →₀ ℕ} {l : ι} (hl : N + g < s l) :
    (monomial (auxDef_10911 α) r * P).coeff s = 0 := by
  rw [coeff_monomial_mul']
  split_ifs with h
  · have : P.coeff (s - auxDef_10911 α) = 0 := by
      by_contra aux_sym_8036
      have hd := (Finsupp.le_degree l (s - auxDef_10911 α)).trans
        ((le_totalDegree (mem_support_iff.mpr aux_sym_8036)).trans hP)
      have := (α l).isLt
      rw [Finsupp.tsub_apply, aux_eq_lem_2627] at hd
      omega
    rw [this, mul_zero]
  · rfl

theorem sum_eq_of_mvpoly_matrix_lem_2 [DecidableEq ι] [Fintype κ] {K : Type} [CommRing K] {N g : ℕ} (P : κ → MvPolynomial ι K)
    (hP : ∀ i, (P i).totalDegree ≤ g) (x : κ × (ι → Fin (N + 1)) → K)
    (hx : (aux_sym_5295 N (N + g) P).mulVec x = auxDef_1412 K (N + g)) : ∑ i, mvpolySumDef_20 x i * P i = 1 := by
  ext s
  by_cases hs : ∀ l, s l < N + g + 1
  · obtain ⟨β, rfl⟩ := aux_eq_lem_9385 s hs
    rw [← matrix_coeff_eq_of_mvpoly_lem, hx]
    rfl
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    have hs0 : (0 : ι →₀ ℕ) ≠ s := by
      rintro rfl
      simp at hl
    rw [coeff_one, ite_eq_right hs0]
    simp only [mvpolySumDef_20, Finset.sum_mul, coeff_sum]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun α _ => coeff_eq_zero_of_mvpoly_lem_17 (N := N) (hP i) α _ (l := l) (by omega)

theorem coeff_eq_of_mvpoly_lem_51 [DecidableEq ι] {K : Type} [CommSemiring K] {N : ℕ} (H : κ → MvPolynomial ι K)
    (hH : ∀ i, (H i).totalDegree ≤ N) (i : κ) :
    mvpolySumDef_20 (N := N) (fun ia => (H ia.1).coeff (auxDef_10911 ia.2)) i = H i := by
  ext s
  simp only [mvpolySumDef_20, coeff_sum, coeff_monomial]
  by_cases hs : ∀ l, s l < N + 1
  · obtain ⟨α, rfl⟩ := aux_eq_lem_9385 s hs
    rw [Finset.sum_eq_single α (fun α' _ h => ite_eq_right fun h' => h (aux_injective_lem_374 h'))
      (fun h => absurd (Finset.mem_univ α) h), ite_eq_left rfl]
  · push Not at hs
    obtain ⟨l, hl⟩ := hs
    rw [Finset.sum_eq_zero fun α _ => ite_eq_right ?_]
    · by_contra aux_sym_8036
      have hd := (Finsupp.le_degree l s).trans ((le_totalDegree (mem_support_iff.mpr (Ne.symm aux_sym_8036))).trans (hH i))
      omega
    · rintro rfl
      have := (α l).isLt
      rw [aux_eq_lem_2627] at hl
      omega

end h_step_9742

section System
variable {γ ι : Type}

def auxDef_5853 (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι (MvPolynomial γ ℤ) :=
  sumAlgEquiv ℤ ι γ (rename Sum.swap Q)

def mvpolyAevalDef_76 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) : MvPolynomial ι L :=
  aeval (Sum.elim (fun v => C (c v)) X) Q

theorem aeval_eq_of_mvpoly_lem_79 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    map (aeval c).toRingHom (auxDef_5853 Q) = mvpolyAevalDef_76 c Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [auxDef_5853, mvpolyAevalDef_76]
  | add p q hp hq => simp only [auxDef_5853, mvpolyAevalDef_76, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [auxDef_5853, mvpolyAevalDef_76, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem aeval_eval_eq_of_mvpoly_lem_20 {L : Type} [CommRing L] (c : γ → L) (y : ι → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    eval y (mvpolyAevalDef_76 c Q) = aeval (Sum.elim c y) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [mvpolyAevalDef_76]
  | add p q hp hq => simp only [mvpolyAevalDef_76, map_add] at hp hq ⊢; rw [hp, hq]
  | mul_X p v hp =>
    simp only [mvpolyAevalDef_76, map_mul] at hp ⊢
    rw [hp]
    cases v <;> simp

theorem mvpoly_le_lem_351 {L : Type} [CommRing L] (c : γ → L) (Q : MvPolynomial (γ ⊕ ι) ℤ) :
    (mvpolyAevalDef_76 c Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [mvpolyAevalDef_76, Q.as_sum, map_sum]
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

section mvpolyAevalDef_79
variable {γ ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

omit [Fintype ι] [DecidableEq ι] in
theorem coeff_of_mvpoly_lem_31 {g : ℕ} {Q : MvPolynomial (γ ⊕ ι) ℤ} (hQ : aux_sym_388 g Q) (a : ι →₀ ℕ) :
    aux_sym_388 g ((auxDef_5853 Q).coeff a) :=
  (aux_lem_31905 ι γ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _
    ((aux_lem_31905 (γ ⊕ ι) (ι ⊕ γ) g g Q 0).2.2.2.2.2.2.2.2.2.1 hQ Sum.swap) a

theorem aux_le_lem_1136 {M M' : ℕ} (h : M ≤ M') (g : ℕ) : auxDef_1055 M g ≤ auxDef_1055 M' g :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

theorem mvpoly_submodule_iff_of_card_lem (h_step_44574 : mvpolyAevalDef_2) {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosed Ω] {M g : ℕ}
    (hM : card ι ≤ M) (Y : κ → MvPolynomial (γ ⊕ ι) ℤ) (hY : ∀ i, (Y i).totalDegree ≤ g) (c : γ → Ω) :
    mvpolyAevalDef_79 Y c ↔ (fun β => aeval c (auxDef_1412 (ι := ι) (MvPolynomial γ ℤ) (auxDef_1055 M g + g) β)) ∉
      Submodule.span Ω (Set.range ((aux_sym_5295 (auxDef_1055 M g) (auxDef_1055 M g + g)
        fun i => auxDef_5853 (Y i)).map (aeval c)).col) := by
  set N := auxDef_1055 M g
  set P : κ → MvPolynomial ι Ω := fun i => mvpolyAevalDef_76 c (Y i) with h_step_45036
  have hP : ∀ i, (P i).totalDegree ≤ g := fun i => (mvpoly_le_lem_351 c (Y i)).trans (hY i)
  have h_step_47478 : (aux_sym_5295 N (N + g) fun i => auxDef_5853 (Y i)).map (aeval c) = aux_sym_5295 N (N + g) P := by
    rw [show (⇑(aeval c) : MvPolynomial γ ℤ → Ω) = ⇑(aeval c).toRingHom from rfl, eq_of_mvpoly_ring_hom_lem_3]
    simp only [aeval_eq_of_mvpoly_lem_79, h_step_45036]
  have aux_sym_7047 : (fun β => aeval c (auxDef_1412 (ι := ι) (MvPolynomial γ ℤ) (N + g) β)) = auxDef_1412 Ω (N + g) :=
    funext fun β => eq_of_ring_hom_lem_276 (aeval c).toRingHom _ β
  rw [h_step_47478, aux_sym_7047, ← Matrix.range_mulVecLin, LinearMap.mem_range]
  simp only [Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨y, hy⟩ ⟨x, hx⟩
    have h1 := congrArg (eval y) (sum_eq_of_mvpoly_matrix_lem_2 P hP x hx)
    simp [h_step_45036, aeval_eval_eq_of_mvpoly_lem_20, hy] at h1
  · intro hx
    by_contra h_step_2799
    apply hx
    obtain ⟨H, hH, hsum⟩ := h_step_44574 Ω ι κ g P hP (by
      intro y
      by_contra aux_sym_3246
      push Not at aux_sym_3246
      apply h_step_2799
      obtain ⟨aux_sym_3129, hy0⟩ : ∃ aux_sym_3129 : ι → Ω, algebraMap Ω (AlgebraicClosure Ω) ∘ aux_sym_3129 = y := by
        choose aux_sym_3129 hy0 using fun l => IsSepClosed.algebraMap_surjective Ω (AlgebraicClosure Ω) (y l)
        exact ⟨aux_sym_3129, funext hy0⟩
      have key : ∀ p : MvPolynomial ι Ω, aeval (algebraMap Ω (AlgebraicClosure Ω) ∘ aux_sym_3129) p =
          algebraMap Ω (AlgebraicClosure Ω) (eval aux_sym_3129 p) := fun p => by
        induction p using MvPolynomial.induction_on with
        | C a => simp
        | add p q hp hq => simp [hp, hq]
        | mul_X p v hp => simp [hp]
      refine ⟨aux_sym_3129, fun i => ?_⟩
      have h := aux_sym_3246 i
      rw [← hy0, key, map_eq_zero_iff _ (algebraMap Ω (AlgebraicClosure Ω)).injective, h_step_45036,
        aeval_eval_eq_of_mvpoly_lem_20] at h
      exact h)
    refine ⟨fun ia => (H ia.1).coeff (auxDef_10911 ia.2), funext fun β => ?_⟩
    rw [matrix_coeff_eq_of_mvpoly_lem]
    have hc : ∀ i, mvpolySumDef_20 (N := N) (fun ia => (H ia.1).coeff (auxDef_10911 ia.2)) i = H i :=
      coeff_eq_of_mvpoly_lem_51 H fun i => (hH i).trans (aux_le_lem_1136 hM g)
    simp only [hc, hsum]
    rfl

theorem aux_le_lem_6963 {M g k : ℕ} (hk : k ≤ (auxDef_1055 M g + g + 1) ^ M + 1) :
    k * (g + k) ≤ auxDef_6344 M g - 1 := by
  unfold auxDef_6344
  obtain ⟨B, hB⟩ : ∃ B, B = g + M + 3 := ⟨_, rfl⟩
  rw [← hB]
  have aux_sym_5406 : ∀ e, 1 ≤ B ^ e := fun e => Nat.one_le_pow _ _ (by omega)
  have h1 : auxDef_1055 M g + g + 1 ≤ B ^ (M + 4) := by
    have ha : auxDef_1055 M g ≤ B ^ (M + 3) := by
      rw [auxDef_1055, pow_succ' B (M + 2)]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have hb : g + 1 ≤ B ^ (M + 3) := (show g + 1 ≤ B by omega).trans (Nat.le_self_pow (by omega) _)
    calc auxDef_1055 M g + g + 1 ≤ 2 * B ^ (M + 3) := by omega
      _ ≤ B * B ^ (M + 3) := Nat.mul_le_mul_right _ (by omega)
      _ = B ^ (M + 4) := (pow_succ' B (M + 3)).symm
  have hS : (auxDef_1055 M g + g + 1) ^ M ≤ B ^ ((M + 4) * M) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1 M
  have hk' : k ≤ B ^ ((M + 4) * M + 1) := by
    rw [pow_succ]
    have := aux_sym_5406 ((M + 4) * M)
    nlinarith
  have hgk : g + k ≤ B ^ ((M + 4) * M + 2) := by
    rw [pow_succ]
    have := aux_sym_5406 ((M + 4) * M + 1)
    nlinarith
  have aux_sym_8200 : k * (g + k) ≤ B ^ (2 * ((M + 4) * M) + 3) := by
    calc k * (g + k) ≤ B ^ ((M + 4) * M + 1) * B ^ ((M + 4) * M + 2) := Nat.mul_le_mul hk' hgk
      _ = B ^ (2 * ((M + 4) * M) + 3) := by rw [← pow_add]; ring_nf
  have aux_sym_4200 : 2 * ((M + 4) * M) + 3 < 4 * (M + 2) ^ 3 := by nlinarith [Nat.zero_le (M ^ 3), Nat.zero_le (M ^ 2)]
  have hlt : B ^ (2 * ((M + 4) * M) + 3) < B ^ (4 * (M + 2) ^ 3) := Nat.pow_lt_pow_right (by omega) aux_sym_4200
  omega

end mvpolyAevalDef_79

end AuxNs1504

open AuxNs1504 in
theorem aux_lem_29096 : auxDef_5096 := by
  intro h_step_44574 γ ι κ Ω _ _ _ _ _ M g Y c hM hY
  classical
  set N := auxDef_1055 M g
  have hA : ∀ β ia, aux_sym_388 g ((aux_sym_5295 N (N + g) fun i => auxDef_5853 (Y i)) β ia) := by
    intro β ia
    simp only [aux_sym_5295, Matrix.of_apply, coeff_monomial_mul', one_mul]
    split_ifs
    · exact coeff_of_mvpoly_lem_31 (hY ia.1) _
    · exact (aux_lem_31905 γ γ g g 0 0).2.1
  have he : ∀ β, aux_sym_388 g (auxDef_1412 (ι := ι) (MvPolynomial γ ℤ) (N + g) β) := by
    intro β
    simp only [auxDef_1412, coeff_one]
    split_ifs
    · rw [← C_1]
      exact (aux_lem_31905 γ γ g g 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
    · exact (aux_lem_31905 γ γ g g 0 0).2.1
  obtain ⟨μ, R, ⟨k, hk, hμB⟩, h_step_5761, hR, h_step_44515⟩ := mvpoly_submodule_iff_of_matrix_lem g _ _ hA he c
  have hcard : card (ι → Fin (N + g + 1)) + 1 ≤ (N + g + 1) ^ M + 1 := by
    rw [Fintype.card_fun, Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by omega) hM) 1
  have h_step_53363 : ∀ i, (Y i).totalDegree ≤ g := fun i => (hY i).1
  refine ⟨μ, R, aux_sym_6714 (aux_le_lem_6963 (hk.trans hcard)) hμB, h_step_5761, fun r hr => ?_,
    fun Ω' _ _ _ c' h1 h2 => ?_⟩
  · obtain ⟨⟨k', hk', hB⟩, hrc⟩ := hR r hr
    exact ⟨aux_sym_6714 ((aux_le_lem_6963 (hk'.trans hcard)).trans (Nat.sub_le _ _)) hB, hrc⟩
  · rw [mvpoly_submodule_iff_of_card_lem h_step_44574 hM Y h_step_53363 c', mvpoly_submodule_iff_of_card_lem h_step_44574 hM Y h_step_53363 c]
    exact not_congr (h_step_44515 Ω' c' h1 h2)

end aux_sym_5167.AuxNs333
