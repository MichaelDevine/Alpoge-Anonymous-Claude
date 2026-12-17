import Proofs.NumberField.NumberFieldMvpolyPoly8

namespace aux_sym_5167.AuxNs409

open MvPolynomial AuxNs2565

namespace AuxNs6304

variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F]

def aux_sym_383 (D : Finset τ) (u : D → F) (l : τ) : F := if h : l ∈ D then u ⟨l, h⟩ else 0

theorem aeval_of_mvpoly_finset_lem (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ) (u : D → F) (i : D) :
    (Matrix.mulVec (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))) u) i =
      ∑ l, aeval x (pderiv l (P i.1)) * aux_sym_383 D u l := by
  rw [← Finset.sum_subset (Finset.subset_univ D) (fun l _ hl => by simp [aux_sym_383, hl]),
    ← Finset.sum_coe_sort D]
  simp [Matrix.mulVec, dotProduct, aux_sym_383]

theorem mvpoly_matrix_ne_zero_of_finset_lem_2 (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ)
    (h : ∀ w : τ → F, (∀ l ∉ D, w l = 0) → (∀ i ∈ D, ∑ l, aeval x (pderiv l (P i)) * w l = 0) → w = 0) :
    (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))).det ≠ 0 := by
  intro aux_sym_6395
  obtain ⟨u, hu, h_step_19339⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr aux_sym_6395
  apply hu
  have hw := h (aux_sym_383 D u) (fun l hl => by simp [aux_sym_383, hl]) (fun i hi => by
    rw [← aeval_of_mvpoly_finset_lem x D P u ⟨i, hi⟩, h_step_19339]; rfl)
  funext j
  simpa [aux_sym_383] using congrFun hw j.1

theorem eq_zero_of_det_lem_5 (x : τ → F) (D : Finset τ) (P : τ → MvPolynomial τ ℤ)
    (aux_sym_6395 : (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))).det ≠ 0) (w : τ → F)
    (hw0 : ∀ l ∉ D, w l = 0) (aux_sym_10077 : ∀ i ∈ D, ∑ l, aeval x (pderiv l (P i)) * w l = 0) : w = 0 := by
  have aux_sym_9549 : aux_sym_383 D (fun j => w j.1) = w := by
    funext l
    by_cases hl : l ∈ D <;> simp [aux_sym_383, hl, hw0]
  have hM : Matrix.mulVec (Matrix.of fun i j : D => aeval x (pderiv j.1 (P i.1))) (fun j : D => w j.1) = 0 := by
    funext i
    rw [aeval_of_mvpoly_finset_lem, aux_sym_9549]
    exact aux_sym_10077 i.1 i.2
  by_contra aux_sym_8036
  apply aux_sym_6395
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨fun j => w j.1, fun h0 => aux_sym_8036 ?_, hM⟩
  rw [← aux_sym_9549, h0]
  funext l
  simp [aux_sym_383]

omit [Fintype τ] [DecidableEq τ] in
theorem aux_lem_30828 {β : τ → Bool} {n n' : ℕ} {G : MvPolynomial τ ℤ} (h : aux_sym_270 β n G) (hn : n ≤ n') :
    aux_sym_270 β n' G :=
  ⟨h.1, h.2.1.trans hn, fun α => (h.2.2 α).trans hn⟩

end AuxNs6304

open AuxNs6304 in
theorem aux_lem_31670 : AuxNs6304 := by
  intro τ F _ _ _ β x n n' S v H s aux_sym_6589 hn hH hx hs hderiv hbase
  have hvs := aux_sym_6589 s hs
  have aux_sym_8036 : ∀ l ∈ S.D, l ≠ s := fun l hl h => hs (h ▸ hl)
  refine ⟨⟨insert s S.D, Function.update S.R s H, ?_, ?_, ?_, ?_⟩, rfl⟩
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa using hH
    · rw [Function.update_of_ne (aux_sym_8036 l hl)]
      exact aux_lem_30828 (S.small l hl) hn
  · intro l hl
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simpa using hx
    · rw [Function.update_of_ne (aux_sym_8036 l hl)]
      exact S.zero l hl
  · apply mvpoly_matrix_ne_zero_of_finset_lem_2
    intro w hw0 aux_sym_10077
    have hw' : (fun l => w l - w s * v s l) = 0 := by
      refine eq_zero_of_det_lem_5 x S.D S.R S.jacobian _ (fun l hl => ?_) (fun i hi => ?_)
      · by_cases hls : l = s
        · subst hls
          simp [hvs.1 l hs]
        · have hl' : l ∉ insert s S.D := by simp [hls, hl]
          simp [hw0 l hl', hvs.1 l hl, Ne.symm hls]
      · have h1 := aux_sym_10077 i (Finset.mem_insert_of_mem hi)
        rw [Function.update_of_ne (aux_sym_8036 i hi)] at h1
        have h2 := hvs.2 i hi
        simp only [mul_sub, Finset.sum_sub_distrib, h1, zero_sub, neg_eq_zero]
        rw [show ∑ l, aeval x (pderiv l (S.R i)) * (w s * v s l) =
            w s * ∑ l, v s l * aeval x (pderiv l (S.R i)) by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun l _ => by ring, h2, mul_zero]
    have hw : ∀ l, w l = w s * v s l := fun l => sub_eq_zero.mp (congrFun hw' l)
    have hs0 : w s = 0 := by
      have h1 := aux_sym_10077 s (Finset.mem_insert_self s S.D)
      simp only [Function.update_self] at h1
      have h2 : w s * ∑ l, v s l * aeval x (pderiv l H) = 0 := by
        rw [← h1, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => by rw [hw l]; ring
      exact (mul_eq_zero.mp h2).resolve_right hderiv
    funext l
    rw [hw l, hs0, zero_mul]
    rfl
  · intro l hl hβ l' hl'
    rcases Finset.mem_insert.mp hl with rfl | hl
    · simp only [Function.update_self] at hl'
      exact hbase hβ l' hl'
    · rw [Function.update_of_ne (aux_sym_8036 l hl)] at hl'
      exact S.base l hl hβ l' hl'

end aux_sym_5167.AuxNs409
