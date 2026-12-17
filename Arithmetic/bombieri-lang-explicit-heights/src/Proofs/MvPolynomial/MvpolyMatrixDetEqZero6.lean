import Proofs.NumberField.NumberFieldMvpolyPoly8

namespace aux_sym_5167.AuxNs409

open MvPolynomial

namespace AuxNs2879

variable {τ F : Type} [Fintype τ] [DecidableEq τ] [Field F] {β : τ → Bool} {x : τ → F} {n : ℕ}

theorem eq_zero_of_mvpoly_sum_lem (S : AuxNs343 β x n) (y : τ → F) (hoff : ∀ l ∉ S.D, y l = 0)
    (htan : ∀ i ∈ S.D, ∑ l, y l * aeval x (pderiv l (S.R i)) = 0) : ∀ l, y l = 0 := by
  have aux_sym_6589 : Matrix.mulVec (Matrix.of fun i j : S.D => aeval x (pderiv j.1 (S.R i.1))) (fun j : S.D => y j) = 0 := by
    funext i
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]
    rw [← htan i.1 i.2, Finset.sum_coe_sort S.D (fun j => aeval x (pderiv j (S.R i.1)) * y j)]
    rw [Finset.sum_subset (Finset.subset_univ S.D) (fun l _ hl => by simp [hoff l hl])]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero S.jacobian aux_sym_6589
  intro l
  by_cases hl : l ∈ S.D
  · exact congrFun h0 ⟨l, hl⟩
  · exact hoff l hl

omit [Fintype τ] in
theorem mvpoly_eq_zero_lem_15 (S : AuxNs343 β x n) {i l : τ} (hi : i ∈ S.D) (h_step_11827 : β i = true) (h_step_3434 : β l = false) :
    pderiv l (S.R i) = 0 :=
  pderiv_eq_zero_of_notMem_vars fun h => by simpa [h_step_3434] using S.base i hi h_step_11827 l h

theorem eq_zero_of_mvpoly_aeval_lem (S : AuxNs343 β x n) (y : τ → F) (hoff : ∀ l, ¬ (l ∈ S.D ∧ β l = true) → y l = 0)
    (htan : ∀ i ∈ S.D, β i = true → ∑ l, y l * aeval x (pderiv l (S.R i)) = 0) : ∀ l, y l = 0 := by
  intro l
  by_cases hl : l ∈ S.D ∧ β l = true
  swap
  · exact hoff l hl
  set J := Matrix.of fun i j : S.D => aeval x (pderiv j.1 (S.R i.1)) with aux_sym_5952
  set b : S.D → Bool := fun i => β i.1 with hb
  have h_step_35581 : J.BlockTriangular b := by
    intro i j hij
    have hij' : β j.1 = false ∧ β i.1 = true := by
      revert hij
      simp only [hb]
      cases β j.1 <;> cases β i.1 <;> decide
    simp [aux_sym_5952, mvpoly_eq_zero_lem_15 S i.2 hij'.2 hij'.1]
  have aux_sym_6395 : (J.toSquareBlock b true).det ≠ 0 := by
    have h := S.jacobian
    rw [h_step_35581.det] at h
    exact (Finset.prod_ne_zero_iff.mp h) true (Finset.mem_image.mpr ⟨⟨l, hl.1⟩, Finset.mem_univ _, hl.2⟩)
  have aux_sym_6589 : Matrix.mulVec (J.toSquareBlock b true) (fun j => y j.1.1) = 0 := by
    funext i
    change ∑ j : {a : S.D // b a = true}, aeval x (pderiv j.1.1 (S.R i.1.1)) * y j.1.1 = 0
    rw [← htan i.1.1 i.1.2 i.2]
    have hsub : ∑ j : {a : S.D // b a = true}, aeval x (pderiv j.1.1 (S.R i.1.1)) * y j.1.1 =
        ∑ a : S.D, if β a.1 = true then aeval x (pderiv a.1 (S.R i.1.1)) * y a.1 else 0 := by
      rw [← Finset.sum_filter, Finset.sum_subtype (p := fun a : S.D => b a = true)]
      intro a
      simp [hb]
    rw [hsub, Finset.sum_coe_sort S.D (fun a => if β a = true then aeval x (pderiv a (S.R i.1.1)) * y a else 0)]
    rw [Finset.sum_subset (Finset.subset_univ S.D) (fun a _ ha => by simp [hoff a (fun h => ha h.1)])]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : β a = true
    · simp [ha, mul_comm]
    · simp [ha, hoff a (fun h => ha h.2)]
  have h0 := Matrix.eq_zero_of_mulVec_eq_zero aux_sym_6395 aux_sym_6589
  exact congrFun h0 ⟨⟨l, hl.1⟩, hl.2⟩

theorem mvpoly_aeval_eq_zero_lem_12 (S : AuxNs343 β x n) {i : τ} (hi : i ∈ S.D) :
    ∑ l, (if β l = false then x l else 0) * aeval x (pderiv l (S.R i)) = 0 := by
  obtain ⟨⟨k, hk⟩, -, -⟩ := S.small i hi
  set w : τ → ℕ := fun l => (Pi.single (β l) 1 : Bool → ℕ) false with hw
  have hk' : (S.R i).IsWeightedHomogeneous w (k false) := by
    intro d hd
    rw [← hk hd, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.sum_apply]
    rfl
  have h := congrArg (aeval x) hk'.sum_weight_X_mul_pderiv
  simp only [map_sum, map_nsmul, aeval_X, map_mul, S.zero i hi, smul_zero] at h
  refine Eq.trans (Finset.sum_congr rfl fun l _ => ?_) h
  cases hl : β l <;> simp [hw, hl]

end AuxNs2879

open AuxNs2879 in
theorem aux_lem_671 : AuxNs2879 := by
  intro τ F _ _ _ β x n S v aux_sym_6589
  have aux_sym_9800 : ∀ s ∉ S.D, β s = false → ∀ l, β l = true → v s l = 0 := by
    intro s hs h_step_42946
    have h := eq_zero_of_mvpoly_aeval_lem S (fun l => if β l = true then v s l else 0) ?_ ?_
    · intro l hl
      simpa [hl] using h l
    · intro l hl
      by_cases hβ : β l = true
      · have h_step_54600 : l ∉ S.D := fun h => hl ⟨h, hβ⟩
        have aux_sym_8119 : s ≠ l := fun h => by simp_all
        simp [hβ, (aux_sym_6589 s hs).1 l h_step_54600, aux_sym_8119]
      · simp [hβ]
    · intro i hi h_step_11827
      rw [← (aux_sym_6589 s hs).2 i hi]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hβ : β l = true
      · simp [hβ]
      · simp [hβ, mvpoly_eq_zero_lem_15 S hi h_step_11827 (by simpa using hβ)]
  refine ⟨aux_sym_9800, ?_⟩
  set P := Finset.univ.filter (fun s => s ∉ S.D ∧ β s = false) with hP
  set y : τ → F := fun l => (if β l = false then x l else 0) - ∑ s ∈ P, x s * v s l with hy
  have aux_sym_6647 := eq_zero_of_mvpoly_sum_lem S y ?_ ?_
  · intro l hl
    have := aux_sym_6647 l
    simp only [hy, hl, ite_true, sub_eq_zero] at this
    exact this
  · intro l hl
    simp only [hy]
    by_cases hβ : β l = false
    · simp only [hβ, ↓reduceIte]
      rw [Finset.sum_eq_single l]
      · simp [(aux_sym_6589 l hl).1 l hl]
      · intro s hs aux_sym_8119
        simp [(aux_sym_6589 s (Finset.mem_filter.mp hs).2.1).1 l hl, aux_sym_8119]
      · intro h
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ l, hl, hβ⟩) h
    · simp only [hβ]
      rw [Finset.sum_eq_zero]
      · simp
      · intro s hs
        have := (Finset.mem_filter.mp hs).2
        simp [aux_sym_9800 s this.1 this.2 l (by simpa using hβ)]
  · intro i hi
    simp only [hy, sub_mul, Finset.sum_sub_distrib, mvpoly_aeval_eq_zero_lem_12 S hi, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [mul_assoc, ← Finset.mul_sum]
    rw [Finset.sum_eq_zero fun s hs => by rw [(aux_sym_6589 s (Finset.mem_filter.mp hs).2.1).2 i hi, mul_zero]]
    simp

end aux_sym_5167.AuxNs409
