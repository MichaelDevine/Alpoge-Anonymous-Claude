module
public import Proofs.MvPolynomial.MvpolyMatrixDet82
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Algebra.MvPolynomial.Funext

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs2876
open MvPolynomial

variable {k : Type} [Field k] {n : ℕ}

def aux_sym_4519 (b : Fin (n + 1) → k) : MvPolynomial (Fin (n + 1)) k →ₐ[k] MvPolynomial (Fin (n + 1)) k :=
  aeval fun i => X i + C (b i) * X 0

theorem aux_eq_lem_9556 (b : Fin (n + 1) → k) (i : Fin (n + 1)) : aux_sym_4519 b (X i) = X i + C (b i) * X 0 :=
  aeval_X _ _

theorem alg_hom_eq_lem_186 {b c : Fin (n + 1) → k} (h : ∀ i, b i + c i * (1 + b 0) = 0) :
    (aux_sym_4519 b).comp (aux_sym_4519 c) = AlgHom.id k _ := by
  apply MvPolynomial.algHom_ext
  intro i
  have hb : b i = -(c i * (1 + b 0)) := eq_neg_of_add_eq_zero_left (h i)
  simp only [AlgHom.comp_apply, aux_eq_lem_9556, map_add, map_mul, AlgHom.id_apply, algHom_C, hb, map_neg, map_one,
    MvPolynomial.algebraMap_eq]
  ring

def auxDef_363 (b c : Fin (n + 1) → k) (hbc : ∀ i, b i + c i * (1 + b 0) = 0)
    (hcb : ∀ i, c i + b i * (1 + c 0) = 0) :
    MvPolynomial (Fin (n + 1)) k ≃ₐ[k] MvPolynomial (Fin (n + 1)) k :=
  AlgEquiv.ofAlgHom (aux_sym_4519 b) (aux_sym_4519 c) (alg_hom_eq_lem_186 hbc) (alg_hom_eq_lem_186 hcb)

theorem aux_lem_25077 {φ : MvPolynomial (Fin (n + 1)) k} {m : ℕ} (hφ : φ.IsHomogeneous m)
    (b : Fin (n + 1) → k) : (aux_sym_4519 b φ).IsHomogeneous m := by
  have h := hφ.aeval _ fun i => (isHomogeneous_X k i).add (isHomogeneous_C_mul_X (b i) 0)
  rw [one_mul] at h
  exact h

theorem mvpoly_le_lem_207 (b : Fin (n + 1) → k) (Q : MvPolynomial (Fin (n + 1)) k) :
    (aux_sym_4519 b Q).totalDegree ≤ Q.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent Q]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun i hi => ?_)
  exact (aux_lem_25077 (homogeneousComponent_isHomogeneous i Q) b).totalDegree_le.trans
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))

theorem eval_eq_lem_119 (b x : Fin (n + 1) → k) (Q : MvPolynomial (Fin (n + 1)) k) :
    eval x (aux_sym_4519 b Q) = eval (fun i => x i + b i * x 0) Q := by
  have h : (eval x).comp (aux_sym_4519 b).toRingHom = eval fun i => x i + b i * x 0 := by
    apply MvPolynomial.ringHom_ext
    · intro r; simp [aux_sym_4519]
    · intro i; simp [aux_sym_4519, mul_comm]
  exact RingHom.congr_fun h Q

theorem coeff_finsupp_eq_of_mvpoly_lem_35 {G : MvPolynomial (Fin (n + 1)) k} {d : ℕ} (hG : G.IsHomogeneous d) :
    G.coeff (Finsupp.single 0 d) = eval (Pi.single (0 : Fin (n + 1)) (1 : k)) G := by
  classical
  conv_rhs => rw [G.as_sum]
  rw [map_sum, Finset.sum_eq_single (Finsupp.single 0 d)]
  · rw [eval_monomial, Finsupp.prod_single_index (by simp)]
    simp
  · intro s hs aux_sym_8036
    rw [eval_monomial]
    obtain ⟨i, aux_sym_8999, hsi⟩ : ∃ i, i ≠ 0 ∧ s i ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have hs0 : s = Finsupp.single 0 (s 0) := by
        ext j
        by_cases hj : j = 0
        · subst hj; simp
        · simp [Ne.symm hj, hcon j hj]
      have aux_sym_8921 : s.degree = d := by
        by_contra hne'
        exact mem_support_iff.mp hs (hG.coeff_eq_zero hne')
      rw [hs0, Finsupp.degree_single] at aux_sym_8921
      exact aux_sym_8036 (hs0.trans (by rw [aux_sym_8921]))
    refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hsi) ?_)
    simp [aux_sym_8999, hsi]
  · intro h
    rw [notMem_support_iff.mp h, monomial_zero, map_zero]

theorem aux_sym_6890 : auxDef_5079 := by
  intro k _ _ n P hP
  classical
  set d := P.totalDegree with hd
  have hH : homogeneousComponent d P ≠ 0 := by
    obtain ⟨s, hs, aux_sym_4289⟩ := Finset.exists_mem_eq_sup P.support
      (Finset.nonempty_iff_ne_empty.mpr ((support_eq_empty).not.mpr hP)) fun s => s.sum fun _ e => e
    intro h0
    have hc := congrArg (fun p => p.coeff s) h0
    have h_step_7036 : s.degree = d := by
      rw [hd, totalDegree, aux_sym_4289]
      rfl
    simp only [coeff_homogeneousComponent, h_step_7036, ite_true] at hc
    rw [AddMonoidAlgebra.coeff_zero] at hc
    exact mem_support_iff.mp hs hc
  obtain ⟨a, ha⟩ : ∃ a : Fin (n + 1) → k, eval a (X 0 * homogeneousComponent d P) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact mul_ne_zero (X_ne_zero 0) hH (MvPolynomial.funext fun x => by simpa using hcon x)
  rw [map_mul, eval_X] at ha
  have ha0 : a 0 ≠ 0 := left_ne_zero_of_mul ha
  have h_step_52633 : eval a (homogeneousComponent d P) ≠ 0 := right_ne_zero_of_mul ha
  set b : Fin (n + 1) → k := fun i => a i - (Pi.single 0 1 : Fin (n + 1) → k) i with hb
  set c : Fin (n + 1) → k := fun i => -b i / a 0 with hc
  have aux_sym_989 : 1 + b 0 = a 0 := by simp [hb]
  have hbc : ∀ i, b i + c i * (1 + b 0) = 0 := by
    intro i; rw [aux_sym_989, hc]; field_simp; ring
  have hcb : ∀ i, c i + b i * (1 + c 0) = 0 := by
    intro i
    have h_step_1158 : b 0 = a 0 - 1 := by linear_combination aux_sym_989
    simp only [hc]
    rw [h_step_1158]
    field_simp
    ring
  refine ⟨auxDef_363 b c hbc hcb, fun Q => ?_, ?_⟩
  · change (aux_sym_4519 b Q).totalDegree = Q.totalDegree
    apply le_antisymm (mvpoly_le_lem_207 b Q)
    calc Q.totalDegree = (aux_sym_4519 c (aux_sym_4519 b Q)).totalDegree := by
          rw [← AlgHom.comp_apply, alg_hom_eq_lem_186 hcb, AlgHom.id_apply]
      _ ≤ (aux_sym_4519 b Q).totalDegree := mvpoly_le_lem_207 c _
  · change (aux_sym_4519 b P).coeff (Finsupp.single 0 P.totalDegree) ≠ 0
    rw [← hd]
    have hsum : (aux_sym_4519 b P).coeff (Finsupp.single 0 d) =
        (aux_sym_4519 b (homogeneousComponent d P)).coeff (Finsupp.single 0 d) := by
      conv_lhs => rw [← sum_homogeneousComponent P]
      rw [map_sum, coeff_sum, Finset.sum_eq_single d]
      · intro i _ aux_sym_8526
        exact (aux_lem_25077 (homogeneousComponent_isHomogeneous i P) b).coeff_eq_zero
          (by rw [Finsupp.degree_single]; exact fun h => aux_sym_8526 h.symm)
      · intro hdm
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hdm
    rw [hsum, coeff_finsupp_eq_of_mvpoly_lem_35 (aux_lem_25077 (homogeneousComponent_isHomogeneous d P) b), eval_eq_lem_119]
    convert h_step_52633 using 2
    congr 1
    funext i
    simp [hb]

end aux_sym_5167.AuxNs2876
