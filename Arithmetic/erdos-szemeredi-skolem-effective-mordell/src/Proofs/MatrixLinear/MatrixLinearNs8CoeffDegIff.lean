module
public import Proofs.PolynomialRings.MatrixLinearNs8PolynomialRingsStruct128

@[expose] public section

noncomputable section

universe u

namespace Arithmetic2.AbelianHeights.MatrixLinearNs8

open MvPolynomial MatrixLinearNs2248 Matrix

variable {ι B : Type*} [CommRing B]

private lemma coeff_deg_iff_of_mvpoly_poly_lem (C : MatrixLinearNs2248 ι B) {j : ℕ} {d : ℤ}
    {v : Fin (C.rank j) → MvPolynomial ι B} :
    v ∈ C.abs_exists_lem_108 j d ↔ ∀ l s, (v l).coeff s ≠ 0 → (s.degree : ℤ) = d - C.twist j l := by
  simp only [abs_exists_lem_108, Submodule.mem_pi, Set.mem_univ, true_implies]
  refine forall_congr' fun l => ?_
  have hw : ∀ s : ι →₀ ℕ, Finsupp.weight 1 s = s.degree := fun s => by
    rw [Finsupp.degree_eq_weight_one]; rfl
  split_ifs with h
  · rw [mem_homogeneousSubmodule]
    refine ⟨fun core_arithmetic_eq_lem_15176 s hs => ?_, fun core_arithmetic_eq_lem_15176 s hs => ?_⟩
    · have := core_arithmetic_eq_lem_15176 hs
      rw [hw] at this
      omega
    · have := core_arithmetic_eq_lem_15176 s hs
      rw [hw]
      omega
  · rw [Submodule.mem_bot]
    refine ⟨fun core_arithmetic_eq_lem_15176 s hs => absurd (by rw [core_arithmetic_eq_lem_15176]; rfl) hs, fun core_arithmetic_eq_lem_15176 => ?_⟩
    ext s
    by_contra hs
    have := core_arithmetic_eq_lem_15176 s hs
    omega

private def mvpolyPolyDef_1232 (C : MatrixLinearNs2248 ι B) (j : ℕ) (d : ℤ) :
    (Fin (C.rank j) → MvPolynomial ι B) →ₗ[B] (Fin (C.rank j) → MvPolynomial ι B) :=
  LinearMap.pi fun l =>
    (if 0 ≤ d - C.twist j l then homogeneousComponent (d - C.twist j l).toNat else 0) ∘ₗ
      LinearMap.proj l

private lemma coeff_deg_eq_of_mvpoly_poly_lem_6 (C : MatrixLinearNs2248 ι B) (j : ℕ) (d : ℤ)
    (v : Fin (C.rank j) → MvPolynomial ι B) (l : Fin (C.rank j)) (s : ι →₀ ℕ) :
    (mvpolyPolyDef_1232 C j d v l).coeff s =
      if (s.degree : ℤ) = d - C.twist j l then (v l).coeff s else 0 := by
  simp only [mvpolyPolyDef_1232, LinearMap.pi_apply, LinearMap.comp_apply, LinearMap.proj_apply]
  split_ifs with h₁ h₂ h₂
  · rw [coeff_homogeneousComponent, ite_eq_left (by omega)]
  · rw [coeff_homogeneousComponent, ite_eq_right (by omega)]
  · omega
  · rfl

private lemma matrix_linear_mem_of_mvpoly_poly_lem_28 (C : MatrixLinearNs2248 ι B) (j : ℕ) (d : ℤ)
    (v : Fin (C.rank j) → MvPolynomial ι B) : mvpolyPolyDef_1232 C j d v ∈ C.abs_exists_lem_108 j d := by
  refine (coeff_deg_iff_of_mvpoly_poly_lem C).2 fun l s hs => ?_
  rw [coeff_deg_eq_of_mvpoly_poly_lem_6] at hs
  by_contra h
  exact hs (ite_eq_right h)

private lemma matrix_linear_eq_of_mvpoly_poly_lem_132 (C : MatrixLinearNs2248 ι B) {j : ℕ} {d : ℤ}
    {v : Fin (C.rank j) → MvPolynomial ι B} (core_arithmetic_eq_lem_15176 : v ∈ C.abs_exists_lem_108 j d) : mvpolyPolyDef_1232 C j d v = v := by
  funext l
  ext s
  rw [coeff_deg_eq_of_mvpoly_poly_lem_6]
  split_ifs with h
  · rfl
  · by_contra hs
    exact h ((coeff_deg_iff_of_mvpoly_poly_lem C).1 core_arithmetic_eq_lem_15176 l s (Ne.symm hs))

private lemma matrix_linear_eq_of_mvpoly_poly_lem_474 (C : MatrixLinearNs2248 ι B) (j : ℕ) (d : ℤ)
    (u : Fin (C.rank (j + 1)) → MvPolynomial ι B) :
    C.diff j *ᵥ mvpolyPolyDef_1232 C (j + 1) d u = mvpolyPolyDef_1232 C j d (C.diff j *ᵥ u) := by
  classical
  funext k
  ext s
  simp only [coeff_deg_eq_of_mvpoly_poly_lem_6, Matrix.mulVec, dotProduct, coeff_sum, coeff_mul]
  have key : ∀ l, ∀ p ∈ Finset.antidiagonal s, (C.diff j k l).coeff p.1 ≠ 0 →
      ((p.2.degree : ℤ) = d - C.twist (j + 1) l ↔ (s.degree : ℤ) = d - C.twist j k) := by
    intro l p hp ha
    obtain ⟨n, hn, hh⟩ := C.homogeneous j k l fun h0 => ha (by rw [h0]; rfl)
    have IsPolyCoeffNatDegLePred6 : p.1.degree = n := by
      rw [Finsupp.degree_eq_weight_one]
      exact hh ha
    rw [Finset.mem_antidiagonal] at hp
    rw [← hp, map_add]
    push_cast
    omega
  split_ifs with hs
  · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun p hp => ?_
    by_cases ha : (C.diff j k l).coeff p.1 = 0
    · simp [ha]
    · rw [ite_eq_left ((key l p hp ha).2 hs)]
  · refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun p hp => ?_
    by_cases ha : (C.diff j k l).coeff p.1 = 0
    · simp [ha]
    · rw [ite_eq_right (mt (key l p hp ha).1 hs), mul_zero]

theorem matrix_linear_eq_lem_5318 : IdealStruct10.{u} := by
  intro ι B _ _ C x d₀ k hx hM hC j hj d hd
  set φ := Ideal.Quotient.mk (Ideal.span {x})
  set ψ : MvPolynomial ι B →+* MvPolynomial ι (B ⧸ Ideal.span {x}) := MvPolynomial.map φ
  intro h_step_hyp_54226 h_step_hyp_23568 hcyc
  have det_exists_lem_30 : ∀ p, ψ p = 0 → ∃ q, p = x • q := by
    intro p hp
    have hmem : p ∈ RingHom.ker ψ := hp
    rw [ker_map, Ideal.mk_ker, Ideal.map_span, Set.image_singleton,
      Ideal.mem_span_singleton'] at hmem
    obtain ⟨q, hq⟩ := hmem
    exact ⟨q, by rw [← hq, mul_comm, C_mul']⟩
  have h_step_hyp_46412 : ∀ p, ψ (x • p) = 0 := by
    intro p
    rw [← C_mul', map_mul, map_C, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self x),
      C_0, zero_mul]
  have hreg : ∀ {i} (p : Fin (C.rank i) → MvPolynomial ι B), x • p = 0 → p = 0 := by
    intro i p hp
    funext l
    ext s
    have := congrArg (fun q => (q l).coeff s) hp
    simp only [Pi.smul_apply, coeff_smul, smul_eq_mul] at this
    simp only [Pi.zero_apply, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at this ⊢
    exact (mul_cancel_left_mem_nonZeroDivisors hx).1 (by rw [this, mul_zero])
  have h_step_hyp_43284 : ∀ i (u : Fin (C.rank (i + 1)) → MvPolynomial ι B) l,
      ψ ((C.diff i *ᵥ u) l) = ((C.injDef φ).diff i *ᵥ fun l' => ψ (u l')) l :=
    fun i u l => RingHom.map_mulVec ψ _ _ l
  choose v₀ hv₀ using fun l : Fin (C.rank (j + 1)) =>
    MvPolynomial.map_surjective φ Ideal.Quotient.mk_surjective (h_step_hyp_54226 l)
  set v := mvpolyPolyDef_1232 C (j + 1) d v₀
  have core_arithmetic_eq_lem_15176 : v ∈ C.abs_exists_lem_108 (j + 1) d := matrix_linear_mem_of_mvpoly_poly_lem_28 C _ _ _
  have h_step_hyp_34334 : (fun l => ψ (v l)) = h_step_hyp_54226 := by
    funext l
    ext s
    simp only [ψ, coeff_map, v, coeff_deg_eq_of_mvpoly_poly_lem_6]
    split_ifs with h
    · rw [← coeff_map, hv₀]
    · rw [map_zero]
      by_contra hs
      exact h ((coeff_deg_iff_of_mvpoly_poly_lem _).1 h_step_hyp_23568 l s (Ne.symm hs))
  choose w₀ hw₀ using fun l =>
    det_exists_lem_30 _ ((h_step_hyp_43284 j v l).trans
      ((congrFun (congrArg ((C.injDef φ).diff j *ᵥ ·) h_step_hyp_34334) l).trans (congrFun hcyc l)))
  set w := mvpolyPolyDef_1232 C j d w₀
  have hw : w ∈ C.abs_exists_lem_108 j d := matrix_linear_mem_of_mvpoly_poly_lem_28 C _ _ _
  have hxw : x • w = C.diff j *ᵥ v := by
    rw [← map_smul, show x • w₀ = C.diff j *ᵥ v from (funext hw₀).symm, ← matrix_linear_eq_of_mvpoly_poly_lem_474,
      matrix_linear_eq_of_mvpoly_poly_lem_132 C core_arithmetic_eq_lem_15176]
  obtain ⟨w', hw'⟩ : ∃ w', C.diff j *ᵥ w' = w := by
    cases j with
    | zero =>
      have hy := hM d hd (Submodule.Quotient.mk ⟨w, hw⟩) (by
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap]
        exact ⟨v, by simp [hxw]⟩)
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap] at hy
      obtain ⟨w', hw'⟩ := hy
      exact ⟨w', by simpa using hw'⟩
    | succ i =>
      refine hC i (by omega) d hd w hw (hreg _ ?_)
      rw [← Matrix.mulVec_smul, hxw, Matrix.mulVec_mulVec, C.diff_mul_diff, Matrix.zero_mulVec]
  have h_deg_hyp_22 : C.diff j *ᵥ mvpolyPolyDef_1232 C (j + 1) d w' = w := by
    rw [matrix_linear_eq_of_mvpoly_poly_lem_474, hw', matrix_linear_eq_of_mvpoly_poly_lem_132 C hw]
  obtain ⟨u, hu⟩ := hC j hj d hd (v - x • mvpolyPolyDef_1232 C (j + 1) d w')
    (sub_mem core_arithmetic_eq_lem_15176 (Submodule.smul_mem _ x (matrix_linear_mem_of_mvpoly_poly_lem_28 C _ _ _)))
    (by rw [Matrix.mulVec_sub, Matrix.mulVec_smul, h_deg_hyp_22, hxw, sub_self])
  refine ⟨fun l => ψ (u l), funext fun l => (h_step_hyp_43284 (j + 1) u l).symm.trans ?_⟩
  rw [hu]
  change ψ (v l - x • mvpolyPolyDef_1232 C (j + 1) d w' l) = h_step_hyp_54226 l
  rw [map_sub, h_step_hyp_46412, sub_zero]
  exact congrFun h_step_hyp_34334 l

end Arithmetic2.AbelianHeights.MatrixLinearNs8

end
