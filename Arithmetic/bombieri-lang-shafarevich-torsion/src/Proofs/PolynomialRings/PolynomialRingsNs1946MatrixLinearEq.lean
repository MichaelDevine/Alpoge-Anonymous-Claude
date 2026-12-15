module

public import Proofs.PolynomialRings.PolynomialRingsNs1946PolynomialRingsNe
public import Proofs.ArtinGalois.ArtinGaloisNs1256PolynomialRingsMvpoly

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946

open MvPolynomial Arithmetic2.V.EffectiveForm Arithmetic2.ArtinGaloisNs1256

namespace PolynomialRingsNs1398

theorem matrix_linear_eq_of_mvpoly_poly_lem_186 {K L σ : Type} [Fintype σ] [Field K] [Field L] [Algebra K L] {e : ℕ}
    {φ : MvPolynomial σ ℤ} (hφ : φ.IsHomogeneous e) (Z : L) (b : σ → K) :
    aeval (fun j => Z * algebraMap K L (b j)) φ = Z ^ e * algebraMap K L (aeval b φ) := by
  classical
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have IsPolyCoeffNatDegLePred6 : ∑ i, d i = e := by
    have h := hφ (mem_support_iff.mp hd)
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at h
    simpa using h
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, IsPolyCoeffNatDegLePred6, map_mul, map_prod, map_pow,
    eq_intCast, map_intCast]
  ring


theorem polynomial_rings_prop_of_mvpoly_poly_lem_572 {σ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded2 g P) (N : ℕ) :
    Bounded2 g (homogeneousComponent N P) := by
  classical
  have hsub : (homogeneousComponent N P).support ⊆ P.support := by
    rw [support_homogeneousComponent]; exact Finset.filter_subset _ _
  refine ⟨(totalDegree_le_of_support_subset hsub).trans hP.1, le_trans ?_ hP.2⟩
  calc ∑ a ∈ (homogeneousComponent N P).support, ((homogeneousComponent N P).coeff a).natAbs
      ≤ ∑ a ∈ (homogeneousComponent N P).support, (P.coeff a).natAbs := by
        refine Finset.sum_le_sum fun a ha => ?_
        rw [coeff_homogeneousComponent]; split_ifs <;> simp
    _ ≤ ∑ a ∈ P.support, (P.coeff a).natAbs := Finset.sum_le_sum_of_subset hsub

theorem polynomial_rings_eq_of_mvpoly_poly_lem_666 {L : Type} [CommRing L] {m : ℕ} (t : Fin m → L) (x : L)
    (p : MvPolynomial (Option (Fin m)) ℤ) :
    (optionEquivLeft ℤ (Fin m) p).eval₂ (aeval t).toRingHom x = aeval (fun o => o.elim x t) p := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul, aeval_X]
    cases o <;> simp [optionEquivLeft_X_none, optionEquivLeft_X_some]

theorem poly_eq_of_mvpoly_lem_22 {m : ℕ} (r : MvPolynomial (Fin m) ℤ) :
    (optionEquivLeft ℤ (Fin m)).symm (Polynomial.C r) = rename some r := by
  induction r using MvPolynomial.induction_on with
  | C x => simp [optionEquivLeft_symm_C_C]
  | add p q hp hq => rw [Polynomial.C_add, map_add, map_add, hp, hq]
  | mul_X p j hp => rw [Polynomial.C_mul, map_mul, map_mul, hp, optionEquivLeft_symm_C_X, rename_X]

theorem polynomial_rings_eq_lem_2616 {m : ℕ} (D : ℕ) (d : Fin m →₀ ℕ) :
    Finsupp.weight 1 (d.optionElim D) = D + Finsupp.weight 1 d := by
  rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp),
    Finsupp.sum_fintype _ _ (by simp), Fintype.sum_option]
  simp [Finsupp.optionElim_apply_none, Finsupp.optionElim_apply_some]

theorem polynomial_rings_prop_of_mvpoly_poly_lem_1044 {K L : Type} [Field K] [Field L] [Algebra K L] {Z : L}
    (IsConvexMeasureExistsPred82 : Transcendental K Z) {m g : ℕ} (a : Fin m → K) (c : K) (Q : MvPolynomial (Option (Fin m)) ℤ)
    (hind : Function.Injective (aeval (fun j => Z * algebraMap K L (a j)) : MvPolynomial (Fin m) ℤ →ₐ[ℤ] L))
    (hQb : Bounded2 g Q)
    (h_ne_zero_hyp_604 : aeval (fun o => o.elim (Z * algebraMap K L c) fun j => Z * algebraMap K L (a j)) Q = 0)
    (h_step_hyp_9322 : aeval (fun o => o.elim (Z * algebraMap K L c) fun j => Z * algebraMap K L (a j)) (pderiv none Q) ≠ 0) :
    ∃ (e : ℕ) (h : MvPolynomial (Fin m) ℤ) (W : Polynomial (MvPolynomial (Fin m) ℤ)), e ≤ g ∧ h.IsHomogeneous e ∧
      Bounded2 g h ∧ aeval (fun j => Z * algebraMap K L (a j)) h ≠ 0 ∧ W.Monic ∧ PolynomialRingsNs1488 ((g + 1) ^ 2) W ∧
      W.eval₂ (aeval fun j => Z * algebraMap K L (a j)).toRingHom
        (aeval (fun j => Z * algebraMap K L (a j)) h * (Z * algebraMap K L c)) = 0 := by
  classical
  set t : Fin m → L := fun j => Z * algebraMap K L (a j) with ht
  set x : L := Z * algebraMap K L c with hx
  set v : Option (Fin m) → L := fun o => o.elim x t with core_arithmetic_eq_lem_15176
  set b : Option (Fin m) → K := fun o => o.elim c a with hb
  have hvb : v = fun o => Z * algebraMap K L (b o) := by funext o; cases o <;> rfl
  have hcomp : ∀ N, aeval v (homogeneousComponent N Q) = Z ^ N * algebraMap K L (aeval b (homogeneousComponent N Q)) :=
    fun N => by rw [hvb]; exact matrix_linear_eq_of_mvpoly_poly_lem_186 (homogeneousComponent_isHomogeneous N Q) Z b
  have witt_subspace_eq_zero_lem_174 : ∀ N, aeval v (homogeneousComponent N Q) = 0 := by
    set S := Finset.range (Q.totalDegree + 1)
    set p : Polynomial K := ∑ N ∈ S, Polynomial.monomial N (aeval b (homogeneousComponent N Q)) with hp
    have hp0 : Polynomial.aeval Z p = 0 := by
      rw [← h_ne_zero_hyp_604]
      conv_rhs => rw [← sum_homogeneousComponent Q]
      rw [hp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun N _ => ?_
      rw [hcomp, Polynomial.aeval_monomial, mul_comm]
    have hp1 : p = 0 := (transcendental_iff.mp IsConvexMeasureExistsPred82) p hp0
    intro N
    by_cases hN : N ∈ S
    · have h1 := congrArg (fun q : Polynomial K => q.coeff N) hp1
      simp only [hp, Polynomial.finset_sum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq', hN,
        if_true, Polynomial.coeff_zero] at h1
      rw [hcomp, h1, map_zero, mul_zero]
    · rw [homogeneousComponent_eq_zero _ _ (by simp [S] at hN; omega), map_zero]
  obtain ⟨N₀, h_step_hyp_55346, hN₀⟩ : ∃ N ∈ Finset.range (Q.totalDegree + 1),
      aeval v (pderiv none (homogeneousComponent N Q)) ≠ 0 := by
    refine Finset.exists_ne_zero_of_sum_ne_zero ?_
    rw [← map_sum, ← map_sum, sum_homogeneousComponent]
    exact h_step_hyp_9322
  set Q₀ := homogeneousComponent N₀ Q with h_step_hyp_43780
  set R := optionEquivLeft ℤ (Fin m) Q₀ with hR
  have hRb : PolynomialRingsNs1488 g R :=
    (combinatorics_graph_eq_lem_6106 (Fin m) (Fin m) g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 Q₀ (polynomial_rings_prop_of_mvpoly_poly_lem_572 hQb N₀)
  have h_step_hyp_60500 : R.eval₂ (aeval t).toRingHom x = 0 := by rw [hR, polynomial_rings_eq_of_mvpoly_poly_lem_666]; exact witt_subspace_eq_zero_lem_174 N₀
  have hD : 1 ≤ R.natDegree := by
    by_contra hlt
    push_neg at hlt
    have h_step_hyp_58062 : R = Polynomial.C (R.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
    have h_ne_zero_hyp_1238 : Q₀ = rename some (R.coeff 0) := by
      rw [← poly_eq_of_mvpoly_lem_22, ← h_step_hyp_58062, hR, AlgEquiv.symm_apply_apply]
    apply hN₀
    rw [h_ne_zero_hyp_1238, pderiv_eq_zero_of_notMem_vars, map_zero]
    intro hmem
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
    exact Option.some_ne_none j hj
  have h_step_hyp_14068 : R ≠ 0 := fun h => by rw [h, Polynomial.natDegree_zero] at hD; omega
  set h := R.leadingCoeff with hh
  have infPlaceFinPlaceDiscrDef : h ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h_step_hyp_14068
  have h_le_hyp_15330 : N₀ ≤ g := by
    have := Finset.mem_range.mp h_step_hyp_55346; have := hQb.1; omega
  refine ⟨N₀ - R.natDegree, h, R.integralNormalization, by omega, ?_, hRb.2 _, ?_,
    Polynomial.monic_integralNormalization h_step_hyp_14068, ⟨?_, fun i => ?_⟩, ?_⟩
  ·
    intro d hd
    have h1 : Q₀.coeff (d.optionElim R.natDegree) ≠ 0 := by
      rw [← optionEquivLeft_coeff_coeff]; exact hd
    have h2 := homogeneousComponent_isHomogeneous N₀ Q h1
    rw [polynomial_rings_eq_lem_2616] at h2
    omega
  · intro h0; exact infPlaceFinPlaceDiscrDef (hind (by rw [h0, map_zero]))
  · rw [Polynomial.natDegree_integralNormalization]
    exact hRb.1.trans (by nlinarith)
  · rw [Polynomial.integralNormalization_coeff]
    split_ifs
    · exact mvpoly_poly_eq_lem_2534 1 (by rw [Int.natAbs_one]; exact Nat.one_le_two_pow)
    · refine polynomial_rings_prop_of_mvpoly_poly_lem_220 ?_ (matrix_linear_prop_of_mvpoly_poly_lem_318 (hRb.2 i) (matrix_linear_prop_of_mvpoly_poly_lem_24 (hRb.2 R.natDegree) (R.natDegree - 1 - i)))
      have : R.natDegree - 1 - i ≤ g := by have := hRb.1; omega
      nlinarith
  · have h1 := Polynomial.integralNormalization_eval₂_leadingCoeff_mul hD (aeval t).toRingHom x
    rw [h_step_hyp_60500, mul_zero] at h1
    exact h1

end PolynomialRingsNs1398

open PolynomialRingsNs1398 in
public theorem polynomial_rings_eq_lem_6648 : PolynomialRingsNs1398 := by
  intro K L _ _ _ _ Z IsConvexMeasureExistsPred82 m g a c P hind hPb hP0 hP1
  classical
  set σ : Fin m ⊕ Unit → Option (Fin m) := Sum.elim some fun _ => none with hσ
  have hσi : Function.Injective σ := by
    rintro (i | ⟨⟩) (j | ⟨⟩) h <;> simp_all [hσ]
  have hcomp : (fun o : Option (Fin m) => o.elim (Z * algebraMap K L c) fun j => Z * algebraMap K L (a j)) ∘ σ =
      Sum.elim (fun j => Z * algebraMap K L (a j)) fun _ => Z * algebraMap K L c := by
    funext i; rcases i with i | ⟨⟩ <;> rfl
  have h_inj_hyp_40 : Function.Injective (aeval (fun j => Z * algebraMap K L (a j)) : MvPolynomial (Fin m) ℤ →ₐ[ℤ] L) :=
    (hind.restrictScalars (R := ℤ) (Int.cast_injective (α := ℚ)) :)
  refine polynomial_rings_prop_of_mvpoly_poly_lem_1044 IsConvexMeasureExistsPred82 a c (rename σ P) h_inj_hyp_40
    ((combinatorics_graph_eq_lem_6106 _ _ g g P P).2.2.2.2.2.2.2.2.2.1 hPb σ) ?_ ?_
  · rw [aeval_rename, hcomp]; exact hP0
  · have : (none : Option (Fin m)) = σ (Sum.inr ()) := rfl
    rw [this, pderiv_rename hσi, aeval_rename, hcomp]
    exact hP1

end Arithmetic2.AbelianHeights.MatrixLinearNs2836.PolynomialRingsNs1946
