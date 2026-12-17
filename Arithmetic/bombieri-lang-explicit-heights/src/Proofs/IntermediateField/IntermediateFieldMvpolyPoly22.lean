module
public import Proofs.IntermediateField.IntermediateFieldDerivationMvpolyDefs3

@[expose] public section

namespace aux_sym_5167.V.aux_sym_7037.AuxNs32
open MvPolynomial

private def mvpolyCoeffSumDef_22 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem coeff_sum_eq_of_mvpoly_lem_64 {σ : Type} (P : MvPolynomial σ ℤ) {s : Finset (σ →₀ ℕ)}
    (hs : P.support ⊆ s) : mvpolyCoeffSumDef_22 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha, Int.natAbs_zero]

private theorem le_of_mvpoly_lem_175 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P + Q) ≤ mvpolyCoeffSumDef_22 P + mvpolyCoeffSumDef_22 Q := by
  classical
  rw [coeff_sum_eq_of_mvpoly_lem_64 (P + Q) support_add, coeff_sum_eq_of_mvpoly_lem_64 P Finset.subset_union_left,
    coeff_sum_eq_of_mvpoly_lem_64 Q Finset.subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem sum_le_of_mvpoly_finset_lem_10 {σ ι : Type} (s : Finset ι) (P : ι → MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (∑ i ∈ s, P i) ≤ ∑ i ∈ s, mvpolyCoeffSumDef_22 (P i) :=
  Finset.le_sum_of_subadditive mvpolyCoeffSumDef_22 (by simp [mvpolyCoeffSumDef_22]) le_of_mvpoly_lem_175 s P

private theorem aux_le_lem_10512 {σ : Type} (a : σ →₀ ℕ) (r : ℤ) :
    mvpolyCoeffSumDef_22 (monomial a r) ≤ r.natAbs := by
  classical
  exact ((coeff_sum_eq_of_mvpoly_lem_64 _ support_monomial_subset).trans (by simp [coeff_monomial])).le

private theorem le_of_mvpoly_lem_62 {σ : Type} (P Q : MvPolynomial σ ℤ) :
    mvpolyCoeffSumDef_22 (P * Q) ≤ mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by
  calc mvpolyCoeffSumDef_22 (P * Q) = mvpolyCoeffSumDef_22 (∑ a ∈ P.support, ∑ b ∈ Q.support,
        monomial a (P.coeff a) * monomial b (Q.coeff b)) := by
          conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
    _ ≤ ∑ a ∈ P.support, ∑ b ∈ Q.support, (P.coeff a).natAbs * (Q.coeff b).natAbs := by
          refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          refine (sum_le_of_mvpoly_finset_lem_10 _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [monomial_mul_monomial]
          exact (aux_le_lem_10512 _ _).trans_eq (Int.natAbs_mul _ _)
    _ = mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 Q := by rw [mvpolyCoeffSumDef_22, mvpolyCoeffSumDef_22, Finset.sum_mul_sum]

private theorem le_of_mvpoly_lem_65 {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ) :
    mvpolyCoeffSumDef_22 (P ^ n) ≤ mvpolyCoeffSumDef_22 P ^ n := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, ← C_1, C_apply]
    exact aux_le_lem_10512 _ _
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (le_of_mvpoly_lem_62 _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem aux_sym_6714 {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g')
    (hP : aux_sym_388 g P) : aux_sym_388 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right two_pos h)⟩

private theorem aux_sym_413 {σ : Type} (g : ℕ) : aux_sym_388 g (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, le_trans ?_ Nat.one_le_two_pow⟩
  change mvpolyCoeffSumDef_22 (1 : MvPolynomial σ ℤ) ≤ 1
  rw [← C_1, C_apply]
  exact aux_le_lem_10512 _ _

private theorem of_mvpoly_lem_456 {σ : Type} {g n : ℕ} {P Q : MvPolynomial σ ℤ} (hP : aux_sym_388 g P)
    (hQ : aux_sym_388 g Q) (hn : n ≤ g) : aux_sym_388 (g * g + g) (P * Q ^ n) := by
  have hng : n * g ≤ g * g := Nat.mul_le_mul_right g hn
  refine ⟨(totalDegree_mul _ _).trans ?_, (le_of_mvpoly_lem_62 _ _).trans ?_⟩
  · linarith [hP.1, (totalDegree_pow Q n).trans (Nat.mul_le_mul hn hQ.1)]
  · calc mvpolyCoeffSumDef_22 P * mvpolyCoeffSumDef_22 (Q ^ n) ≤ 2 ^ g * (2 ^ g) ^ n :=
          Nat.mul_le_mul hP.2 ((le_of_mvpoly_lem_65 Q n).trans (Nat.pow_le_pow_left hQ.2 n))
      _ ≤ 2 ^ (g * g + g) := by
          rw [← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right two_pos (by nlinarith)

private theorem coeff_of_mvpoly_option_lem_2 {σ : Type} {g : ℕ} {H : MvPolynomial (Option σ) ℤ}
    (hH : aux_sym_388 g H) (k : ℕ) : aux_sym_388 g ((optionEquivLeft ℤ σ H).coeff k) := by
  classical
  refine ⟨(totalDegree_coeff_optionEquivLeft_le ℤ σ H k).trans hH.1, le_trans ?_ hH.2⟩
  have hinj : Function.Injective (Finsupp.optionElim k : (σ →₀ ℕ) → Option σ →₀ ℕ) :=
    fun m m' h => Finsupp.ext fun i => by
      simpa using DFunLike.congr_fun h (some i)
  calc ∑ m ∈ ((optionEquivLeft ℤ σ H).coeff k).support,
        (((optionEquivLeft ℤ σ H).coeff k).coeff m).natAbs
      = ∑ n ∈ ((optionEquivLeft ℤ σ H).coeff k).support.image (Finsupp.optionElim k),
          (H.coeff n).natAbs := by
        rw [Finset.sum_image fun m _ m' _ h => hinj h]
        simp_rw [optionEquivLeft_coeff_coeff]
    _ ≤ ∑ n ∈ H.support, (H.coeff n).natAbs := by
        refine Finset.sum_le_sum_of_subset fun n hn => ?_
        obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hn
        rwa [mem_support_iff, ← optionEquivLeft_coeff_coeff, ← mem_support_iff]

private theorem aeval_eval_of_mvpoly_lem_8 {σ K : Type} [CommRing K] (y : σ → K) (x : K)
    (H : MvPolynomial (Option σ) ℤ) :
    (optionEquivLeft ℤ σ H).eval₂ (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom x =
      aeval (fun o => o.elim x y) H := by
  rw [AlgHom.toRingHom_eq_coe]
  induction H using MvPolynomial.induction_on with
  | C a => rw [optionEquivLeft_C, Polynomial.eval₂_C]; simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => cases i <;> simp [hp, optionEquivLeft_X_none, optionEquivLeft_X_some]

private theorem mvpoly_alg_hom_exists_of_intermediate_field_lem {σ K : Type} [Field K] [CharZero K] {y : σ → K}
    (hy : Function.Injective (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom) {x : K}
    (hx : x ∈ IntermediateField.adjoin ℚ (Set.range y)) (c : MvPolynomial σ ℤ)
    {W : Polynomial (MvPolynomial σ ℤ)} (hW : W.Monic)
    (hWx : W.eval₂ (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom
      ((aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom c * x) = 0) :
    ∃ q : MvPolynomial σ ℤ, (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom q =
      (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom c * x := by
  obtain ⟨φ, hφ⟩ : ∃ φ : FractionRing (MvPolynomial σ ℤ) →+* K,
      φ.comp (algebraMap _ _) = (aeval y : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom :=
    ⟨IsFractionRing.lift hy, RingHom.ext fun a =>
      IsFractionRing.lift_algebraMap (K := FractionRing (MvPolynomial σ ℤ)) hy a⟩
  obtain ⟨z, rfl⟩ : x ∈ φ.fieldRange := by
    refine (IntermediateField.adjoin_le_iff
      (T := φ.fieldRange.toIntermediateField fun r => ?_)).mpr ?_ hx
    · rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ r
    · rintro _ ⟨i, rfl⟩
      exact ⟨algebraMap _ _ (X i), (RingHom.congr_fun hφ (X i)).trans (aeval_X y i)⟩
  have hint : IsIntegral (MvPolynomial σ ℤ) (algebraMap _ (FractionRing _) c * z) := by
    refine ⟨W, hW, φ.injective ?_⟩
    rw [Polynomial.hom_eval₂, hφ, map_mul, ← RingHom.comp_apply φ, hφ, hWx, map_zero]
  obtain ⟨q, hq⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  refine ⟨q, ?_⟩
  rw [← hφ, RingHom.comp_apply, hq, map_mul, ← RingHom.comp_apply φ]

theorem aux_lem_7071 : auxDef_7526 := by
  rintro G G' ⟨⟨hmono, h_step_47766⟩, hG'⟩ aux_sym_5102 E g x hcard hx ⟨H, h_step_8519, h_step_44158, h_step_39941⟩
  set f : MvPolynomial E.τ ℤ →+* E.K := (aeval E.y : MvPolynomial E.τ ℤ →ₐ[ℤ] E.K).toRingHom
  have hf : Function.Injective f := algebraicIndependent_iff_injective_aeval.mp
    (E.indep.restrictScalars (R := ℤ) (K := ℚ) (algebraMap ℤ ℚ).injective_int)
  set W := optionEquivLeft ℤ E.τ H
  have h_step_30850 : W ≠ 0 := (optionEquivLeft ℤ E.τ).injective.ne h_step_8519 |>.trans_eq (map_zero _)
  have hWx : W.eval₂ f x = 0 := (aeval_eval_of_mvpoly_lem_8 E.y x H).trans h_step_39941
  have aux_sym_4448 : W.natDegree ≤ g :=
    (natDegree_optionEquivLeft ℤ H).trans_le ((degreeOf_le_totalDegree H none).trans h_step_44158.1)
  have hd : 1 ≤ W.natDegree := by
    by_contra! h
    have h0 := Polynomial.eq_C_of_natDegree_eq_zero (Nat.lt_one_iff.mp h)
    rw [h0, Polynomial.eval₂_C] at hWx
    exact h_step_30850 (h0.trans (by rw [hf (hWx.trans f.map_zero.symm), map_zero]))
  set c := W.leadingCoeff
  have hc : c ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h_step_30850
  have h_step_5619 : W.integralNormalization.eval₂ f (f c * x) = 0 := by
    rw [Polynomial.integralNormalization_eval₂_leadingCoeff_mul hd, hWx, mul_zero]
  obtain ⟨q, hfq⟩ :=
    mvpoly_alg_hom_exists_of_intermediate_field_lem hf hx c (Polynomial.monic_integralNormalization h_step_30850) h_step_5619
  have aux_sym_2439 : W.integralNormalization.eval q = 0 :=
    hf (by rw [← Polynomial.eval₂_hom, hfq, h_step_5619, map_zero])
  have hcg : aux_sym_388 g c := coeff_of_mvpoly_option_lem_2 h_step_44158 _
  have aux_sym_7917 : AuxNs4315 (g * g + g) W.integralNormalization := by
    refine ⟨Polynomial.natDegree_integralNormalization.trans_le (aux_sym_4448.trans (Nat.le_add_left _ _)),
      fun i => ?_⟩
    rw [Polynomial.integralNormalization_coeff]
    split_ifs
    · exact aux_sym_413 _
    · exact of_mvpoly_lem_456 (coeff_of_mvpoly_option_lem_2 h_step_44158 i) hcg
        ((Nat.sub_le _ _).trans ((Nat.sub_le _ _).trans aux_sym_4448))
  have hqb := aux_sym_5102 (g * g + g) E.τ W.integralNormalization q (hcard.trans (Nat.le_add_left _ _))
    (Polynomial.monic_integralNormalization h_step_30850) aux_sym_7917 aux_sym_2439
  have h_step_47354 : g * g + g ≤ G g :=
    calc g * g + g ≤ (g + 2) ^ 2 := by nlinarith
      _ ≤ (g + 2) ^ (g + 2) := Nat.pow_le_pow_right (by omega) (by omega)
      _ ≤ G g := h_step_47766 g
  have h_step_25556 := hmono.monotone_iterate_of_le_map ((Nat.le_add_left g (g * g)).trans h_step_47354)
  refine ⟨q, c, aux_sym_6714 ?_ hqb, aux_sym_6714 ?_ hcg, fun h => hc (hf ?_), ?_⟩
  · exact (hmono h_step_47354).trans ((h_step_25556 (show 2 ≤ 99 by norm_num)).trans (hG' g))
  · exact (Nat.le_add_left g (g * g)).trans
      (h_step_47354.trans ((h_step_25556 (show 1 ≤ 99 by norm_num)).trans (hG' g)))
  · exact h.trans f.map_zero.symm
  · exact hfq.symm

end aux_sym_5167.V.aux_sym_7037.AuxNs32
