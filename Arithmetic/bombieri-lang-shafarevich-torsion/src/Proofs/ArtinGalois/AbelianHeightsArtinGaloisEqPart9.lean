module

public import Proofs.AbelianHeights.LogHeightFinrankPart4

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial Module

private theorem artin_galois_eq_of_mvpoly_poly_lem_294 {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
    (hP : P.IsWeightedHomogeneous w m) (s : ℂ) (z : σ → ℂ) :
    aeval (fun v => s ^ w v * z v) P = s ^ m * aeval z P := by
  rw [aeval_def, aeval_def, eval₂_eq, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hw : Finsupp.weight w d = m := hP (mem_support_iff.mp hd)
  have h1 : ∏ i ∈ d.support, (s ^ w i * z i) ^ d i =
      s ^ Finsupp.weight w d * ∏ i ∈ d.support, z i ^ d i := by
    rw [Finsupp.weight_apply, Finsupp.sum, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [mul_pow, ← pow_mul, smul_eq_mul, mul_comm (d i)]
  rw [h1, hw]
  ring

private theorem artin_galois_eq_zero_of_mvpoly_poly_lem_44 {σ : Type*} (w : σ → ℕ) (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (z : σ → ℂ)
    (hz : ∀ G ∈ I, aeval z G = 0) (s : ℂ) {G : MvPolynomial σ ℤ} (hG : G ∈ I) :
    aeval (fun v => s ^ w v * z v) G = 0 := by
  rw [← sum_weightedHomogeneousComponent w G,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G), map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [artin_galois_eq_of_mvpoly_poly_lem_294 (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

private theorem polynomial_rings_eq_of_mvpoly_poly_lem_142 {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (z : σ → A) (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private theorem finrank_prod_le_of_poly_nat_deg_lem {K E ι : Type*} [Field K] [Field E] [Algebra K E]
    (v : ι → E) (d : ι → ℕ)
    (h : ∀ j, ∃ p : Polynomial K, p.Monic ∧ p.natDegree ≤ d j ∧ Polynomial.aeval (v j) p = 0)
    (s : Finset ι) : finrank K (IntermediateField.adjoin K (v '' s)) ≤ ∏ j ∈ s, d j := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
      IntermediateField.finrank_bot, Finset.prod_empty]
  | insert j s hj ih =>
    rw [Finset.coe_insert, Set.image_insert_eq, Set.insert_eq, IntermediateField.adjoin_union,
      Finset.prod_insert hj]
    refine (IntermediateField.finrank_sup_le _ _).trans (Nat.mul_le_mul ?_ ih)
    obtain ⟨p, hp, hpd, hpx⟩ := h j
    rw [IntermediateField.adjoin.finrank ⟨p, hp, by rwa [Polynomial.aeval_def] at hpx⟩]
    exact (Polynomial.natDegree_le_natDegree (minpoly.min K (v j) hp hpx)).trans hpd

private theorem artin_galois_eq_of_computable_lem_6 : Computable fun N : ℕ => (N + 1) ^ N :=
  ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp Primrec.succ Primrec.id).to_comp

theorem artin_galois_eq_lem_2746 : IsComputableExistsPred146 := by
  refine ⟨fun N => (N + 1) ^ N, artin_galois_eq_of_computable_lem_6, ?_⟩
  intro 𝒞 g M N hT hS
  obtain ⟨-, val_fld_4770, val_fld_2292, value, c, hc, H⟩ := hT
  obtain ⟨-, q, -, -, -, hq, -, hη, -⟩ := hS
  have hqm : ∀ j, (q j).Monic := fun j => (hq j).1
  have h_step_hyp_25696 : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ 𝒞.I := fun j => (hq j).2.1
  have h_step_hyp_9328 : ∀ j, (q j).natDegree ≤ N := fun j => (hq j).2.2.1
  rintro τ hτ ⟨f₀, hf₀⟩ L _ _ i y ⟨h_step_hyp_57402, h_le_hyp_14452⟩
  obtain ⟨hrel, ⟨α, hα⟩, -, hW⟩ := H τ hτ
  have hθ : matrixDef_668 M τ ≠ 0 := by
    intro h0
    apply hf₀
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have h_le_hyp_5262 : h_step_hyp_57402 ≠ 0 := by
    rintro rfl
    exact hθ (by rw [h_le_hyp_14452, zero_smul])
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hθ
    rw [h_le_hyp_14452]
    ext
    simp
  obtain ⟨IsSchemesCurvesNeZeroPred10, hzs⟩ : ∃ IsSchemesCurvesNeZeroPred10 : 𝒞.θ ⊕ 𝒞.η → ℂ, IsSchemesCurvesNeZeroPred10 = fun u =>
      h_step_hyp_57402⁻¹ ^ Sum.elim (fun _ => 1) 𝒞.wt u * 𝒞.matrixDef_90 val_fld_4770 (fun j => value j τ) τ u := ⟨_, rfl⟩
  have h_step_hyp_19496 : IsSchemesCurvesNeZeroPred10 ∘ Sum.inl = i ∘ (y ∘ val_fld_4770) := by
    funext a
    rw [hzs]
    simp only [Function.comp_apply, Sum.elim_inl, pow_one, Cone.matrixDef_90, h_le_hyp_14452, Pi.smul_apply,
      smul_eq_mul]
    exact inv_mul_cancel_left₀ h_le_hyp_5262 _
  have h_mem_hyp_1374 : ∀ G ∈ 𝒞.I, aeval IsSchemesCurvesNeZeroPred10 G = 0 := fun G hG => by
    rw [hzs]
    exact artin_galois_eq_zero_of_mvpoly_poly_lem_44 _ 𝒞.I 𝒞.IsMatrixLinearIffPred80 _ hrel _ hG
  have h_le_hyp_11266 : aeval IsSchemesCurvesNeZeroPred10 (𝒞.Δ α) ≠ 0 := by
    obtain ⟨m, hm⟩ := 𝒞.weighted_homog_exists_fld α
    rw [hzs, artin_galois_eq_of_mvpoly_poly_lem_294 hm]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_le_hyp_5262)) hα
  have h_step_hyp_20798 : ∀ f, aeval IsSchemesCurvesNeZeroPred10 (𝒞.W f) = h_step_hyp_57402⁻¹ ^ 𝒞.k₁ * (c * matrixDetMatrixDef_8 M τ (val_fld_2292 f)) := fun f => by
    rw [hzs, artin_galois_eq_of_mvpoly_poly_lem_294 (𝒞.weighted_homog_eq_fld f), hW f]
  let _ : Algebra L ℂ := i.toAlgebra
  have h_step_hyp_40776 : (aeval (R := ℤ) IsSchemesCurvesNeZeroPred10).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ val_fld_4770)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval IsSchemesCurvesNeZeroPred10 (rename Sum.inl P) = i (aeval (y ∘ val_fld_4770) P)
    rw [aeval_rename, polynomial_rings_eq_of_mvpoly_poly_lem_142, h_step_hyp_19496]
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : ∀ j, Polynomial.aeval (IsSchemesCurvesNeZeroPred10 (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ val_fld_4770)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) IsSchemesCurvesNeZeroPred10).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := h_mem_hyp_1374 _ (h_step_hyp_25696 j)
    rw [Polynomial.hom_eval₂, h_step_hyp_40776] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => IsSchemesCurvesNeZeroPred10 (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact witt_subspace_prop_of_mvpoly_poly_lem_138 j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : 𝒞.η → L' := fun j => ⟨IsSchemesCurvesNeZeroPred10 (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  have matrix_linear_exists_lem_288 : i' ∘ 𝒞.abelianHeightsDef_86 (y ∘ val_fld_4770) y' = IsSchemesCurvesNeZeroPred10 := by
    funext u
    rcases u with a | j
    · exact (congrFun h_step_hyp_19496 a).symm
    · rfl
  refine ⟨L', inferInstance, inferInstance, inferInstance, i', val_fld_4770, val_fld_2292, y', c * h_step_hyp_57402⁻¹ ^ 𝒞.k₁,
    rfl, ?_, mul_ne_zero hc (pow_ne_zero _ (inv_ne_zero h_le_hyp_5262)), hy0, ?_, ⟨α, ?_⟩, ?_⟩
  · have hL := finrank_prod_le_of_poly_nat_deg_lem (K := L) (fun j => IsSchemesCurvesNeZeroPred10 (Sum.inr j))
      (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, witt_subspace_prop_of_mvpoly_poly_lem_138 j⟩) Finset.univ
    rw [Finset.coe_univ, Set.image_univ] at hL
    refine hL.trans ((Finset.prod_le_pow_card _ _ (N + 1)
      fun j _ => (h_step_hyp_9328 j).trans N.le_succ).trans ?_)
    rw [Finset.card_univ]
    exact Nat.pow_le_pow_right N.succ_pos hη
  · intro G hG
    refine (map_eq_zero_iff i' i'.injective).mp ?_
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, matrix_linear_exists_lem_288]
    exact h_mem_hyp_1374 G hG
  · intro h
    apply h_le_hyp_11266
    rw [← matrix_linear_exists_lem_288, ← polynomial_rings_eq_of_mvpoly_poly_lem_142, h, map_zero]
  · intro f
    rw [polynomial_rings_eq_of_mvpoly_poly_lem_142, matrix_linear_exists_lem_288, h_step_hyp_20798 f]
    ring

end Arithmetic2.AbelianHeights
