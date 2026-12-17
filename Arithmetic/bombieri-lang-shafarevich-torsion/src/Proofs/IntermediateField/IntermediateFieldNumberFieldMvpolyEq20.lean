module

public import Proofs.IntermediateField.IntermediateFieldNumberFieldMvpoly45

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial Module

private theorem aeval_eq_of_mvpoly_complex_lem_15 {σ : Type*} {w : σ → ℕ} {m : ℕ} {P : MvPolynomial σ ℤ}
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

private theorem aeval_eq_zero_of_mvpoly_ideal_lem_2 {σ : Type*} (w : σ → ℕ) (I : Ideal (MvPolynomial σ ℤ))
    (hI : ∀ G ∈ I, ∀ m, weightedHomogeneousComponent w m G ∈ I) (z : σ → ℂ)
    (hz : ∀ G ∈ I, aeval z G = 0) (s : ℂ) {G : MvPolynomial σ ℤ} (hG : G ∈ I) :
    aeval (fun v => s ^ w v * z v) G = 0 := by
  rw [← sum_weightedHomogeneousComponent w G,
    finsum_eq_sum _ (weightedHomogeneousComponent_finsupp G), map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [aeval_eq_of_mvpoly_complex_lem_15 (weightedHomogeneousComponent_isWeightedHomogeneous m G),
    hz _ (hI G hG m), mul_zero]

private theorem aeval_of_mvpoly_lem_11 {σ A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
    (z : σ → A) (P : MvPolynomial σ ℤ) : φ (aeval z P) = aeval (φ ∘ z) P := by
  change φ (eval₂ (algebraMap ℤ A) z P) = eval₂ (algebraMap ℤ B) (φ ∘ z) P
  rw [eval₂_comp_left, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]

private theorem intermediate_field_finrank_le_of_poly_lem_4 {K E ι : Type*} [Field K] [Field E] [Algebra K E]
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

private theorem computable_lem_485 : Computable fun N : ℕ => (N + 1) ^ N :=
  ((Primrec₂.unpaired'.1 Nat.Primrec.pow).comp Primrec.succ Primrec.id).to_comp

theorem aux_lem_8987 : computableDef_121 := by
  refine ⟨fun N => (N + 1) ^ N, computable_lem_485, ?_⟩
  intro 𝒞 g M N hT hS
  obtain ⟨-, aux_sym_7857, aux_sym_3847, value, c, hc, H⟩ := hT
  obtain ⟨-, q, -, -, -, hq, -, hη, -⟩ := hS
  have hqm : ∀ j, (q j).Monic := fun j => (hq j).1
  have h_step_22709 : ∀ j, (q j).eval₂ (rename Sum.inl).toRingHom (X (.inr j)) ∈ 𝒞.I := fun j => (hq j).2.1
  have h_step_8192 : ∀ j, (q j).natDegree ≤ N := fun j => (hq j).2.2.1
  rintro τ hτ ⟨f₀, hf₀⟩ L _ _ i y ⟨h_step_50811, h_step_52256⟩
  obtain ⟨hrel, ⟨α, hα⟩, -, hW⟩ := H τ hτ
  have hθ : matrixComplexDef_138 M τ ≠ 0 := by
    intro h0
    apply hf₀
    refine Matrix.det_eq_zero_of_column_eq_zero none fun s => ?_
    simp [h0]
  have h_step_18868 : h_step_50811 ≠ 0 := by
    rintro rfl
    exact hθ (by rw [h_step_52256, zero_smul])
  have hy0 : y ≠ 0 := by
    rintro rfl
    apply hθ
    rw [h_step_52256]
    ext
    simp
  obtain ⟨aux_sym_9445, hzs⟩ : ∃ aux_sym_9445 : 𝒞.θ ⊕ 𝒞.η → ℂ, aux_sym_9445 = fun u =>
      h_step_50811⁻¹ ^ Sum.elim (fun _ => 1) 𝒞.wt u * 𝒞.matrixComplexDef_16 aux_sym_7857 (fun j => value j τ) τ u := ⟨_, rfl⟩
  have h_step_17252 : aux_sym_9445 ∘ Sum.inl = i ∘ (y ∘ aux_sym_7857) := by
    funext a
    rw [hzs]
    simp only [Function.comp_apply, Sum.elim_inl, pow_one, Cone.matrixComplexDef_16, h_step_52256, Pi.smul_apply,
      smul_eq_mul]
    exact inv_mul_cancel_left₀ h_step_18868 _
  have h_step_16724 : ∀ G ∈ 𝒞.I, aeval aux_sym_9445 G = 0 := fun G hG => by
    rw [hzs]
    exact aeval_eq_zero_of_mvpoly_ideal_lem_2 _ 𝒞.I 𝒞.aux_sym_6678 _ hrel _ hG
  have h_step_40335 : aeval aux_sym_9445 (𝒞.Δ α) ≠ 0 := by
    obtain ⟨m, hm⟩ := 𝒞.fld_2181 α
    rw [hzs, aeval_eq_of_mvpoly_complex_lem_15 hm]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero h_step_18868)) hα
  have h_step_18403 : ∀ f, aeval aux_sym_9445 (𝒞.W f) = h_step_50811⁻¹ ^ 𝒞.k₁ * (c * auxDef_8630 M τ (aux_sym_3847 f)) := fun f => by
    rw [hzs, aeval_eq_of_mvpoly_complex_lem_15 (𝒞.fld_2844 f), hW f]
  let _ : Algebra L ℂ := i.toAlgebra
  have h_step_36023 : (aeval (R := ℤ) aux_sym_9445).toRingHom.comp (rename Sum.inl).toRingHom =
      i.comp (aeval (R := ℤ) (y ∘ aux_sym_7857)).toRingHom := by
    refine RingHom.ext fun P => ?_
    change aeval aux_sym_9445 (rename Sum.inl P) = i (aeval (y ∘ aux_sym_7857) P)
    rw [aeval_rename, aeval_of_mvpoly_lem_11, h_step_17252]
  have aux_sym_5102 : ∀ j, Polynomial.aeval (aux_sym_9445 (Sum.inr j))
      ((q j).map (aeval (R := ℤ) (y ∘ aux_sym_7857)).toRingHom) = 0 := by
    intro j
    have h1 : (aeval (R := ℤ) aux_sym_9445).toRingHom
        ((q j).eval₂ (rename Sum.inl).toRingHom (X (Sum.inr j))) = 0 := h_step_16724 _ (h_step_22709 j)
    rw [Polynomial.hom_eval₂, h_step_36023] at h1
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X] at h1
    exact h1
  let L' := IntermediateField.adjoin L (Set.range fun j => aux_sym_9445 (Sum.inr j))
  have : FiniteDimensional L L' := IntermediateField.finiteDimensional_adjoin
    (by rintro _ ⟨j, rfl⟩; exact ⟨_, (hqm j).map _, by rw [← Polynomial.aeval_def]; exact aux_sym_5102 j⟩)
  have : NumberField L' := NumberField.of_module_finite L L'
  let i' : L' →+* ℂ := L'.val.toRingHom
  let y' : 𝒞.η → L' := fun j => ⟨aux_sym_9445 (Sum.inr j), IntermediateField.subset_adjoin L _ ⟨j, rfl⟩⟩
  have aux_sym_2202 : i' ∘ 𝒞.aux_sym_1161 (y ∘ aux_sym_7857) y' = aux_sym_9445 := by
    funext u
    rcases u with a | j
    · exact (congrFun h_step_17252 a).symm
    · rfl
  refine ⟨L', inferInstance, inferInstance, inferInstance, i', aux_sym_7857, aux_sym_3847, y', c * h_step_50811⁻¹ ^ 𝒞.k₁,
    rfl, ?_, mul_ne_zero hc (pow_ne_zero _ (inv_ne_zero h_step_18868)), hy0, ?_, ⟨α, ?_⟩, ?_⟩
  · have hL := intermediate_field_finrank_le_of_poly_lem_4 (K := L) (fun j => aux_sym_9445 (Sum.inr j))
      (fun j => (q j).natDegree)
      (fun j => ⟨_, (hqm j).map _, Polynomial.natDegree_map_le, aux_sym_5102 j⟩) Finset.univ
    rw [Finset.coe_univ, Set.image_univ] at hL
    refine hL.trans ((Finset.prod_le_pow_card _ _ (N + 1)
      fun j _ => (h_step_8192 j).trans N.le_succ).trans ?_)
    rw [Finset.card_univ]
    exact Nat.pow_le_pow_right N.succ_pos hη
  · intro G hG
    refine (map_eq_zero_iff i' i'.injective).mp ?_
    rw [aeval_of_mvpoly_lem_11, aux_sym_2202]
    exact h_step_16724 G hG
  · intro h
    apply h_step_40335
    rw [← aux_sym_2202, ← aeval_of_mvpoly_lem_11, h, map_zero]
  · intro f
    rw [aeval_of_mvpoly_lem_11, aux_sym_2202, h_step_18403 f]
    ring

end aux_sym_5167.aux_sym_6953
