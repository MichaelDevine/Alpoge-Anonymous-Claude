import Proofs.NumberField.NumberFieldMvpolyPoly110
import Proofs.NumberField.NumberFieldPlaceMvpolyLe76

noncomputable section

namespace aux_sym_4781.AuxNs6255

open NumberField Polynomial Module aux_sym_4249 aux_sym_5167 aux_sym_5167.D

section
variable {F : Type} [Field F] [NumberField F]

private theorem place_finrank_le_lem_13 : Fintype.card (InfinitePlace F) ≤ finrank ℚ F := by
  rw [← Embeddings.card F ℂ]
  exact Fintype.card_le_of_surjective InfinitePlace.mk fun w => ⟨w.embedding, w.mk_embedding⟩

private theorem card_le_of_place_finset_lem (w : InfinitePlace F) (u : F) (s : Finset ℕ) :
    (s.filter fun j : ℕ => w (u + j) < 1 / 2).card ≤ 1 := by
  refine Finset.card_le_one.2 fun j₁ h₁ j₂ h₂ => ?_
  rw [Finset.mem_filter, ← w.norm_embedding_eq] at h₁ h₂
  have h : |(j₁ : ℝ) - j₂| < 1 := by
    have e : (((j₁ : ℝ) - j₂ : ℝ) : ℂ) = w.embedding (u + j₁) - w.embedding (u + j₂) := by
      simp
    rw [← Real.norm_eq_abs, ← Complex.norm_real, e]
    exact (norm_sub_le _ _).trans_lt (by linarith [h₁.2, h₂.2])
  rcases abs_sub_lt_iff.1 h with ⟨h1, h2⟩
  have aux_sym_8407 : j₁ < j₂ + 1 := by exact_mod_cast (by linarith : (j₁ : ℝ) < j₂ + 1)
  have aux_sym_6691 : j₂ < j₁ + 1 := by exact_mod_cast (by linarith : (j₂ : ℝ) < j₁ + 1)
  omega

theorem aux_lem_3381 (u : F) (q : F[X]) (hq : q ≠ 0) :
    ∃ j : ℕ, j ≤ finrank ℚ F + q.natDegree ∧ q.eval (-(j : F)) ≠ 0 ∧
      ∀ w : InfinitePlace F, 1 / 2 ≤ w (u + j) := by
  classical
  set S := Finset.range (finrank ℚ F + q.natDegree + 1)
  set B₁ := Finset.univ.biUnion fun w : InfinitePlace F => S.filter fun j : ℕ => w (u + j) < 1 / 2
  set B₂ := S.filter fun j : ℕ => q.eval (-(j : F)) = 0
  have h₁ : B₁.card ≤ finrank ℚ F :=
    (Finset.card_biUnion_le_card_mul _ _ 1 fun w _ => card_le_of_place_finset_lem w u S).trans <| by
      simpa using place_finrank_le_lem_13 (F := F)
  have h₂ : B₂.card ≤ q.natDegree := by
    refine le_trans ?_ ((Multiset.toFinset_card_le q.roots).trans (card_roots' q))
    refine Finset.card_le_card_of_injOn (fun j : ℕ => -(j : F)) (fun j hj => ?_) fun _ _ _ _ h => ?_
    · simpa [B₂, mem_roots hq] using (Finset.mem_filter.1 hj).2
    · simpa using h
  obtain ⟨j, h_step_47315, h_step_27973⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := B₁ ∪ B₂) (t := S) <| by
    rw [Finset.card_range]
    exact (Finset.card_union_le _ _).trans_lt (by omega)
  rw [Finset.mem_union, not_or] at h_step_27973
  refine ⟨j, Nat.lt_succ_iff.1 (Finset.mem_range.1 h_step_47315),
    fun h0 => h_step_27973.2 (Finset.mem_filter.2 ⟨h_step_47315, h0⟩), fun w => not_lt.1 fun hlt => ?_⟩
  exact h_step_27973.1 (Finset.mem_biUnion.2 ⟨w, Finset.mem_univ _, Finset.mem_filter.2 ⟨h_step_47315, hlt⟩⟩)

theorem log_le_of_place_mvpoly_lem {a N d : ℕ} (hd : finrank ℚ F = d)
    {aux_sym_5294 : (MvPolynomial (Fin 2) (𝓞 F))[X]} (hG : MvpolyPolyCoeffStruct2 a N aux_sym_5294) {L : ℝ} (hL : 0 ≤ L)
    (h_step_52494 : ∀ i e, Real.log (max 1 (house (((aux_sym_5294.coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (hDL : ∀ i e, Real.log (max 1 (house ((((derivative aux_sym_5294).coeff i).coeff e : 𝓞 F) : F))) ≤ L)
    (aux_sym_3145 : MvPolynomial.eval ![0, 1] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) ≠ 0)
    {t : F} (hz : MvPolynomial.eval ![1, t] (aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294))) =
      0)
    (hw : ∀ w : InfinitePlace F, w t ≤ 2) : aux_sym_4157.ht t ≤ auxDef_8448 a N d * (1 + L) +
      Real.log 2 := by
  have aux_sym_5060 : MvPolynomial.map (algebraMap (𝓞 F) F) (mvpolyNormDef aux_sym_5294 (derivative aux_sym_5294)) =
      aux_sym_81 (numberFieldMvpolyAlgHomDef_10 aux_sym_5294) (derivative (numberFieldMvpolyAlgHomDef_10 aux_sym_5294)) := by
    rw [derivative_map]
    exact aux_sym_4781.norm_of_poly_ring_hom_lem_2 (MvPolynomial.map (algebraMap (𝓞 F) F)) hG.monic (derivative aux_sym_5294)
  have h_step_1316 := aux_lem_19187 (of_mvpoly_lem_80 hG)
  have hh : (mvpolyNormDef aux_sym_5294 (derivative aux_sym_5294)).IsHomogeneous (N * (a * (N - 1))) :=
    of_mvpoly_ring_hom_lem_14 RingOfIntegers.coe_injective (by rw [aux_sym_5060]; exact h_step_1316)
  set P := MvPolynomial.aeval (![1, X] : Fin 2 → (𝓞 F)[X]) (mvpolyNormDef aux_sym_5294 (derivative aux_sym_5294))
  have h_step_26073 : Polynomial.aeval t P = 0 := by rw [mvpoly_poly_lem_27, aux_sym_5060]; exact hz
  have htop : P.coeff (N * (a * (N - 1))) ≠ 0 := by
    intro h0
    apply aux_sym_3145
    rw [mvpoly_coeff_eq_lem_21 h_step_1316, ← aux_sym_5060, ← mvpoly_eq_of_ring_hom_lem_14, coeff_map]
    exact (congrArg (algebraMap (𝓞 F) F) h0).trans (map_zero _)
  have hc0 : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.2 fun h => htop (by rw [h, coeff_zero])
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 (isIntegral_leadingCoeff_smul P t h_step_26073)
  rw [Algebra.smul_def] at hy
  have hlc : aux_sym_349.aux_sym_2211 P.leadingCoeff ≤ auxDef_8448 a N d * (1 + L) := by
    obtain h | ⟨e, he⟩ := aux_sym_3766 hh P.natDegree
    · exact absurd h hc0
    · unfold aux_sym_349.aux_sym_2211
      rw [leadingCoeff, show P.coeff P.natDegree = _ from he]
      exact number_field_mvpoly_le_lem_2 a N d F hd aux_sym_5294 (derivative aux_sym_5294) L hL hG
        ((natDegree_derivative_le _).trans (by rw [hG.natDegree_eq]; omega))
        (fun i => (coeff_of_mvpoly_lem_20 hG i).totalDegree_le.trans
          ((Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))) h_step_52494 hDL e
  linarith [log_le_of_place_lem_13 hc0 hy hw]

end

end aux_sym_4781.AuxNs6255
