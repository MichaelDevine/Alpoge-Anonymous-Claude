module
public import Proofs.ArtinGalois.ArtinGaloisNs3096PrimePrime

@[expose] public section

noncomputable section
namespace Arithmetic2.V.ArtinGaloisNs3096

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def artinGaloisDef_1490 : IntermediateField ℚ K where
  carrier := {z | ∃ a b : MvPolynomial (γ ⊕ ι) ℤ, abelianHeightsDef_36 c x b ≠ 0 ∧ abelianHeightsDef_36 c x b * z = abelianHeightsDef_36 c x a}
  mul_mem' := by
    rintro z z' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_mul, map_mul]
    linear_combination (abelianHeightsDef_36 c x b' * z') * h + abelianHeightsDef_36 c x a * h'
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro z z' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul]
    linear_combination abelianHeightsDef_36 c x b' * h + abelianHeightsDef_36 c x b * h'
  zero_mem' := ⟨0, 1, by simp, by simp⟩
  algebraMap_mem' := by
    intro r
    refine ⟨(r.num : MvPolynomial (γ ⊕ ι) ℤ), (r.den : MvPolynomial (γ ⊕ ι) ℤ), ?_, ?_⟩
    · rw [map_natCast]
      exact Nat.cast_ne_zero.2 r.den_nz
    · rw [map_natCast, map_intCast, eq_ratCast, Rat.cast_def]
      have : (r.den : K) ≠ 0 := Nat.cast_ne_zero.2 r.den_nz
      field_simp
  inv_mem' := by
    rintro z ⟨a, b, hb, h⟩
    by_cases hz : z = 0
    · exact ⟨0, 1, by simp, by simp [hz]⟩
    · have ha : abelianHeightsDef_36 c x a ≠ 0 := by rw [← h]; exact mul_ne_zero hb hz
      refine ⟨b, a, ha, ?_⟩
      rw [← h]
      field_simp

theorem artin_galois_iff_lem_90 {z : K} :
    z ∈ artinGaloisDef_1490 c x ↔ ∃ a b, abelianHeightsDef_36 c x b ≠ 0 ∧ abelianHeightsDef_36 c x b * z = abelianHeightsDef_36 c x a :=
  Iff.rfl

theorem artin_galois_exists_lem_400 {z : K} (hz : z ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) :
    ∃ a b, abelianHeightsDef_36 c x b ≠ 0 ∧ abelianHeightsDef_36 c x b * z = abelianHeightsDef_36 c x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) ≤ artinGaloisDef_1490 c x := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (artin_galois_iff_lem_90 c x).2 ⟨MvPolynomial.X i, 1, by simp, by simp [abelianHeightsDef_36]⟩
  exact (artin_galois_iff_lem_90 c x).1 (hle hz)

theorem artin_galois_mem_of_mvpoly_poly_lem_42 (b : MvPolynomial (γ ⊕ ι) ℤ) :
    abelianHeightsDef_36 c x b ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) := by
  induction b using MvPolynomial.induction_on with
  | C n => simp [abelianHeightsDef_36]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    have hi : abelianHeightsDef_36 c x (MvPolynomial.X i) = Sum.elim c x i := by simp [abelianHeightsDef_36]
    exact mul_mem hp (hi ▸ IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))

theorem mvpoly_poly_exists_of_coeff_lem_2 (p : Polynomial K)
    (hp : ∀ k, ∃ a b, abelianHeightsDef_36 c x b ≠ 0 ∧ abelianHeightsDef_36 c x b * p.coeff k = abelianHeightsDef_36 c x a) :
    ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), abelianHeightsDef_36 c x q ≠ 0 ∧
      a.map (abelianHeightsDef_36 c x) = Polynomial.C (abelianHeightsDef_36 c x q) * p := by
  have key : ∀ s : Finset ℕ, ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      abelianHeightsDef_36 c x q ≠ 0 ∧
        a.map (abelianHeightsDef_36 c x) = Polynomial.C (abelianHeightsDef_36 c x q) * ∑ i ∈ s, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, by simp, by simp⟩
    | insert j s hj ih =>
      obtain ⟨q, a, hq, ha⟩ := ih
      obtain ⟨derivMvpolyPolyDef_2, norm_exists_lem_166, hbj, hj'⟩ := hp j
      refine ⟨q * norm_exists_lem_166, Polynomial.C norm_exists_lem_166 * a + Polynomial.C (q * derivMvpolyPolyDef_2) * Polynomial.X ^ j,
        by rw [map_mul]; exact mul_ne_zero hq hbj, ?_⟩
      rw [Finset.sum_insert hj]
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, ha,
        map_mul]
      rw [← hj']
      simp only [map_mul]
      ring
  obtain ⟨q, a, hq, ha⟩ := key p.support
  exact ⟨q, a, hq, by rw [ha, ← p.as_sum_support_C_mul_X_pow]⟩

omit [CharZero K] in
theorem artin_galois_eq_of_mvpoly_poly_lem_180 (t : K) (b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyDef_1352 c x t b = (b.map (abelianHeightsDef_36 c x)).eval t := by
  unfold mvpolyPolyDef_1352
  rw [Polynomial.eval_map]

theorem artin_galois_eq_lem_7176 : MvpolyPolyDerivStruct28 := by
  intro K _ _ γ ι c x hfin
  set L := IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) with hL
  have := hfin
  have zmodDef_48 : ∀ z : L, ∃ a b, abelianHeightsDef_36 c x b ≠ 0 ∧ abelianHeightsDef_36 c x b * (z : K) = abelianHeightsDef_36 c x a :=
    fun z => artin_galois_exists_lem_400 c x z.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L K
  have h_step_hyp_23726 : IsIntegral L α := IsIntegral.of_finite L α
  have h_step_hyp_18768 : (minpoly L α).Monic := minpoly.monic h_step_hyp_23726
  set injDef_44 := (minpoly L α).map (algebraMap L K) with h_nat_deg_hyp_70
  have h_step_hyp_40414 : injDef_44.Monic := h_step_hyp_18768.map _
  obtain ⟨q, a, hq, ha⟩ := mvpoly_poly_exists_of_coeff_lem_2 c x injDef_44 (fun k => by rw [h_nat_deg_hyp_70, Polynomial.coeff_map]; exact zmodDef_48 _)
  set d := abelianHeightsDef_36 c x q with hd
  set θ := d * α with hθ
  have hlift : injDef_44.scaleRoots d ∈ Polynomial.lifts (abelianHeightsDef_36 c x) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_or_ge i injDef_44.natDegree with hi | hi
    · obtain ⟨j, hj⟩ : ∃ j, injDef_44.natDegree - i = j + 1 := ⟨injDef_44.natDegree - i - 1, by omega⟩
      refine ⟨a.coeff i * q ^ j, ?_⟩
      rw [hj, map_mul, map_pow, ← Polynomial.coeff_map, ha, Polynomial.coeff_C_mul, pow_succ, ← hd]
      ring
    · rcases hi.eq_or_lt with hi | hi
      · refine ⟨1, ?_⟩
        rw [← hi, Nat.sub_self, pow_zero, mul_one, h_step_hyp_40414.coeff_natDegree, map_one]
      · refine ⟨0, ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul, map_zero]
  have h_poly_eq_hyp_2 : (injDef_44.scaleRoots d).Monic := (Polynomial.monic_scaleRoots_iff d).2 h_step_hyp_40414
  obtain ⟨W, h_step_hyp_26004, h_tot_deg_le_hyp, h_step_hyp_21126⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift h_poly_eq_hyp_2
  have h_step_hyp_40052 : W.Monic := h_step_hyp_21126
  have witt_subspace_prop_of_mvpoly_poly_lem_138 : mvpolyPolyDef_1352 c x θ W = 0 := by
    rw [artin_galois_eq_of_mvpoly_poly_lem_180, h_step_hyp_26004]
    have h := Polynomial.scaleRoots_eval₂_mul (p := injDef_44) (RingHom.id K) α d
    simp only [RingHom.id_apply] at h
    change Polynomial.eval (d * α) (injDef_44.scaleRoots d) = 0
    rw [show Polynomial.eval (d * α) (injDef_44.scaleRoots d) = Polynomial.eval₂ (RingHom.id K) (d * α) (injDef_44.scaleRoots d)
      from rfl, h]
    rw [show Polynomial.eval₂ (RingHom.id K) α injDef_44 = injDef_44.eval α from rfl, h_nat_deg_hyp_70, Polynomial.eval_map,
      ← Polynomial.aeval_def, minpoly.aeval, mul_zero]
  have h_finrank_le_hyp_120 : d⁻¹ ∈ L := inv_mem (artin_galois_mem_of_mvpoly_poly_lem_42 c x q)
  have h_step_hyp_38708 : IntermediateField.adjoin L {θ} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have core_arithmetic_exists_lem_828 : d ≠ 0 := hq
    have h_step_hyp_16970 : α = algebraMap L K ⟨d⁻¹, h_finrank_le_hyp_120⟩ * θ := by
      change α = d⁻¹ * (d * α)
      field_simp
    rw [h_step_hyp_16970]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self L θ)
  have h_step_hyp_11984 : IsIntegral L θ := IsIntegral.of_finite L θ
  have IsPolyCoeffNatDegLePred6 : (minpoly L θ).natDegree = (minpoly L α).natDegree := by
    rw [← IntermediateField.adjoin.finrank h_step_hyp_11984, ← IntermediateField.adjoin.finrank h_step_hyp_23726, h_step_hyp_38708, hα]
  have h_deg_hyp_14 : W.degree = (minpoly L θ).degree := by
    rw [h_tot_deg_le_hyp, Polynomial.degree_scaleRoots, h_nat_deg_hyp_70, Polynomial.degree_map,
      Polynomial.degree_eq_natDegree (minpoly.ne_zero h_step_hyp_23726), Polynomial.degree_eq_natDegree (minpoly.ne_zero h_step_hyp_11984),
      IsPolyCoeffNatDegLePred6]
  have artin_galois_exists_of_submodule_matrix_lem : IsMvpolyPolyPropPred4 c x θ W := by
    intro b hb h_mvpoly_poly_hyp_88 k
    have hbl : b.map (abelianHeightsDef_36 c x) ∈ Polynomial.lifts (algebraMap L K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, artin_galois_mem_of_mvpoly_poly_lem_42 c x _⟩, rfl⟩
    obtain ⟨bL, hbL⟩ := (Polynomial.mem_lifts _).1 hbl
    rw [← Polynomial.coeff_map, ← hbL]
    by_cases h0 : bL = 0
    · rw [h0, Polynomial.map_zero, Polynomial.coeff_zero]
    · exfalso
      have h_poly_hyp_10 : Polynomial.aeval θ bL = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hbL, ← artin_galois_eq_of_mvpoly_poly_lem_180, h_mvpoly_poly_hyp_88]
      have hle := minpoly.degree_le_of_ne_zero L θ h0 h_poly_hyp_10
      have h1 : bL.degree ≤ b.degree := by
        rw [← Polynomial.degree_map bL (algebraMap L K), hbL]
        exact Polynomial.degree_map_le
      exact lt_irrefl _ (hle.trans_lt (h1.trans_lt (hb.trans_eq h_deg_hyp_14)))
  refine ⟨θ, W, h_step_hyp_40052, witt_subspace_prop_of_mvpoly_poly_lem_138, ?_, artin_galois_exists_of_submodule_matrix_lem, ?_⟩
  ·
    intro diff_deriv_eq_lem_12
    have hN : 0 < W.natDegree := by
      rcases Nat.eq_zero_or_pos W.natDegree with h | h
      · exfalso
        have h1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero h_step_hyp_40052 h
        rw [h1, artin_galois_eq_of_mvpoly_poly_lem_180, Polynomial.map_one, Polynomial.eval_one] at witt_subspace_prop_of_mvpoly_poly_lem_138
        exact one_ne_zero witt_subspace_prop_of_mvpoly_poly_lem_138
      · exact h
    have hlt : (Polynomial.derivative W).degree < W.degree := Polynomial.degree_derivative_lt h_step_hyp_40052.ne_zero
    have h := artin_galois_exists_of_submodule_matrix_lem _ hlt diff_deriv_eq_lem_12 (W.natDegree - 1)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hN, h_step_hyp_40052.coeff_natDegree] at h
    rw [map_mul, map_one, one_mul, map_add, map_natCast, map_one] at h
    have coeff_ne_zero_of_val_lem : ((W.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (W.natDegree - 1)
    exact coeff_ne_zero_of_val_lem h
  ·
    intro y
    have hy : y ∈ IntermediateField.adjoin L {θ} := by rw [h_step_hyp_38708]; exact IntermediateField.mem_top
    have hy' : y ∈ Algebra.adjoin L {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_hyp_11984.isAlgebraic]
      exact hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hy'
    obtain ⟨q', a', hq', ha'⟩ := mvpoly_poly_exists_of_coeff_lem_2 c x (p.map (algebraMap L K))
      (fun k => by rw [Polynomial.coeff_map]; exact zmodDef_48 _)
    refine ⟨q', a', hq', ?_⟩
    rw [artin_galois_eq_of_mvpoly_poly_lem_180, ha', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      ← Polynomial.aeval_def]

end Arithmetic2.V.ArtinGaloisNs3096
