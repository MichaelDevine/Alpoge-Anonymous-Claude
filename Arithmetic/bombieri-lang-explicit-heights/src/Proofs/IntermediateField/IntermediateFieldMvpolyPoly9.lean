module
public import Proofs.IntermediateField.IntermediateFieldMvpolyPoly63

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs6735

variable {K : Type} [Field K] [CharZero K] {γ ι : Type} (c : γ → K) (x : ι → K)

def intermediateFieldMvpolyDef_2 : IntermediateField ℚ K where
  carrier := {z | ∃ a b : MvPolynomial (γ ⊕ ι) ℤ, aux_sym_636 c x b ≠ 0 ∧ aux_sym_636 c x b * z = aux_sym_636 c x a}
  mul_mem' := by
    rintro z z' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * a', b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_mul, map_mul]
    linear_combination (aux_sym_636 c x b' * z') * h + aux_sym_636 c x a * h'
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro z z' ⟨a, b, hb, h⟩ ⟨a', b', hb', h'⟩
    refine ⟨a * b' + a' * b, b * b', by rw [map_mul]; exact mul_ne_zero hb hb', ?_⟩
    rw [map_add, map_mul, map_mul, map_mul]
    linear_combination aux_sym_636 c x b' * h + aux_sym_636 c x b * h'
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
    · have ha : aux_sym_636 c x a ≠ 0 := by rw [← h]; exact mul_ne_zero hb hz
      refine ⟨b, a, ha, ?_⟩
      rw [← h]
      field_simp

theorem aux_iff_lem_270 {z : K} :
    z ∈ intermediateFieldMvpolyDef_2 c x ↔ ∃ a b, aux_sym_636 c x b ≠ 0 ∧ aux_sym_636 c x b * z = aux_sym_636 c x a :=
  Iff.rfl

theorem ne_zero_of_intermediate_field_lem {z : K} (hz : z ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim c x))) :
    ∃ a b, aux_sym_636 c x b ≠ 0 ∧ aux_sym_636 c x b * z = aux_sym_636 c x a := by
  have hle : IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) ≤ intermediateFieldMvpolyDef_2 c x := by
    rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact (aux_iff_lem_270 c x).2 ⟨MvPolynomial.X i, 1, by simp, by simp [aux_sym_636]⟩
  exact (aux_iff_lem_270 c x).1 (hle hz)

theorem intermediate_field_mem_of_mvpoly_lem (b : MvPolynomial (γ ⊕ ι) ℤ) :
    aux_sym_636 c x b ∈ IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) := by
  induction b using MvPolynomial.induction_on with
  | C n => simp [aux_sym_636]
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp =>
    rw [map_mul]
    have hi : aux_sym_636 c x (MvPolynomial.X i) = Sum.elim c x i := by simp [aux_sym_636]
    exact mul_mem hp (hi ▸ IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self i))

theorem aux_lem_5597 (p : Polynomial K)
    (hp : ∀ k, ∃ a b, aux_sym_636 c x b ≠ 0 ∧ aux_sym_636 c x b * p.coeff k = aux_sym_636 c x a) :
    ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)), aux_sym_636 c x q ≠ 0 ∧
      a.map (aux_sym_636 c x) = Polynomial.C (aux_sym_636 c x q) * p := by
  have key : ∀ s : Finset ℕ, ∃ (q : MvPolynomial (γ ⊕ ι) ℤ) (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)),
      aux_sym_636 c x q ≠ 0 ∧
        a.map (aux_sym_636 c x) = Polynomial.C (aux_sym_636 c x q) * ∑ i ∈ s, Polynomial.C (p.coeff i) * Polynomial.X ^ i := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, by simp, by simp⟩
    | insert j s hj ih =>
      obtain ⟨q, a, hq, ha⟩ := ih
      obtain ⟨aux_sym_10368, aux_sym_8152, hbj, hj'⟩ := hp j
      refine ⟨q * aux_sym_8152, Polynomial.C aux_sym_8152 * a + Polynomial.C (q * aux_sym_10368) * Polynomial.X ^ j,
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
theorem eval_eq_of_mvpoly_poly_lem_6 (t : K) (b : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) :
    mvpolyPolyEvalDef_14 c x t b = (b.map (aux_sym_636 c x)).eval t := by
  unfold mvpolyPolyEvalDef_14
  rw [Polynomial.eval_map]

theorem aux_lem_22983 : intermediateFieldMvpolyPolyDef_4 := by
  intro K _ _ γ ι c x hfin
  set L := IntermediateField.adjoin ℚ (Set.range (Sum.elim c x)) with hL
  have := hfin
  have aux_sym_1515 : ∀ z : L, ∃ a b, aux_sym_636 c x b ≠ 0 ∧ aux_sym_636 c x b * (z : K) = aux_sym_636 c x a :=
    fun z => ne_zero_of_intermediate_field_lem c x z.2
  obtain ⟨α, hα⟩ := Field.exists_primitive_element L K
  have h_step_21016 : IsIntegral L α := IsIntegral.of_finite L α
  have h_step_16576 : (minpoly L α).Monic := minpoly.monic h_step_21016
  set aux_sym_2718 := (minpoly L α).map (algebraMap L K) with h_step_50450
  have h_step_35675 : aux_sym_2718.Monic := h_step_16576.map _
  obtain ⟨q, a, hq, ha⟩ := aux_lem_5597 c x aux_sym_2718 (fun k => by rw [h_step_50450, Polynomial.coeff_map]; exact aux_sym_1515 _)
  set d := aux_sym_636 c x q with hd
  set θ := d * α with hθ
  have hlift : aux_sym_2718.scaleRoots d ∈ Polynomial.lifts (aux_sym_636 c x) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_scaleRoots]
    rcases lt_or_ge i aux_sym_2718.natDegree with hi | hi
    · obtain ⟨j, hj⟩ : ∃ j, aux_sym_2718.natDegree - i = j + 1 := ⟨aux_sym_2718.natDegree - i - 1, by omega⟩
      refine ⟨a.coeff i * q ^ j, ?_⟩
      rw [hj, map_mul, map_pow, ← Polynomial.coeff_map, ha, Polynomial.coeff_C_mul, pow_succ, ← hd]
      ring
    · rcases hi.eq_or_lt with hi | hi
      · refine ⟨1, ?_⟩
        rw [← hi, Nat.sub_self, pow_zero, mul_one, h_step_35675.coeff_natDegree, map_one]
      · refine ⟨0, ?_⟩
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hi, zero_mul, map_zero]
  have h_step_19210 : (aux_sym_2718.scaleRoots d).Monic := (Polynomial.monic_scaleRoots_iff d).2 h_step_35675
  obtain ⟨W, h_step_22991, h_step_16, h_step_18692⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift h_step_19210
  have h_step_35340 : W.Monic := h_step_18692
  have aux_sym_5102 : mvpolyPolyEvalDef_14 c x θ W = 0 := by
    rw [eval_eq_of_mvpoly_poly_lem_6, h_step_22991]
    have h := Polynomial.scaleRoots_eval₂_mul (p := aux_sym_2718) (RingHom.id K) α d
    simp only [RingHom.id_apply] at h
    change Polynomial.eval (d * α) (aux_sym_2718.scaleRoots d) = 0
    rw [show Polynomial.eval (d * α) (aux_sym_2718.scaleRoots d) = Polynomial.eval₂ (RingHom.id K) (d * α) (aux_sym_2718.scaleRoots d)
      from rfl, h]
    rw [show Polynomial.eval₂ (RingHom.id K) α aux_sym_2718 = aux_sym_2718.eval α from rfl, h_step_50450, Polynomial.eval_map,
      ← Polynomial.aeval_def, minpoly.aeval, mul_zero]
  have h_step_40507 : d⁻¹ ∈ L := inv_mem (intermediate_field_mem_of_mvpoly_lem c x q)
  have h_step_34185 : IntermediateField.adjoin L {θ} = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_simple_le_iff]
    have aux_sym_6653 : d ≠ 0 := hq
    have h_step_14959 : α = algebraMap L K ⟨d⁻¹, h_step_40507⟩ * θ := by
      change α = d⁻¹ * (d * α)
      field_simp
    rw [h_step_14959]
    exact mul_mem (IntermediateField.algebraMap_mem _ _) (IntermediateField.mem_adjoin_simple_self L θ)
  have h_step_10554 : IsIntegral L θ := IsIntegral.of_finite L θ
  have aux_sym_8921 : (minpoly L θ).natDegree = (minpoly L α).natDegree := by
    rw [← IntermediateField.adjoin.finrank h_step_10554, ← IntermediateField.adjoin.finrank h_step_21016, h_step_34185, hα]
  have h_step_31189 : W.degree = (minpoly L θ).degree := by
    rw [h_step_16, Polynomial.degree_scaleRoots, h_step_50450, Polynomial.degree_map,
      Polynomial.degree_eq_natDegree (minpoly.ne_zero h_step_21016), Polynomial.degree_eq_natDegree (minpoly.ne_zero h_step_10554),
      aux_sym_8921]
  have aux_sym_2099 : mvpolyPolyCoeffDef c x θ W := by
    intro b hb h_step_32751 k
    have hbl : b.map (aux_sym_636 c x) ∈ Polynomial.lifts (algebraMap L K) := by
      rw [Polynomial.lifts_iff_coeff_lifts]
      intro n
      rw [Polynomial.coeff_map]
      exact ⟨⟨_, intermediate_field_mem_of_mvpoly_lem c x _⟩, rfl⟩
    obtain ⟨bL, hbL⟩ := (Polynomial.mem_lifts _).1 hbl
    rw [← Polynomial.coeff_map, ← hbL]
    by_cases h0 : bL = 0
    · rw [h0, Polynomial.map_zero, Polynomial.coeff_zero]
    · exfalso
      have h_step_6557 : Polynomial.aeval θ bL = 0 := by
        rw [Polynomial.aeval_def, ← Polynomial.eval_map, hbL, ← eval_eq_of_mvpoly_poly_lem_6, h_step_32751]
      have hle := minpoly.degree_le_of_ne_zero L θ h0 h_step_6557
      have h1 : bL.degree ≤ b.degree := by
        rw [← Polynomial.degree_map bL (algebraMap L K), hbL]
        exact Polynomial.degree_map_le
      exact lt_irrefl _ (hle.trans_lt (h1.trans_lt (hb.trans_eq h_step_31189)))
  refine ⟨θ, W, h_step_35340, aux_sym_5102, ?_, aux_sym_2099, ?_⟩
  ·
    intro aux_sym_2511
    have hN : 0 < W.natDegree := by
      rcases Nat.eq_zero_or_pos W.natDegree with h | h
      · exfalso
        have h1 : W = 1 := Polynomial.eq_one_of_monic_natDegree_zero h_step_35340 h
        rw [h1, eval_eq_of_mvpoly_poly_lem_6, Polynomial.map_one, Polynomial.eval_one] at aux_sym_5102
        exact one_ne_zero aux_sym_5102
      · exact h
    have hlt : (Polynomial.derivative W).degree < W.degree := Polynomial.degree_derivative_lt h_step_35340.ne_zero
    have h := aux_sym_2099 _ hlt aux_sym_2511 (W.natDegree - 1)
    rw [Polynomial.coeff_derivative, Nat.sub_add_cancel hN, h_step_35340.coeff_natDegree] at h
    rw [map_mul, map_one, one_mul, map_add, map_natCast, map_one] at h
    have aux_sym_8036 : ((W.natDegree - 1 : ℕ) : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (W.natDegree - 1)
    exact aux_sym_8036 h
  ·
    intro y
    have hy : y ∈ IntermediateField.adjoin L {θ} := by rw [h_step_34185]; exact IntermediateField.mem_top
    have hy' : y ∈ Algebra.adjoin L {θ} := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic h_step_10554.isAlgebraic]
      exact hy
    rw [Algebra.adjoin_singleton_eq_range_aeval] at hy'
    obtain ⟨p, rfl⟩ := (AlgHom.mem_range _).1 hy'
    obtain ⟨q', a', hq', ha'⟩ := aux_lem_5597 c x (p.map (algebraMap L K))
      (fun k => by rw [Polynomial.coeff_map]; exact aux_sym_1515 _)
    refine ⟨q', a', hq', ?_⟩
    rw [eval_eq_of_mvpoly_poly_lem_6, ha', Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map,
      ← Polynomial.aeval_def]

end aux_sym_5167.V.AuxNs6735
