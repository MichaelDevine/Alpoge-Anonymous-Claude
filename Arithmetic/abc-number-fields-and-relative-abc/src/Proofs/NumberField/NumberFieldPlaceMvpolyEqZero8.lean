import Proofs.NumberField.NumberFieldPlaceMvpoly146

noncomputable section
namespace aux_sym_5167.aux_sym_10058
open NumberField MvPolynomial

section Norm
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ)

private theorem aux_eq_zero_lem_2164 : house (0 : F) = 0 := by simp [house]

private theorem aux_eq_lem_12361 : house (1 : F) = 1 := by
  simpa using house_intCast (K := F) 1

private theorem aux_eq_lem_13341 (x : F) : house (-x) = house x := by simp [house]

private theorem exp_coeff_eq_of_mvpoly_lem_3 {η : MvPolynomial (Fin r) F} {s : Finset (Fin r →₀ ℕ)}
    (hs : η.support ⊆ s) :
    numberFieldMvpolyExpDef_6 ℓ η = ∑ μ ∈ s, house (η.coeff μ) * Real.exp (ℓ * μ.degree) := by
  unfold numberFieldMvpolyExpDef_6
  refine Finset.sum_subset hs fun μ _ hμ => ?_
  rw [notMem_support_iff.mp hμ, aux_eq_zero_lem_2164, zero_mul]

private theorem le_of_mvpoly_lem_58 (η : MvPolynomial (Fin r) F) : 0 ≤ numberFieldMvpolyExpDef_6 ℓ η :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (house_nonneg _) (Real.exp_pos _).le

private theorem mvpoly_eq_zero_lem_32 : numberFieldMvpolyExpDef_6 ℓ (0 : MvPolynomial (Fin r) F) = 0 := by
  simp [numberFieldMvpolyExpDef_6]

private theorem le_of_mvpoly_lem_89 (η η' : MvPolynomial (Fin r) F) :
    numberFieldMvpolyExpDef_6 ℓ (η + η') ≤ numberFieldMvpolyExpDef_6 ℓ η + numberFieldMvpolyExpDef_6 ℓ η' := by
  classical
  rw [exp_coeff_eq_of_mvpoly_lem_3 ℓ (s := η.support ∪ η'.support) support_add,
    exp_coeff_eq_of_mvpoly_lem_3 ℓ (s := η.support ∪ η'.support) Finset.subset_union_left,
    exp_coeff_eq_of_mvpoly_lem_3 ℓ (s := η.support ∪ η'.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun μ _ => ?_
  rw [show (η + η').coeff μ = η.coeff μ + η'.coeff μ from rfl, ← add_mul]
  exact mul_le_mul_of_nonneg_right (house_add_le _ _) (Real.exp_pos _).le

private theorem eq_of_mvpoly_lem_236 (η : MvPolynomial (Fin r) F) : numberFieldMvpolyExpDef_6 ℓ (-η) = numberFieldMvpolyExpDef_6 ℓ η := by
  simp [numberFieldMvpolyExpDef_6, aux_eq_lem_13341]

private theorem sum_le_of_mvpoly_finset_lem_20 {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    numberFieldMvpolyExpDef_6 ℓ (∑ i ∈ t, f i) ≤ ∑ i ∈ t, numberFieldMvpolyExpDef_6 ℓ (f i) := by
  classical
  refine Finset.induction_on t (by simp [mvpoly_eq_zero_lem_32]) ?_
  intro a t ha ih
  rw [Finset.sum_insert ha, Finset.sum_insert ha]
  exact (le_of_mvpoly_lem_89 ℓ _ _).trans (add_le_add le_rfl ih)

private theorem exp_eq_lem_51 (μ : Fin r →₀ ℕ) (c : F) :
    numberFieldMvpolyExpDef_6 ℓ (monomial μ c) = house c * Real.exp (ℓ * μ.degree) := by
  classical
  rw [exp_coeff_eq_of_mvpoly_lem_3 ℓ (s := {μ}) support_monomial_subset, Finset.sum_singleton, coeff_monomial]
  simp

private theorem le_of_mvpoly_lem_13 (η η' : MvPolynomial (Fin r) F) :
    numberFieldMvpolyExpDef_6 ℓ (η * η') ≤ numberFieldMvpolyExpDef_6 ℓ η * numberFieldMvpolyExpDef_6 ℓ η' := by
  have aux_sym_8200 : η * η' = ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
      monomial (μ + ν) (η.coeff μ * η'.coeff ν) := by
    conv_lhs => rw [η.as_sum, η'.as_sum]
    rw [Finset.sum_mul_sum]
    simp_rw [monomial_mul_monomial]
  calc numberFieldMvpolyExpDef_6 ℓ (η * η')
      ≤ ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
          numberFieldMvpolyExpDef_6 ℓ (monomial (μ + ν) (η.coeff μ * η'.coeff ν)) := by
        rw [aux_sym_8200]
        exact (sum_le_of_mvpoly_finset_lem_20 ℓ _ _).trans (Finset.sum_le_sum fun μ _ => sum_le_of_mvpoly_finset_lem_20 ℓ _ _)
    _ ≤ ∑ μ ∈ η.support, ∑ ν ∈ η'.support,
          house (η.coeff μ) * Real.exp (ℓ * μ.degree) *
            (house (η'.coeff ν) * Real.exp (ℓ * ν.degree)) := by
        refine Finset.sum_le_sum fun μ _ => Finset.sum_le_sum fun ν _ => ?_
        rw [exp_eq_lem_51, map_add, Nat.cast_add, mul_add, Real.exp_add]
        calc house (η.coeff μ * η'.coeff ν) * (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree))
            ≤ house (η.coeff μ) * house (η'.coeff ν) *
                (Real.exp (ℓ * μ.degree) * Real.exp (ℓ * ν.degree)) :=
              mul_le_mul_of_nonneg_right (house_mul_le _ _) (by positivity)
          _ = _ := by ring
    _ = numberFieldMvpolyExpDef_6 ℓ η * numberFieldMvpolyExpDef_6 ℓ η' := by rw [numberFieldMvpolyExpDef_6, numberFieldMvpolyExpDef_6, Finset.sum_mul_sum]

private theorem mvpoly_eq_lem_113 (c : F) : numberFieldMvpolyExpDef_6 ℓ (C c : MvPolynomial (Fin r) F) = house c := by
  rw [C_apply, exp_eq_lem_51]
  simp

private theorem mvpoly_exp_eq_lem (i : Fin r) : numberFieldMvpolyExpDef_6 ℓ (X i : MvPolynomial (Fin r) F) = Real.exp ℓ := by
  change numberFieldMvpolyExpDef_6 ℓ (monomial (Finsupp.single i 1) (1 : F)) = _
  rw [exp_eq_lem_51, Finsupp.degree_single, aux_eq_lem_12361]
  simp

private theorem mvpoly_eq_lem_35 : numberFieldMvpolyExpDef_6 ℓ (1 : MvPolynomial (Fin r) F) = 1 := by
  rw [← C_1, mvpoly_eq_lem_113, aux_eq_lem_12361]

private theorem le_of_mvpoly_lem_176 (η : MvPolynomial (Fin r) F) (n : ℕ) :
    numberFieldMvpolyExpDef_6 ℓ (η ^ n) ≤ numberFieldMvpolyExpDef_6 ℓ η ^ n := by
  induction n with
  | zero => simp [mvpoly_eq_lem_35]
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact (le_of_mvpoly_lem_13 ℓ _ _).trans (mul_le_mul_of_nonneg_right ih (le_of_mvpoly_lem_58 ℓ _))

private theorem prod_le_of_mvpoly_finset_lem {ι : Type} (t : Finset ι) (f : ι → MvPolynomial (Fin r) F) :
    numberFieldMvpolyExpDef_6 ℓ (∏ i ∈ t, f i) ≤ ∏ i ∈ t, numberFieldMvpolyExpDef_6 ℓ (f i) := by
  classical
  refine Finset.induction_on t (by simp [mvpoly_eq_lem_35]) ?_
  intro a t ha ih
  rw [Finset.prod_insert ha, Finset.prod_insert ha]
  exact (le_of_mvpoly_lem_13 ℓ _ _).trans (mul_le_mul_of_nonneg_left ih (le_of_mvpoly_lem_58 ℓ _))

private theorem aeval_le_of_mvpoly_lem_16 {p : MvPolynomial (Fin r) F} {z : Fin r → MvPolynomial (Fin r) F}
    {B ρ : ℝ} (hB : ∀ μ, house (p.coeff μ) ≤ B) (h_step_22640 : 0 ≤ ρ) (h_step_36804 : ρ ≤ 1)
    (hz : ∀ i, numberFieldMvpolyExpDef_6 ℓ (z i) ≤ ρ) (aux_sym_8921 : ∀ μ ∈ p.support, 2 ≤ μ.degree) :
    numberFieldMvpolyExpDef_6 ℓ (aeval z p) ≤ p.support.card * (B * ρ ^ 2) := by
  rw [aeval_def, eval₂_eq', algebraMap_eq]
  refine (sum_le_of_mvpoly_finset_lem_20 ℓ _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun μ hμ => ?_
  refine (le_of_mvpoly_lem_13 ℓ _ _).trans ?_
  rw [mvpoly_eq_lem_113]
  have aux_sym_8200 : numberFieldMvpolyExpDef_6 ℓ (∏ i, z i ^ μ i) ≤ ρ ^ 2 := by
    refine (prod_le_of_mvpoly_finset_lem ℓ _ _).trans ?_
    calc ∏ i, numberFieldMvpolyExpDef_6 ℓ (z i ^ μ i) ≤ ∏ i, ρ ^ μ i :=
          Finset.prod_le_prod₀ (fun i _ => le_of_mvpoly_lem_58 ℓ _) fun i _ =>
            (le_of_mvpoly_lem_176 ℓ _ _).trans (pow_le_pow_left₀ (le_of_mvpoly_lem_58 ℓ _) (hz i) _)
      _ = ρ ^ μ.degree := by rw [Finset.prod_pow_eq_pow_sum, Finsupp.degree_eq_sum]
      _ ≤ ρ ^ 2 := pow_le_pow_of_le_one h_step_22640 h_step_36804 (aux_sym_8921 μ hμ)
  exact mul_le_mul (hB μ) aux_sym_8200 (le_of_mvpoly_lem_58 ℓ _) ((house_nonneg _).trans (hB μ))

end Norm

private theorem aux_le_lem_8643 {R : Type} [CommRing R] {r m : ℕ} {p : MvPolynomial (Fin r) R}
    (hp : p.totalDegree < m) : (p.support.card : ℝ) ≤ (m : ℝ) ^ r := by
  have h : p.support.card ≤ (Fintype.piFinset fun _ : Fin r => Finset.range m).card := by
    refine Finset.card_le_card_of_injOn (fun μ => ⇑μ) (fun μ hμ => ?_)
      (fun μ _ ν _ hμν => DFunLike.coe_injective hμν)
    simp only [Finset.mem_coe, Fintype.mem_piFinset, Finset.mem_range]
    intro i
    have h1 : μ.degree ≤ p.totalDegree := le_totalDegree hμ
    exact (Finsupp.le_degree i μ).trans_lt (h1.trans_lt hp)
  simp only [Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] at h
  exact_mod_cast h

section Ideals
variable {F : Type} [Field F] {r : ℕ}

private theorem eq_zero_of_mvpoly_ideal_lem {p : MvPolynomial (Fin r) F}
    (hp : p ∈ Ideal.span (Set.range X)) : constantCoeff p = 0 := by
  have hle : Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ≤
      RingHom.ker constantCoeff := Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; simp)
  exact RingHom.mem_ker.1 (hle hp)

private theorem ideal_aeval_mem_of_mvpoly_lem {S : Type} [CommRing S] [Algebra F S] (z : Fin r → S)
    {p : MvPolynomial (Fin r) F} (hp : p ∈ Ideal.span (Set.range X)) :
    aeval z p ∈ Ideal.span (Set.range z) := by
  have h := Ideal.mem_map_of_mem (aeval z) hp
  rw [Ideal.map_span, ← Set.range_comp] at h
  simpa [Function.comp_def] using h

private theorem aeval_mem_of_mvpoly_lem_40 {S : Type} [CommRing S] [Algebra F S] (u v : Fin r → S)
    (q : MvPolynomial (Fin r) F) : aeval u q - aeval v q ∈ Ideal.span (Set.range (u - v)) := by
  rw [← Ideal.Quotient.eq, ← Ideal.Quotient.mkₐ_eq_mk F, comp_aeval_apply, comp_aeval_apply]
  refine congrArg (fun f => aeval f q) (funext fun i => ?_)
  rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq]
  exact Ideal.subset_span ⟨i, rfl⟩

private theorem ideal_aeval_mem_of_mvpoly_lem_2 {S : Type} [CommRing S] [Algebra F S] {I : Ideal S}
    (u v : Fin r → S) (hu : ∀ i, u i ∈ I) (aux_sym_6589 : ∀ i, v i ∈ I) {p : MvPolynomial (Fin r) F}
    (hp : p ∈ Ideal.span (Set.range X) ^ 2) :
    aeval u p - aeval v p ∈ I * Ideal.span (Set.range (u - v)) := by
  have hI : ∀ z : Fin r → S, (∀ i, z i ∈ I) → Ideal.span (Set.range z) ≤ I :=
    fun z hz => Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hz i)
  rw [sq] at hp
  refine Submodule.mul_induction_on
    (C := fun p => aeval u p - aeval v p ∈ I * Ideal.span (Set.range (u - v))) hp
    (fun a ha b hb => ?_) (fun a b ha hb => ?_)
  · have e : aeval u (a * b) - aeval v (a * b) =
        aeval u b * (aeval u a - aeval v a) + aeval v a * (aeval u b - aeval v b) := by
      simp only [map_mul]; ring
    rw [e]
    exact add_mem (Ideal.mul_mem_mul (hI u hu (ideal_aeval_mem_of_mvpoly_lem u hb)) (aeval_mem_of_mvpoly_lem_40 u v a))
      (Ideal.mul_mem_mul (hI v aux_sym_6589 (ideal_aeval_mem_of_mvpoly_lem v ha)) (aeval_mem_of_mvpoly_lem_40 u v b))
  · simpa only [map_add, add_sub_add_comm] using add_mem ha hb

private theorem mvpoly_ideal_mem_lem_19 {p : MvPolynomial (Fin r) F} (hp : AuxNs6423 2 p 0) :
    p ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ^ 2 := by
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun μ hμ => ?_
  have aux_sym_8921 : 2 ≤ μ.degree := by
    by_contra h
    exact (mem_support_iff.mp hμ) (by simpa using hp μ (by omega))
  rw [monomial_eq]
  refine Ideal.mul_mem_left _ _ ?_
  have hmem : μ.prod (fun n e => (X n : MvPolynomial (Fin r) F) ^ e) ∈
      Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) ^ μ.degree := by
    rw [Finsupp.degree_apply, ← Finset.prod_pow_eq_pow_sum]
    exact Ideal.prod_mem_prod fun i _ =>
      Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) _
  exact Ideal.pow_le_pow_right aux_sym_8921 hmem

private theorem le_of_ideal_lem_23 {S : Type} [CommRing S] {K M E : Ideal S} {m : ℕ}
    (h : E ≤ K ⊔ M * E) (hm : M ^ m ≤ K) : E ≤ K := by
  have key : ∀ k : ℕ, E ≤ K ⊔ M ^ k * E := by
    intro k
    induction k with
    | zero => rw [pow_zero, one_mul]; exact le_sup_right
    | succ k ih =>
      have h1 : M * E ≤ M * (K ⊔ M ^ k * E) := Ideal.mul_mono_right ih
      have h2 : M * (K ⊔ M ^ k * E) ≤ K ⊔ M ^ (k + 1) * E := by
        rw [Ideal.mul_sup, pow_succ', mul_assoc]
        exact sup_le_sup_right Ideal.mul_le_right _
      exact h.trans (sup_le le_sup_left (h1.trans h2))
  have h3 : M ^ m * E ≤ K := le_trans Ideal.mul_le_left hm
  exact (key m).trans (sup_le le_rfl h3)

private def mvpolyAevalDef_64 (i₁ i₂ : Fin r) (α : F) (h : Fin r → MvPolynomial (Fin r) F)
    (z : Fin r → MvPolynomial (Fin r) F) (i : Fin r) : MvPolynomial (Fin r) F :=
  if i = i₁ then C α⁻¹ * (X i₂ + aeval z (h i₂)) else -aeval z (h i)

private def mvpolyDef_153 (i₁ i₂ : Fin r) (α : F) (h : Fin r → MvPolynomial (Fin r) F) :
    ℕ → Fin r → MvPolynomial (Fin r) F
  | 0 => 0
  | k + 1 => mvpolyAevalDef_64 i₁ i₂ α h (mvpolyDef_153 i₁ i₂ α h k)

variable {i₁ i₂ : Fin r} {α : F} {h : Fin r → MvPolynomial (Fin r) F}

private theorem ideal_mem_of_mvpoly_lem_3 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {z : Fin r → MvPolynomial (Fin r) F} (hz : ∀ i, z i ∈ Ideal.span (Set.range X)) (i : Fin r) :
    mvpolyAevalDef_64 i₁ i₂ α h z i ∈ Ideal.span (Set.range X) := by
  have hM : ∀ j, aeval z (h j) ∈ Ideal.span (Set.range (X : Fin r → MvPolynomial (Fin r) F)) :=
    fun j => Ideal.span_le.2 (by rintro _ ⟨k, rfl⟩; exact hz k)
      (ideal_aeval_mem_of_mvpoly_lem z (Ideal.pow_le_self two_ne_zero (hh j)))
  unfold mvpolyAevalDef_64
  split_ifs
  · exact Ideal.mul_mem_left _ _ (add_mem (Ideal.subset_span ⟨i₂, rfl⟩) (hM i₂))
  · exact neg_mem (hM i)

private theorem ideal_mem_of_mvpoly_lem_9 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {u v : Fin r → MvPolynomial (Fin r) F} (hu : ∀ i, u i ∈ Ideal.span (Set.range X))
    (aux_sym_6589 : ∀ i, v i ∈ Ideal.span (Set.range X)) (i : Fin r) :
    mvpolyAevalDef_64 i₁ i₂ α h u i - mvpolyAevalDef_64 i₁ i₂ α h v i ∈
      Ideal.span (Set.range X) * Ideal.span (Set.range (u - v)) := by
  unfold mvpolyAevalDef_64
  split_ifs
  · rw [← mul_sub, add_sub_add_left_eq_sub]
    exact Ideal.mul_mem_left _ _ (ideal_aeval_mem_of_mvpoly_lem_2 u v hu aux_sym_6589 (hh i₂))
  · rw [show -aeval u (h i) - -aeval v (h i) = -(aeval u (h i) - aeval v (h i)) by ring]
    exact neg_mem (ideal_aeval_mem_of_mvpoly_lem_2 u v hu aux_sym_6589 (hh i))

private theorem ideal_mem_lem_36 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (k : ℕ) (i : Fin r) :
    mvpolyDef_153 i₁ i₂ α h k i ∈ Ideal.span (Set.range X) := by
  induction k generalizing i with
  | zero => simp [mvpolyDef_153]
  | succ k ih => exact ideal_mem_of_mvpoly_lem_3 hh ih i

private theorem ideal_mem_lem_20 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (k : ℕ) :
    ∀ i, mvpolyDef_153 i₁ i₂ α h k i - mvpolyDef_153 i₁ i₂ α h (k + 1) i ∈
      Ideal.span (Set.range X) ^ (k + 1) := by
  induction k with
  | zero =>
    intro i
    simp only [mvpolyDef_153, Pi.zero_apply, zero_sub, zero_add, pow_one]
    exact neg_mem (ideal_mem_of_mvpoly_lem_3 hh (fun _ => zero_mem _) i)
  | succ k ih =>
    intro i
    change mvpolyAevalDef_64 i₁ i₂ α h (mvpolyDef_153 i₁ i₂ α h k) i -
      mvpolyAevalDef_64 i₁ i₂ α h (mvpolyDef_153 i₁ i₂ α h (k + 1)) i ∈ _
    have h_step_26873 : Ideal.span (Set.range (mvpolyDef_153 i₁ i₂ α h k - mvpolyDef_153 i₁ i₂ α h (k + 1)))
        ≤ Ideal.span (Set.range X) ^ (k + 1) :=
      Ideal.span_le.2 (by rintro _ ⟨j, rfl⟩; exact ih j)
    rw [pow_succ']
    exact Ideal.mul_mono_right h_step_26873
      (ideal_mem_of_mvpoly_lem_9 hh (ideal_mem_lem_36 hh k) (ideal_mem_lem_36 hh (k + 1)) i)

private theorem aux_eq_lem_1745 (aux_sym_8036 : i₁ ≠ i₂) (hα : α ≠ 0) (k : ℕ) :
    C α * mvpolyDef_153 i₁ i₂ α h (k + 1) i₁ + mvpolyDef_153 i₁ i₂ α h (k + 1) i₂ = X i₂ := by
  change C α * mvpolyAevalDef_64 i₁ i₂ α h _ i₁ + mvpolyAevalDef_64 i₁ i₂ α h _ i₂ = X i₂
  simp only [mvpolyAevalDef_64, aux_sym_8036.symm, ↓reduceIte]
  rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hα, C_1, one_mul]
  ring

private theorem ideal_aeval_mem_lem_6 (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2) (m : ℕ)
    {i : Fin r} (hi : i ≠ i₁) :
    mvpolyDef_153 i₁ i₂ α h (m + 1) i + aeval (mvpolyDef_153 i₁ i₂ α h (m + 1)) (h i) ∈
      Ideal.span (Set.range X) ^ m := by
  have hsub := ideal_mem_lem_20 hh (i₁ := i₁) (i₂ := i₂) (α := α) (m + 1) i
  have e : mvpolyDef_153 i₁ i₂ α h (m + 1 + 1) i = -aeval (mvpolyDef_153 i₁ i₂ α h (m + 1)) (h i) := by
    change mvpolyAevalDef_64 i₁ i₂ α h _ i = _
    simp only [mvpolyAevalDef_64, hi, ↓reduceIte]
  rw [e, sub_neg_eq_add] at hsub
  exact Ideal.pow_le_pow_right (by omega) hsub

private theorem ideal_mem_of_mvpoly_aeval_lem (aux_sym_8036 : i₁ ≠ i₂) {a : Fin r → F} (hα : a i₂ ≠ 0)
    (aux_sym_4153 : a i₁ = 0) (hh : ∀ i, h i ∈ Ideal.span (Set.range X) ^ 2)
    {G : Fin r → MvPolynomial (Fin r) F}
    (hG : ∀ i, G i = X i - C (a i) * X i₁ + aeval (fun j => X j - C (a j) * X i₁) (h i))
    (m : ℕ) (i : Fin r) :
    X i - C (a i) * X i₁ - mvpolyDef_153 i₁ i₂ (a i₂) h (m + 1) i ∈
      Ideal.span (G '' {i₁}ᶜ) ⊔ Ideal.span (Set.range X) ^ m := by
  set y : Fin r → MvPolynomial (Fin r) F := fun j => X j - C (a j) * X i₁ with hy
  set x := mvpolyDef_153 i₁ i₂ (a i₂) h (m + 1) with hx
  set K := Ideal.span (G '' {i₁}ᶜ) ⊔ Ideal.span (Set.range X) ^ m with hK
  have h_step_9341 : ∀ j, y j ∈ Ideal.span (Set.range X) := fun j =>
    sub_mem (Ideal.subset_span ⟨j, rfl⟩) (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨i₁, rfl⟩))
  have h_step_15471 : ∀ j, y j - mvpolyAevalDef_64 i₁ i₂ (a i₂) h y j ∈ K := by
    intro j
    by_cases hj : j = i₁
    · rw [hj]
      have hC : C (a i₂)⁻¹ * C (a i₂) = (1 : MvPolynomial (Fin r) F) := by
        rw [← C_mul, inv_mul_cancel₀ hα, C_1]
      have e : y i₁ - mvpolyAevalDef_64 i₁ i₂ (a i₂) h y i₁ = -(C (a i₂)⁻¹ * G i₂) := by
        rw [hG i₂]
        simp only [hy, mvpolyAevalDef_64, ↓reduceIte, aux_sym_4153, map_zero, zero_mul, sub_zero]
        linear_combination (-(X i₁ : MvPolynomial (Fin r) F)) * hC
      rw [e]
      exact neg_mem (Ideal.mul_mem_left _ _
        (Ideal.mem_sup_left (Ideal.subset_span ⟨i₂, aux_sym_8036.symm, rfl⟩)))
    · have e : y j - mvpolyAevalDef_64 i₁ i₂ (a i₂) h y j = G j := by
        rw [hG j]
        simp only [hy, mvpolyAevalDef_64, hj, ↓reduceIte, sub_neg_eq_add]
      rw [e]
      exact Ideal.mem_sup_left (Ideal.subset_span ⟨j, hj, rfl⟩)
  have hxK : ∀ j, x j - mvpolyAevalDef_64 i₁ i₂ (a i₂) h x j ∈ K := fun j =>
    Ideal.mem_sup_right (Ideal.pow_le_pow_right (by omega) (ideal_mem_lem_20 hh (m + 1) j))
  have hE : Ideal.span (Set.range (y - x)) ≤ K ⊔ Ideal.span (Set.range X) *
      Ideal.span (Set.range (y - x)) := by
    refine Ideal.span_le.2 ?_
    rintro _ ⟨j, rfl⟩
    have e : (y - x) j = (y j - mvpolyAevalDef_64 i₁ i₂ (a i₂) h y j) -
        (x j - mvpolyAevalDef_64 i₁ i₂ (a i₂) h x j) +
        (mvpolyAevalDef_64 i₁ i₂ (a i₂) h y j - mvpolyAevalDef_64 i₁ i₂ (a i₂) h x j) := by
      simp only [Pi.sub_apply]; ring
    rw [SetLike.mem_coe, e]
    exact add_mem (Ideal.mem_sup_left (sub_mem (h_step_15471 j) (hxK j)))
      (Ideal.mem_sup_right (ideal_mem_of_mvpoly_lem_9 hh h_step_9341 (ideal_mem_lem_36 hh (m + 1)) j))
  exact le_of_ideal_lem_23 hE (le_sup_right : Ideal.span (Set.range X) ^ m ≤ K)
    (Ideal.subset_span ⟨i, rfl⟩)

end Ideals

section Main
variable {F : Type} [Field F] [NumberField F] {r : ℕ} (ℓ : ℝ)

private theorem le_of_mvpoly_exp_lem {i₁ i₂ : Fin r} {α : F} {h : Fin r → MvPolynomial (Fin r) F}
    {A ρ : ℝ} (hα : house α⁻¹ ≤ Real.exp (-A)) (hA : 0 ≤ A) (hρ : ρ = 2 * Real.exp (ℓ - A))
    (hh : ∀ z : Fin r → MvPolynomial (Fin r) F, (∀ i, numberFieldMvpolyExpDef_6 ℓ (z i) ≤ ρ) →
      ∀ i, numberFieldMvpolyExpDef_6 ℓ (aeval z (h i)) ≤ ρ / 2) (k : ℕ) (i : Fin r) :
    numberFieldMvpolyExpDef_6 ℓ (mvpolyDef_153 i₁ i₂ α h k i) ≤ ρ := by
  have h_step_22640 : 0 ≤ ρ := by rw [hρ]; positivity
  induction k generalizing i with
  | zero => simp [mvpolyDef_153, mvpoly_eq_zero_lem_32, h_step_22640]
  | succ k ih =>
    have hk := hh _ ih
    change numberFieldMvpolyExpDef_6 ℓ (mvpolyAevalDef_64 i₁ i₂ α h (mvpolyDef_153 i₁ i₂ α h k) i) ≤ ρ
    unfold mvpolyAevalDef_64
    split_ifs
    · have hA1 : Real.exp (-A) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : Real.exp (-A) * (ρ / 2) ≤ 1 * (ρ / 2) :=
        mul_le_mul_of_nonneg_right hA1 (by linarith)
      calc numberFieldMvpolyExpDef_6 ℓ (C α⁻¹ * (X i₂ + aeval (mvpolyDef_153 i₁ i₂ α h k) (h i₂)))
          ≤ house α⁻¹ * (Real.exp ℓ + ρ / 2) := by
            refine (le_of_mvpoly_lem_13 ℓ _ _).trans ?_
            rw [mvpoly_eq_lem_113]
            refine mul_le_mul_of_nonneg_left ((le_of_mvpoly_lem_89 ℓ _ _).trans ?_) (house_nonneg _)
            rw [mvpoly_exp_eq_lem]
            linarith [hk i₂]
        _ ≤ Real.exp (-A) * (Real.exp ℓ + ρ / 2) :=
            mul_le_mul_of_nonneg_right hα (by linarith [Real.exp_pos ℓ])
        _ = Real.exp (ℓ - A) + Real.exp (-A) * (ρ / 2) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ ρ := by linarith
    · rw [eq_of_mvpoly_lem_236]
      linarith [hk i]

end Main

theorem aux_lem_4340 : numberFieldMvpolyIdealDef_2 := by
  intro F _ _ r m s i₁ i₂ ℓ β A N aux_sym_8036 hℓ hβ hA
  have hm : 1 ≤ m := by
    have := (N.aux_sym_5991 i₁).2
    omega
  have h_step_31635 : ∀ i, AuxNs6423 2 (map (algebraMap (𝓞 F) F) (N.h i)) 0 := by
    intro i μ hμ
    have := (N.aux_sym_5991 i).1 μ hμ
    rw [coeff_map, this]
    simp
  have h_step_269 : ∀ i, map (algebraMap (𝓞 F) F) (N.h i) ∈ Ideal.span (Set.range X) ^ 2 :=
    fun i => mvpoly_ideal_mem_lem_19 (h_step_31635 i)
  have h_step_12597 : ∀ φ : F →+* ℂ, Real.exp A ≤ ‖φ ((N.a i₂ : 𝓞 F) : F)‖ :=
    fun φ => (N.place_exp_fld (InfinitePlace.mk φ)).1
  have hα0 : ((N.a i₂ : 𝓞 F) : F) ≠ 0 := by
    intro h0
    have := h_step_12597 (Classical.arbitrary _)
    rw [h0, map_zero, norm_zero] at this
    exact (Real.exp_pos A).not_ge this
  have h_step_33503 : house ((N.a i₂ : 𝓞 F) : F)⁻¹ ≤ Real.exp (-A) := by
    unfold house
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).2 fun φ => ?_
    rw [canonicalEmbedding.apply_at, map_inv₀, norm_inv, Real.exp_neg]
    exact inv_anti₀ (Real.exp_pos A) (h_step_12597 φ)
  have aux_sym_4153 : ((N.a i₁ : 𝓞 F) : F) = 0 := by simp [N.first.1]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h_step_51364 : (0 : ℝ) ≤ m * r := by positivity
  have aux_sym_4200 : (r : ℝ) * m + β + (ℓ - A) ≤ -9 := by nlinarith
  have h_step_37854 : 0 ≤ A := by nlinarith
  have h_step_38540 : Real.exp (-9) ≤ 1 / 10 := by
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp 9])
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = 2 * Real.exp (ℓ - A) := ⟨_, rfl⟩
  have h_step_22640 : 0 ≤ ρ := by rw [hρ]; positivity
  have h_step_36804 : ρ ≤ 1 := by
    have : Real.exp (ℓ - A) ≤ Real.exp (-9) := Real.exp_le_exp.2 (by linarith)
    linarith
  have h_step_37784 : (m : ℝ) ^ r ≤ Real.exp (r * m) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith [Real.add_one_le_exp (m : ℝ)]) r
  have h_step_41736 : (m : ℝ) ^ r * Real.exp β * ρ ≤ 1 / 2 := by
    calc (m : ℝ) ^ r * Real.exp β * ρ ≤ Real.exp (r * m) * Real.exp β * ρ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_step_37784 (Real.exp_pos β).le) h_step_22640
      _ = 2 * Real.exp (r * m + β + (ℓ - A)) := by rw [hρ, Real.exp_add, Real.exp_add]; ring
      _ ≤ 2 * Real.exp (-9) := by gcongr
      _ ≤ 1 / 2 := by linarith
  have h_step_46627 : ∀ z : Fin r → MvPolynomial (Fin r) F, (∀ i, numberFieldMvpolyExpDef_6 ℓ (z i) ≤ ρ) →
      ∀ i, numberFieldMvpolyExpDef_6 ℓ (aeval z (map (algebraMap (𝓞 F) F) (N.h i))) ≤ ρ / 2 := by
    intro z hz i
    have hB : ∀ μ, house ((map (algebraMap (𝓞 F) F) (N.h i)).coeff μ) ≤ Real.exp β :=
      fun μ => by rw [coeff_map]; exact N.h_le i μ
    have aux_sym_8921 : ∀ μ ∈ (map (algebraMap (𝓞 F) F) (N.h i)).support, 2 ≤ μ.degree :=
      fun μ hμ => by
        by_contra hlt
        exact mem_support_iff.mp hμ (by simpa using h_step_31635 i μ (by omega))
    have hcard : ((map (algebraMap (𝓞 F) F) (N.h i)).support.card : ℝ) ≤ (m : ℝ) ^ r :=
      (Nat.cast_le.2 (Finset.card_le_card (support_map_subset _ _))).trans
        (aux_le_lem_8643 (N.aux_sym_5991 i).2)
    calc numberFieldMvpolyExpDef_6 ℓ (aeval z (map (algebraMap (𝓞 F) F) (N.h i)))
        ≤ (map (algebraMap (𝓞 F) F) (N.h i)).support.card * (Real.exp β * ρ ^ 2) :=
          aeval_le_of_mvpoly_lem_16 ℓ hB h_step_22640 h_step_36804 hz aux_sym_8921
      _ ≤ (m : ℝ) ^ r * (Real.exp β * ρ ^ 2) := mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ((m : ℝ) ^ r * Real.exp β * ρ) * ρ := by ring
      _ ≤ 1 / 2 * ρ := mul_le_mul_of_nonneg_right h_step_41736 h_step_22640
      _ = ρ / 2 := by ring
  have h_step_16404 : ∀ q : MvPolynomial (Fin r) (𝓞 F),
      map (algebraMap (𝓞 F) F)
        (aeval (fun j => (X j - C (N.a j) * X i₁ : MvPolynomial (Fin r) (𝓞 F))) q) =
        aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) q) := by
    intro q
    induction q using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p j hp => simp only [map_mul, hp, aeval_X, map_X, map_sub, map_C]
  have hG : ∀ i, N.aux_sym_3864 i = X i - C ((N.a i : 𝓞 F) : F) * X i₁ +
      aeval (fun j => X j - C ((N.a j : 𝓞 F) : F) * X i₁) (map (algebraMap (𝓞 F) F) (N.h i)) := by
    intro i
    rw [AuxNs40.aux_sym_3864, mvpolyAevalDef_49, h_step_16404, map_add, map_X, map_add, aeval_X]
  refine ⟨mvpolyDef_153 i₁ i₂ ((N.a i₂ : 𝓞 F) : F) (fun i => map (algebraMap (𝓞 F) F) (N.h i))
    (m + 1), fun i => ⟨?_, ?_, ?_⟩, ?_, fun i hi => ?_⟩
  · rw [← hρ]
    exact le_of_mvpoly_exp_lem ℓ h_step_33503 h_step_37854 hρ h_step_46627 (m + 1) i
  · exact eq_zero_of_mvpoly_ideal_lem (ideal_mem_lem_36 h_step_269 (m + 1) i)
  · exact ideal_mem_of_mvpoly_aeval_lem (a := fun i => ((N.a i : 𝓞 F) : F)) aux_sym_8036 hα0 aux_sym_4153 h_step_269 hG m i
  · exact aux_eq_lem_1745 aux_sym_8036 hα0 m
  · exact ideal_aeval_mem_lem_6 h_step_269 m hi

theorem aux_lem_20561 : numberFieldMvpolyIdealDef_2 := aux_lem_4340

end aux_sym_5167.aux_sym_10058
