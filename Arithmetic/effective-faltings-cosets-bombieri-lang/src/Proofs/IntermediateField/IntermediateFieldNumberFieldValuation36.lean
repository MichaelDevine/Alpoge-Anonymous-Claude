module
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPoly2
public import Proofs.NumberField.NumberFieldPlaceFinrankLt5
public import Proofs.NumberField.NumberFieldIdealExpLe
public import Proofs.NumberField.NumberFieldPlacePolyEq2
public import Proofs.NumberField.NumberFieldFinrankIdealEq2
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPolyEqZero7
public import Proofs.NumberField.NumberFieldFinrankLogLe19
public import Proofs.NumberField.NumberFieldPolyRingHomEq5
public import Proofs.IntermediateField.IntermediateFieldNumberFieldPlace93

@[expose] public section

namespace AuxNs482

open NumberField IsDedekindDomain Module Polynomial aux_sym_4157 AuxNs3019 IntermediateField

private noncomputable def auxDef_1461 (d n : ℕ) : ℝ :=
  2 * d * n ^ 4 * ((d * n ^ 3 + 1) * (n + 2) + 1)

private theorem aux_le_lem_5530 (d n : ℕ) : 0 ≤ auxDef_1461 d n := by
  unfold auxDef_1461
  positivity

private theorem log_le_lem_384 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

private theorem le_of_number_field_lem_68 {F K Ω : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field Ω] [Algebra F Ω] (φ : F →+* K) (ι : K →+* Ω) (hι : ι.comp φ = algebraMap F Ω)
    {f : F[X]} (hf : f ≠ 0) {n : ℕ} (aux_sym_875 : f.natDegree ≤ n) {x : K} (hx : aeval (ι x) f = 0) :
    ht x ≤ (n + 2) * (1 + polyFinsetCoeffDef_5 f) := by
  let : Algebra F K := φ.toAlgebra
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hxf : aeval x f = 0 := by
    apply ι.injective
    rw [map_zero, aeval_def, hom_eval₂, RingHom.algebraMap_toAlgebra, hι, ← aeval_def, hx]
  have hxg : aeval x (f * C f.leadingCoeff⁻¹) = 0 := by
    rw [map_mul, hxf, zero_mul]
  have h1 := log_le_of_number_field_poly_lem_2 (monic_mul_leadingCoeff_inv hf) hxg
  have aux_sym_2555 : ∀ i, 0 ≤ ht (f.coeff i) := fun i => aux_sym_6339 _
  have hS0 : 0 ≤ polyFinsetCoeffDef_5 f := Finset.sum_nonneg fun i _ => aux_sym_2555 i
  have hlead : ht f.leadingCoeff ≤ polyFinsetCoeffDef_5 f :=
    Finset.single_le_sum (fun i _ => aux_sym_2555 i) (Finset.self_mem_range_succ _)
  have h2 : polyFinsetCoeffDef_5 (f * C f.leadingCoeff⁻¹) ≤
      polyFinsetCoeffDef_5 f + (f.natDegree + 1) * ht f.leadingCoeff := by
    unfold polyFinsetCoeffDef_5
    rw [natDegree_mul_C (inv_ne_zero hlc)]
    calc ∑ i ∈ Finset.range (f.natDegree + 1), ht ((f * C f.leadingCoeff⁻¹).coeff i)
        ≤ ∑ i ∈ Finset.range (f.natDegree + 1), (ht (f.coeff i) + ht f.leadingCoeff) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [coeff_mul_C]
          calc ht (f.coeff i * f.leadingCoeff⁻¹) ≤ ht (f.coeff i) + ht f.leadingCoeff⁻¹ :=
                aux_sym_8418 _ _
            _ = ht (f.coeff i) + ht f.leadingCoeff := by rw [aux_lem_7544]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have aux_sym_8921 : (f.natDegree : ℝ) + 1 ≤ n + 1 := by
    have : (f.natDegree : ℝ) ≤ n := by exact_mod_cast aux_sym_875
    linarith
  have h_step_17229 : 0 ≤ ht f.leadingCoeff := aux_sym_6339 _
  have h3 : (f.natDegree + 1 : ℝ) * ht f.leadingCoeff ≤ (n + 1) * polyFinsetCoeffDef_5 f :=
    mul_le_mul aux_sym_8921 hlead h_step_17229 (by positivity)
  have aux_sym_5417 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have aux_sym_1930 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

private theorem number_field_lem_2 {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    {α : Ω} (hα : IsIntegral K α) : NumberField K⟮α⟯ := by
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα
  have : CharZero K⟮α⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮α⟯).injective
  have : FiniteDimensional ℚ K⟮α⟯ := Module.Finite.trans K K⟮α⟯
  exact ⟨⟩

private theorem aux_eq_lem_24 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (α : Ω) :
    adjoin K ({AdjoinSimple.gen K α} : Set K⟮α⟯) = ⊤ := by
  apply lift_injective
  rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen]

private theorem finrank_log_le_of_number_field_lem_6 (hD : intermediateFieldNumberFieldFinrankDef_58) {K Ω : Type} [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] {d n : ℕ} {S : ℝ} (hS : 0 ≤ S) {g : K[X]} (hg : g ≠ 0) (hgn : g.natDegree ≤ n)
    {α : Ω} (hα : aeval α g = 0) [NumberField K⟮α⟯] (h_step_2288 : finrank ℚ K ≤ d * n ^ 2)
    (h_step_43670 : ht (AdjoinSimple.gen K α) ≤ (n + 2) * (1 + S)) :
    finrank K K⟮α⟯ ≤ n ∧
      Real.log |(discr K⟮α⟯ : ℝ)| ≤ n * Real.log |(discr K : ℝ)| + auxDef_1461 d n * (1 + S) := by
  have hint : IsIntegral K α := (show IsAlgebraic K α from ⟨g, hg, hα⟩).isIntegral
  have hm : finrank K K⟮α⟯ ≤ n := by
    rw [adjoin.finrank hint]
    exact (natDegree_le_of_dvd (minpoly.dvd K α hα) hg).trans hgn
  refine ⟨hm, ?_⟩
  have h := hD K K⟮α⟯ (AdjoinSimple.gen K α) (aux_eq_lem_24 α)
  have hD0 := log_le_lem_384 K
  have aux_sym_8602 : 0 ≤ ht (AdjoinSimple.gen K α) := aux_sym_6339 _
  have h_step_53201 : (finrank K K⟮α⟯ : ℝ) ≤ n := by exact_mod_cast hm
  have hdR : (finrank ℚ K : ℝ) ≤ d * n ^ 2 := by exact_mod_cast h_step_2288
  have aux_sym_1930 : (0 : ℝ) ≤ n := n.cast_nonneg
  have aux_sym_6653 : (0 : ℝ) ≤ d := d.cast_nonneg
  have h1 : (1 : ℝ) ≤ 1 + S := by linarith
  have key : (d * n ^ 2 * n + 1) * ((n + 2) * (1 + S)) + 1 ≤
      ((d * n ^ 3 + 1) * ((n : ℝ) + 2) + 1) * (1 + S) := by
    have e : (d * (n : ℝ) ^ 2 * n + 1) * ((n + 2) * (1 + S)) =
        (d * n ^ 3 + 1) * ((n : ℝ) + 2) * (1 + S) := by ring
    rw [e]
    nlinarith
  calc Real.log |(discr K⟮α⟯ : ℝ)|
      ≤ finrank K K⟮α⟯ * Real.log |(discr K : ℝ)| +
          2 * finrank ℚ K * (finrank K K⟮α⟯ : ℝ) ^ 2 *
            ((finrank ℚ K * finrank K K⟮α⟯ + 1) * ht (AdjoinSimple.gen K α) + 1) := h
    _ ≤ n * Real.log |(discr K : ℝ)| +
          2 * (d * n ^ 2) * (n : ℝ) ^ 2 * ((d * n ^ 2 * n + 1) * ((n + 2) * (1 + S)) + 1) := by
        gcongr
    _ ≤ n * Real.log |(discr K : ℝ)| +
          2 * (d * n ^ 2) * (n : ℝ) ^ 2 * (((d * n ^ 3 + 1) * ((n : ℝ) + 2) + 1) * (1 + S)) := by
        gcongr
    _ = n * Real.log |(discr K : ℝ)| + auxDef_1461 d n * (1 + S) := by
        unfold auxDef_1461
        ring

private theorem number_field_poly_ne_zero_lem_3 (hD : intermediateFieldNumberFieldFinrankDef_58) (d n : ℕ) : ∃ C : ℝ,
    C = (n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * auxDef_1461 d n + (n + 2) ∧ 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ polyDef_22 (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (p q : Fin 3 → L),
      finrank ℚ L ≤ d * n ^ 3 ∧
      Real.log |(discr L : ℝ)| ≤ C * (1 + polyFinsetCoeffDef_5 f + Real.log |(discr F : ℝ)|) ∧
      (∀ i, ht (p i) + ht (q i) ≤ C * (1 + polyFinsetCoeffDef_5 f)) ∧
      (∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) ∧
      (∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
        (p i = 1 ∧ q i = 0 ∧ f.natDegree < n)) := by
  classical
  refine ⟨(n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * auxDef_1461 d n + (n + 2), rfl,
    add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (aux_le_lem_5530 d n)))
      (by positivity), ?_⟩
  intro F _ _ hd f aux_sym_875 h_step_40890 _
  have hf : f ≠ 0 := by
    rintro rfl
    unfold polyDef_22 at h_step_40890
    rw [rootSet_zero, Set.ncard_empty, natDegree_zero] at h_step_40890
    split_ifs at h_step_40890 <;> omega
  have hS : 0 ≤ polyFinsetCoeffDef_5 f := Finset.sum_nonneg fun i _ => aux_sym_6339 _
  obtain ⟨a, ha, P, Q, hPQ, hdist⟩ : ∃ a : Fin 3 → AlgebraicClosure F, (∀ i, aeval (a i) f = 0) ∧
      ∃ P Q : Fin 3 → AlgebraicClosure F,
        (∀ i, (Q i = 1 ∧ P i = a i) ∨ (P i = 1 ∧ Q i = 0 ∧ f.natDegree < n)) ∧
        ∀ i j, i ≠ j → P i * Q j - P j * Q i ≠ 0 := by
    have hfin : (f.rootSet (AlgebraicClosure F)).Finite := rootSet_finite f _
    have hmem : ∀ x ∈ f.rootSet (AlgebraicClosure F), aeval x f = 0 :=
      fun x hx => (mem_rootSet.1 hx).2
    unfold polyDef_22 at h_step_40890
    by_cases h3 : 2 < (f.rootSet (AlgebraicClosure F)).ncard
    · obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz⟩ := (Set.two_lt_ncard_iff hfin).1 h3
      refine ⟨![x, y, z], ?_, ![x, y, z], fun _ => 1, fun i => Or.inl ⟨rfl, rfl⟩, ?_⟩
      · intro i
        fin_cases i <;> simp [hmem x hx, hmem y hy, hmem z hz]
      · intro i j hij
        fin_cases i <;> fin_cases j <;>
          simp_all [sub_eq_zero, hxy.symm, hxz.symm, hyz.symm]
    · have hlt : f.natDegree < n := by
        by_contra h
        simp only [h, ↓reduceIte, add_zero] at h_step_40890
        omega
      have h2 : 1 < (f.rootSet (AlgebraicClosure F)).ncard := by
        simp only [hlt, ↓reduceIte] at h_step_40890
        omega
      obtain ⟨x, y, hx, hy, hxy⟩ := (Set.one_lt_ncard_iff hfin).1 h2
      refine ⟨![x, y, x], ?_, ![x, y, 1], ![1, 1, 0], ?_, ?_⟩
      · intro i
        fin_cases i <;> simp [hmem x hx, hmem y hy]
      · intro i
        fin_cases i <;> simp [hlt]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all [sub_eq_zero, hxy.symm]
  have hn : 1 ≤ n := (natDegree_pos_of_aeval_root hf (ha 0)
    (fun x hx => (algebraMap F (AlgebraicClosure F)).injective (by rw [hx, map_zero]))).trans_le aux_sym_875
  have hint : ∀ i, IsIntegral F (a i) :=
    fun i => (show IsAlgebraic F (a i) from ⟨f, hf, ha i⟩).isIntegral
  have hdn : ∀ k : ℕ, k ≤ 2 → d * n ^ k ≤ d * n ^ 2 := fun k hk =>
    Nat.mul_le_mul_left d (Nat.pow_le_pow_right hn hk)
  set K₁ : IntermediateField F (AlgebraicClosure F) := F⟮a 0⟯
  have : NumberField K₁ := number_field_lem_2 (hint 0)
  set g₁ : K₁[X] := f.map (algebraMap F K₁) with hg₁
  have h_step_28229 : g₁ ≠ 0 := Polynomial.map_ne_zero hf
  have h_step_31749 : g₁.natDegree ≤ n := by rw [hg₁, natDegree_map]; exact aux_sym_875
  have h_step_19290 : ∀ i, aeval (a i) g₁ = 0 := fun i => by rw [hg₁, aeval_map_algebraMap]; exact ha i
  set K₂ : IntermediateField K₁ (AlgebraicClosure F) := adjoin K₁ {a 1}
  have : NumberField K₂ := number_field_lem_2 (IsIntegral.tower_top (A := K₁) (hint 1))
  set g₂ : K₂[X] := g₁.map (algebraMap K₁ K₂) with hg₂
  have h_step_8790 : g₂ ≠ 0 := Polynomial.map_ne_zero h_step_28229
  have h_step_31736 : g₂.natDegree ≤ n := by rw [hg₂, natDegree_map]; exact h_step_31749
  have h_step_32584 : ∀ i, aeval (a i) g₂ = 0 := fun i => by rw [hg₂, aeval_map_algebraMap]; exact h_step_19290 i
  set K₃ : IntermediateField K₂ (AlgebraicClosure F) := adjoin K₂ {a 2}
  have : NumberField K₃ :=
    number_field_lem_2 (IsIntegral.tower_top (A := K₂) (IsIntegral.tower_top (A := K₁) (hint 2)))
  let φ₁ : F →+* K₁ := algebraMap F K₁
  let φ₂ : F →+* K₂ := (algebraMap K₁ K₂).comp φ₁
  let φ₃ : F →+* K₃ := (algebraMap K₂ K₃).comp φ₂
  have hφ₁ : (algebraMap K₁ (AlgebraicClosure F)).comp φ₁ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have hφ₂ : (algebraMap K₂ (AlgebraicClosure F)).comp φ₂ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have h_step_20356 : (algebraMap K₃ (AlgebraicClosure F)).comp φ₃ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have h_step_43670 : ∀ {K : Type} [Field K] [NumberField K] (φ : F →+* K) (ι : K →+* AlgebraicClosure F),
      ι.comp φ = algebraMap F (AlgebraicClosure F) → ∀ x : K, (∃ i, ι x = a i) →
        ht x ≤ (n + 2) * (1 + polyFinsetCoeffDef_5 f) := by
    rintro K _ _ φ ι hι x ⟨i, hx⟩
    exact le_of_number_field_lem_68 φ ι hι hf aux_sym_875 (by rw [hx]; exact ha i)
  obtain ⟨hm₁, h_step_41229⟩ := finrank_log_le_of_number_field_lem_6 (d := d) hD hS hf aux_sym_875 (ha 0) (by rw [hd]; simpa using hdn 0 (by norm_num))
    (h_step_43670 φ₁ _ hφ₁ _ ⟨0, AdjoinSimple.algebraMap_gen F (a 0)⟩)
  have hd₁ : finrank ℚ K₁ ≤ d * n := by
    rw [← Module.finrank_mul_finrank ℚ F K₁, hd]
    exact Nat.mul_le_mul_left d hm₁
  obtain ⟨hm₂, h_step_1551⟩ := finrank_log_le_of_number_field_lem_6 (d := d) hD hS h_step_28229 h_step_31749 (h_step_19290 1)
    (hd₁.trans (by simpa using hdn 1 (by norm_num)))
    (h_step_43670 φ₂ _ hφ₂ _ ⟨1, AdjoinSimple.algebraMap_gen K₁ (a 1)⟩)
  have hd₂ : finrank ℚ K₂ ≤ d * n ^ 2 := by
    have : Module.Free K₁ K₂ := Module.Free.of_divisionRing K₁ K₂
    rw [← Module.finrank_mul_finrank ℚ K₁ K₂, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul hd₁ hm₂
  obtain ⟨h_step_49666, h_step_2732⟩ := finrank_log_le_of_number_field_lem_6 (d := d) hD hS h_step_8790 h_step_31736 (h_step_32584 2) hd₂
    (h_step_43670 φ₃ _ h_step_20356 _ ⟨2, AdjoinSimple.algebraMap_gen K₂ (a 2)⟩)
  have hd₃ : finrank ℚ K₃ ≤ d * n ^ 3 := by
    have : Module.Free K₂ K₃ := Module.Free.of_divisionRing K₂ K₃
    rw [← Module.finrank_mul_finrank ℚ K₂ K₃, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul hd₂ h_step_49666
  have hmem : ∀ i, a i ∈ K₃ := by
    intro i
    fin_cases i
    · exact K₃.algebraMap_mem ⟨a 0, K₂.algebraMap_mem ⟨a 0, mem_adjoin_simple_self F (a 0)⟩⟩
    · exact K₃.algebraMap_mem ⟨a 1, mem_adjoin_simple_self K₁ (a 1)⟩
    · exact mem_adjoin_simple_self K₂ (a 2)
  have h_step_12561 : ∀ i, P i ∈ K₃ := fun i => by
    rcases hPQ i with ⟨-, h⟩ | ⟨h, -, -⟩ <;> rw [h]
    · exact hmem i
    · exact K₃.one_mem
  have h_step_56023 : ∀ i, Q i ∈ K₃ := fun i => by
    rcases hPQ i with ⟨h, -⟩ | ⟨-, h, -⟩ <;> rw [h]
    · exact K₃.one_mem
    · exact K₃.zero_mem
  have hE := aux_le_lem_5530 d n
  have aux_sym_1930 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hC : (n : ℝ) + 2 ≤ (n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * auxDef_1461 d n + (n + 2) := by
    have : 0 ≤ ((n : ℝ) ^ 2 + n + 1) * auxDef_1461 d n := mul_nonneg (by positivity) hE
    nlinarith [pow_nonneg aux_sym_1930 3]
  refine ⟨K₃, inferInstance, inferInstance, φ₃.toAlgebra, fun i => ⟨P i, h_step_12561 i⟩,
    fun i => ⟨Q i, h_step_56023 i⟩, hd₃, ?_, ?_, ?_, ?_⟩
  · have h0 := log_le_lem_384 F
    have e₂ := h_step_1551.trans (add_le_add (mul_le_mul_of_nonneg_left h_step_41229 aux_sym_1930) le_rfl)
    have e₃ := h_step_2732.trans (add_le_add (mul_le_mul_of_nonneg_left e₂ aux_sym_1930) le_rfl)
    refine e₃.trans (le_of_sub_nonneg ?_)
    have key : ((n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * auxDef_1461 d n + (n + 2)) *
          (1 + polyFinsetCoeffDef_5 f + Real.log |(discr F : ℝ)|) -
        (n * (n * (n * Real.log |(discr F : ℝ)| + auxDef_1461 d n * (1 + polyFinsetCoeffDef_5 f)) +
          auxDef_1461 d n * (1 + polyFinsetCoeffDef_5 f)) + auxDef_1461 d n * (1 + polyFinsetCoeffDef_5 f)) =
        (n : ℝ) ^ 3 * (1 + polyFinsetCoeffDef_5 f) +
          ((n : ℝ) ^ 2 + n + 1) * auxDef_1461 d n * Real.log |(discr F : ℝ)| +
          (n + 2) * (1 + polyFinsetCoeffDef_5 f + Real.log |(discr F : ℝ)|) := by
      ring
    rw [key]
    positivity
  · intro i
    dsimp only
    have hC' : ((n : ℝ) + 2) * (1 + polyFinsetCoeffDef_5 f) ≤
        ((n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * auxDef_1461 d n + (n + 2)) * (1 + polyFinsetCoeffDef_5 f) :=
      mul_le_mul_of_nonneg_right hC (by linarith)
    rcases hPQ i with ⟨hQ, hP⟩ | ⟨hP, hQ, -⟩
    · have hq : (⟨Q i, h_step_56023 i⟩ : K₃) = 1 := Subtype.ext hQ
      rw [hq, aux_sym_7452, add_zero]
      exact (h_step_43670 φ₃ _ h_step_20356 _ ⟨i, hP⟩).trans hC'
    · have hp : (⟨P i, h_step_12561 i⟩ : K₃) = 1 := Subtype.ext hP
      have hq : (⟨Q i, h_step_56023 i⟩ : K₃) = 0 := Subtype.ext hQ
      rw [hp, hq, aux_sym_7452, aux_sym_2091, add_zero]
      exact (mul_nonneg (by linarith) (by linarith)).trans hC'
  · intro i j hij h
    apply hdist i j hij
    simpa using congrArg Subtype.val h
  · intro i
    dsimp only
    rcases hPQ i with ⟨hQ, hP⟩ | ⟨hP, hQ, hlt⟩
    · refine Or.inl ⟨Subtype.ext hQ, ?_⟩
      rw [IsRoot.def]
      apply (algebraMap K₃ (AlgebraicClosure F)).injective
      rw [map_zero, eval_map, hom_eval₂, RingHom.algebraMap_toAlgebra, h_step_20356, ← aeval_def]
      change aeval (P i) f = 0
      rw [hP]
      exact ha i
    · exact Or.inr ⟨Subtype.ext hP, Subtype.ext hQ, hlt⟩

def auxDef_6820 (d n : ℕ) : ℕ :=
  n ^ 3 + (n ^ 2 + n + 1) * (2 * d * n ^ 4 * ((d * n ^ 3 + 1) * (n + 2) + 1)) + (n + 2)

theorem number_field_poly_ne_zero_of_coeff_lem (d n : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (f : F[X]) (aux_sym_875 : f.natDegree ≤ n)
    (hroots : 3 ≤ polyDef_22 (AlgebraicClosure F) n f) (h_step_36023 : ∀ i, IsIntegral ℤ (f.coeff i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (p q : Fin 3 → L),
      finrank ℚ L ≤ d * n ^ 3 ∧
      Real.log |(discr L : ℝ)| ≤
        auxDef_6820 d n * (1 + polyFinsetCoeffDef_5 f + Real.log |(discr F : ℝ)|) ∧
      (∀ i, ht (p i) + ht (q i) ≤ auxDef_6820 d n * (1 + polyFinsetCoeffDef_5 f)) ∧
      (∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) ∧
      (∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
        (p i = 1 ∧ q i = 0 ∧ f.natDegree < n)) := by
  obtain ⟨C, hCe, -, hC⟩ := number_field_poly_ne_zero_lem_3 aux_lem_29745 d n
  have e : (auxDef_6820 d n : ℝ) = C := by
    rw [hCe, auxDef_6820, auxDef_1461]
    push_cast
    ring
  rw [e]
  exact hC F hd f aux_sym_875 hroots h_step_36023

private theorem aux_sym_7880 {γ : WithZero (Multiplicative ℤ)} (h : γ < 1) : γ ≤ WithZero.exp (-1) := by
  rcases eq_or_ne γ 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

private theorem le_of_number_field_poly_lem_12 {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) (n : ℕ) {g : L[X]} (hg : ∀ i, v.valuation L (g.coeff i) ≤ 1)
    {x z : L} (hx : v.valuation L x ≤ 1) (hz : v.valuation L z ≤ 1) :
    v.valuation L (auxDef_426 n g x z) ≤ 1 := by
  unfold auxDef_426
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow]
  exact mul_le_one' (mul_le_one' (hg i) (pow_le_one' hx _)) (pow_le_one' hz _)

open Classical in
theorem log_sum_le_of_number_field_lem_8 {L : Type} [Field L] [NumberField L] {ε A : ℝ}
    (hA : ∀ y : L, y ≠ 0 → y ≠ 1 →
      ht y ≤ (1 + ε) * finrankIdealLogDef_6 y + A * (1 + Real.log |(discr L : ℝ)|))
    (hε : 0 ≤ ε) {n : ℕ} {g : L[X]} (hg : g.natDegree ≤ n)
    (h_step_36023 : ∀ i, IsIntegral ℤ (g.coeff i)) (p q : Fin 3 → L)
    (hD : ∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0)
    (aux_sym_2202 : ∀ i, (q i = 1 ∧ g.IsRoot (p i)) ∨ (p i = 1 ∧ q i = 0 ∧ g.natDegree < n))
    (S : Finset (HeightOneSpectrum (𝓞 L))) (μ w x z : L) (hμ : μ ≠ 0) (hw : AuxNs3809 S w)
    (hz : z ≠ 0) (hx : AuxNs6231 S x) (h_step_3067 : AuxNs6231 S z)
    (hF : auxDef_426 n g x z = μ * w) :
    ht (x / z) ≤ (1 + ε) * (aux_decl_841 S + ht μ) +
      (1 + ε) * (8 * ∑ i, (ht (p i) + ht (q i)) + 6) +
      A * (1 + Real.log |(discr L : ℝ)|) + 5 * ∑ i, (ht (p i) + ht (q i)) + 5 := by
  obtain ⟨D, h_step_7547⟩ : ∃ D : Fin 3 → Fin 3 → L, D = fun i j => p i * q j - p j * q i := ⟨_, rfl⟩
  obtain ⟨ℓ, h_step_46911⟩ : ∃ ℓ : Fin 3 → L, ℓ = fun i => q i * x - p i * z := ⟨_, rfl⟩
  have h_step_31870 : ∀ i j, i ≠ j → D i j ≠ 0 := fun i j h => by simpa [h_step_7547] using hD i j h
  have h_step_15790 : w ≠ 0 := hw.1
  have h_step_22800 : ∀ i, ℓ i ≠ 0 := by
    intro i
    rcases aux_sym_2202 i with ⟨hq, hr⟩ | ⟨hp, hq, -⟩
    · intro h0
      have hxz : x / z = p i := by
        have : x = p i * z := by simpa [h_step_46911, hq, sub_eq_zero] using h0
        rw [this, mul_div_cancel_right₀ _ hz]
      have := eval_eq_of_poly_lem_3 hg x hz
      rw [hxz, hr.eq_zero, mul_zero, hF] at this
      exact mul_ne_zero hμ h_step_15790 this
    · simpa [h_step_46911, hp, hq] using hz
  set h_step_30376 := (finsetDef_122 μ).filter (· ∉ S) with hTμ
  set B := finsetDef_122 (p 0) ∪ finsetDef_122 (p 1) ∪ finsetDef_122 (p 2) ∪
    finsetDef_122 (D 1 2) ∪ finsetDef_122 (D 2 0) ∪ finsetDef_122 (D 0 1) with hB
  set T := S ∪ h_step_30376 ∪ B with hT
  have hint : ∀ (v : HeightOneSpectrum (𝓞 L)) i, v.valuation L (g.coeff i) ≤ 1 :=
    fun v i => aux_le_lem_4310 v (h_step_36023 i)
  have hunit : ∀ {y : L} (v : HeightOneSpectrum (𝓞 L)), y ≠ 0 → v ∉ finsetDef_122 y →
      v.valuation L y = 1 := fun {y} v hy aux_sym_6589 => by
    by_contra h
    exact aux_sym_6589 ((aux_iff_lem_416 hy).2 h)
  have hle : ∀ {y : L} (v : HeightOneSpectrum (𝓞 L)), v ∉ finsetDef_122 y →
      v.valuation L y ≤ 1 := fun {y} v aux_sym_6589 => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · exact (hunit v hy aux_sym_6589).le
  have h_step_7147 : ∀ v ∉ T, ∀ i, v.valuation L (ℓ i) = 1 := by
    intro v aux_sym_6589 i
    have h_step_36671 : v ∉ S := fun h => aux_sym_6589 (by simp [hT, h])
    have h_step_55998 : v ∉ h_step_30376 := fun h => aux_sym_6589 (by simp [hT, h])
    have hp0 : v ∉ finsetDef_122 (p 0) := fun h => aux_sym_6589 (by simp [hT, hB, h])
    have hp1 : v ∉ finsetDef_122 (p 1) := fun h => aux_sym_6589 (by simp [hT, hB, h])
    have hp2 : v ∉ finsetDef_122 (p 2) := fun h => aux_sym_6589 (by simp [hT, hB, h])
    have h_step_35181 : v.valuation L μ = 1 := by
      refine hunit v hμ fun h => h_step_55998 ?_
      simp [hTμ, h, h_step_36671]
    have h_step_33782 : v.valuation L (auxDef_426 n g x z) = 1 := by
      rw [hF, map_mul, h_step_35181, hw.2 v h_step_36671, one_mul]
    have h_step_40064 : ∀ j, v.valuation L (p j) ≤ 1 := by
      intro j
      fin_cases j
      · exact hle v hp0
      · exact hle v hp1
      · exact hle v hp2
    rcases aux_sym_2202 i with ⟨hq, hr⟩ | ⟨hp, hq, hlt⟩
    · simpa [h_step_46911, hq] using
        eq_of_number_field_poly_lem_4 v hg (hint v) hr (h_step_40064 i) (hx v h_step_36671) (h_step_3067 v h_step_36671) h_step_33782
    · simpa [h_step_46911, hp, hq] using
        eq_of_number_field_poly_lem v hlt (hint v) (hx v h_step_36671) (h_step_3067 v h_step_36671) h_step_33782
  have h_step_38058 : ∀ v ∉ T, v.valuation L (D 1 2) = 1 ∧ v.valuation L (D 2 0) = 1 ∧
      v.valuation L (D 0 1) = 1 := by
    intro v aux_sym_6589
    have h12 : v ∉ finsetDef_122 (D 1 2) := fun h => aux_sym_6589 (by simp [hT, hB, h])
    have h_step_41701 : v ∉ finsetDef_122 (D 2 0) := fun h => aux_sym_6589 (by simp [hT, hB, h])
    have aux_sym_3145 : v ∉ finsetDef_122 (D 0 1) := fun h => aux_sym_6589 (by simp [hT, hB, h])
    exact ⟨hunit v (h_step_31870 1 2 (by decide)) h12, hunit v (h_step_31870 2 0 (by decide)) h_step_41701,
      hunit v (h_step_31870 0 1 (by decide)) aux_sym_3145⟩
  have hN : -(D 1 2 * ℓ 0) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (h_step_31870 1 2 (by decide)) (h_step_22800 0))
  have h_step_30864 : D 2 0 * ℓ 1 ≠ 0 := mul_ne_zero (h_step_31870 2 0 (by decide)) (h_step_22800 1)
  have hdiff : -(D 1 2 * ℓ 0) - D 2 0 * ℓ 1 = D 0 1 * ℓ 2 := by
    simp only [h_step_7547, h_step_46911]
    ring
  have h_step_20444 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) ≠ 0 := div_ne_zero hN h_step_30864
  have h_step_11451 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq h_step_30864]
    intro h
    rw [h, sub_self] at hdiff
    exact mul_ne_zero (h_step_31870 0 1 (by decide)) (h_step_22800 2) hdiff.symm
  have h_step_44822 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) - 1 = D 0 1 * ℓ 2 / (D 2 0 * ℓ 1) := by
    rw [div_sub_one h_step_30864, hdiff]
  have h_step_13447 : finrankIdealLogDef_6 (-(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1)) ≤ aux_decl_841 T := by
    refine le_of_finset_lem_89 T fun v aux_sym_6589 => ⟨?_, ?_⟩
    · rw [map_div₀, Valuation.map_neg, map_mul, map_mul, (h_step_38058 v aux_sym_6589).1, (h_step_38058 v aux_sym_6589).2.1,
        h_step_7147 v aux_sym_6589 0, h_step_7147 v aux_sym_6589 1]
      simp
    · rw [h_step_44822, map_div₀, map_mul, map_mul, (h_step_38058 v aux_sym_6589).2.1, (h_step_38058 v aux_sym_6589).2.2, h_step_7147 v aux_sym_6589 1,
        h_step_7147 v aux_sym_6589 2]
      simp
  have h_step_3891 : aux_decl_841 h_step_30376 ≤ ht μ := by
    have h := le_of_exp_finset_lem hμ h_step_30376 1 fun v aux_sym_6589 => by
      rw [hTμ, Finset.mem_filter] at aux_sym_6589
      have aux_sym_8036 : v.valuation L μ ≠ 1 := (aux_iff_lem_416 hμ).1 aux_sym_6589.1
      have h_step_25088 := le_of_number_field_poly_lem_12 v n (hint v) (hx v aux_sym_6589.2) (h_step_3067 v aux_sym_6589.2)
      rw [hF, map_mul, hw.2 v aux_sym_6589.2, mul_one] at h_step_25088
      simpa using aux_sym_7880 (lt_of_le_of_ne h_step_25088 aux_sym_8036)
    simpa using h
  have h_step_50523 : aux_decl_841 B ≤ 2 * (ht (p 0) + ht (p 1) + ht (p 2) + ht (D 1 2) + ht (D 2 0) +
      ht (D 0 1)) := by
    have u1 := le_of_finset_lem_10 (finsetDef_122 (p 0) ∪ finsetDef_122 (p 1) ∪ finsetDef_122 (p 2) ∪
      finsetDef_122 (D 1 2) ∪ finsetDef_122 (D 2 0)) (finsetDef_122 (D 0 1))
    have aux_sym_8753 := le_of_finset_lem_10 (finsetDef_122 (p 0) ∪ finsetDef_122 (p 1) ∪ finsetDef_122 (p 2) ∪
      finsetDef_122 (D 1 2)) (finsetDef_122 (D 2 0))
    have aux_sym_10939 := le_of_finset_lem_10 (finsetDef_122 (p 0) ∪ finsetDef_122 (p 1) ∪
      finsetDef_122 (p 2)) (finsetDef_122 (D 1 2))
    have u4 := le_of_finset_lem_10 (finsetDef_122 (p 0) ∪ finsetDef_122 (p 1)) (finsetDef_122 (p 2))
    have h_step_45198 := le_of_finset_lem_10 (finsetDef_122 (p 0)) (finsetDef_122 (p 1))
    have s0 := aux_sym_8866 (p 0)
    have s1 := aux_sym_8866 (p 1)
    have s2 := aux_sym_8866 (p 2)
    have aux_sym_7098 := aux_sym_8866 (D 1 2)
    have aux_sym_9858 := aux_sym_8866 (D 2 0)
    have aux_sym_4813 := aux_sym_8866 (D 0 1)
    rw [hB]
    linarith
  have h_step_24761 : aux_decl_841 T ≤ aux_decl_841 S + ht μ + aux_decl_841 B := by
    have u1 := le_of_finset_lem_10 (S ∪ h_step_30376) B
    have aux_sym_8753 := le_of_finset_lem_10 S h_step_30376
    rw [hT]
    linarith
  have h_step_39816 : ∀ i j, ht (D i j) ≤ ht (p i) + ht (q j) + ht (p j) + ht (q i) + Real.log 2 := by
    intro i j
    have h1 := log_le_lem_657 (p i * q j) (p j * q i)
    have h2 := aux_sym_8418 (p i) (q j)
    have h3 := aux_sym_8418 (p j) (q i)
    rw [h_step_7547]
    linarith
  have aux_sym_7560 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have h_step_24669 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have aux_sym_6395 : -(D 1 2 * q 0) * -(D 2 0 * p 1) - D 1 2 * p 0 * (D 2 0 * q 1) ≠ 0 := by
    have h : -(D 1 2 * q 0) * -(D 2 0 * p 1) - D 1 2 * p 0 * (D 2 0 * q 1) =
        D 1 2 * D 2 0 * D 1 0 := by
      simp only [h_step_7547]
      ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (h_step_31870 1 2 (by decide)) (h_step_31870 2 0 (by decide)))
      (h_step_31870 1 0 (by decide))
  have h_step_6322 := log_le_of_number_field_lem_31 (-(D 1 2 * q 0)) (D 1 2 * p 0) (D 2 0 * q 1)
    (-(D 2 0 * p 1)) x z aux_sym_6395
  have h_step_32085 : (-(D 1 2 * q 0) * x + D 1 2 * p 0 * z) / (D 2 0 * q 1 * x + -(D 2 0 * p 1) * z) =
      -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) := by
    congr 1 <;> (simp only [h_step_46911]; ring)
  rw [h_step_32085, aux_sym_1665, aux_sym_1665] at h_step_6322
  have m1 := aux_sym_8418 (D 1 2) (q 0)
  have aux_sym_1112 := aux_sym_8418 (D 1 2) (p 0)
  have aux_sym_9946 := aux_sym_8418 (D 2 0) (q 1)
  have aux_sym_3185 := aux_sym_8418 (D 2 0) (p 1)
  have habc := hA _ h_step_20444 h_step_11451
  have aux_sym_8050 := h_step_39816 1 2
  have h_step_3826 := h_step_39816 2 0
  have aux_sym_7647 := h_step_39816 0 1
  have hp0 := aux_sym_6339 (p 0)
  have hp1 := aux_sym_6339 (p 1)
  have hp2 := aux_sym_6339 (p 2)
  have aux_sym_2439 := aux_sym_6339 (q 0)
  have aux_sym_1386 := aux_sym_6339 (q 1)
  have aux_sym_5010 := aux_sym_6339 (q 2)
  simp only [Fin.sum_univ_three]
  have h_step_34892 : finrankIdealLogDef_6 (-(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1)) ≤ aux_decl_841 S + ht μ +
      (8 * (ht (p 0) + ht (q 0) + (ht (p 1) + ht (q 1)) + (ht (p 2) + ht (q 2))) + 6) := by
    linarith
  have := mul_le_mul_of_nonneg_left h_step_34892 (by linarith : (0 : ℝ) ≤ 1 + ε)
  nlinarith

end AuxNs482
