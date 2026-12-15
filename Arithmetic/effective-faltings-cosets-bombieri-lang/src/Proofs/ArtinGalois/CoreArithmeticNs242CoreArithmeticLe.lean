module
public import Proofs.ArtinGalois.CorollariesFieldCoeffSum4
public import Proofs.WittSubspace.CorollariesFinrankLt70
public import Proofs.AbelianHeights.CorollariesAbelianHeightsLePart10
public import Proofs.WittSubspace.CorollariesInfPlaceProd
public import Proofs.AbelianHeights.CorollariesPrimeSpectrumAbsPart4
public import Proofs.ArtinGalois.CorollariesFinrankNatDegPart2
public import Proofs.AbelianHeights.CorollariesLogLe1148
public import Proofs.AbelianHeights.CorollariesAbelianHeightsEqPart52
public import Proofs.ArtinGalois.CorollariesHelpersIdealNormIdeal

@[expose] public section

namespace CoreArithmeticNs242

open NumberField IsDedekindDomain Module Polynomial AbcStatement Corollaries IntermediateField

private noncomputable def IsCoreArithmeticLePred36 (d n : ℕ) : ℝ :=
  2 * d * n ^ 4 * ((d * n ^ 3 + 1) * (n + 2) + 1)

private theorem discr_log_abs_le_lem_32 (d n : ℕ) : 0 ≤ IsCoreArithmeticLePred36 d n := by
  unfold IsCoreArithmeticLePred36
  positivity

private theorem discr_abs_le_lem_22 (K : Type) [Field K] [NumberField K] :
    0 ≤ Real.log |(discr K : ℝ)| := by
  apply Real.log_nonneg
  have h := Int.one_le_abs (discr_ne_zero K)
  exact_mod_cast h

private theorem log_sum_le_lem_78 {F K Ω : Type} [Field F] [NumberField F] [Field K] [NumberField K]
    [Field Ω] [Algebra F Ω] (φ : F →+* K) (ι : K →+* Ω) (hι : ι.comp φ = algebraMap F Ω)
    {f : F[X]} (hf : f ≠ 0) {n : ℕ} (matrix_eq_lem_224 : f.natDegree ≤ n) {x : K} (hx : aeval (ι x) f = 0) :
    ht x ≤ (n + 2) * (1 + coeffNatDegSumDef_6 f) := by
  let : Algebra F K := φ.toAlgebra
  have hlc : f.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hf
  have hxf : aeval x f = 0 := by
    apply ι.injective
    rw [map_zero, aeval_def, hom_eval₂, RingHom.algebraMap_toAlgebra, hι, ← aeval_def, hx]
  have hxg : aeval x (f * C f.leadingCoeff⁻¹) = 0 := by
    rw [map_mul, hxf, zero_mul]
  have h1 := log_le_lem_1480 (monic_mul_leadingCoeff_inv hf) hxg
  have sum_le_lem_332 : ∀ i, 0 ≤ ht (f.coeff i) := fun i => log_height_le_lem_88 _
  have hS0 : 0 ≤ coeffNatDegSumDef_6 f := Finset.sum_nonneg fun i _ => sum_le_lem_332 i
  have hlead : ht f.leadingCoeff ≤ coeffNatDegSumDef_6 f :=
    Finset.single_le_sum (fun i _ => sum_le_lem_332 i) (Finset.self_mem_range_succ _)
  have h2 : coeffNatDegSumDef_6 (f * C f.leadingCoeff⁻¹) ≤
      coeffNatDegSumDef_6 f + (f.natDegree + 1) * ht f.leadingCoeff := by
    unfold coeffNatDegSumDef_6
    rw [natDegree_mul_C (inv_ne_zero hlc)]
    calc ∑ i ∈ Finset.range (f.natDegree + 1), ht ((f * C f.leadingCoeff⁻¹).coeff i)
        ≤ ∑ i ∈ Finset.range (f.natDegree + 1), (ht (f.coeff i) + ht f.leadingCoeff) := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [coeff_mul_C]
          calc ht (f.coeff i * f.leadingCoeff⁻¹) ≤ ht (f.coeff i) + ht f.leadingCoeff⁻¹ :=
                log_height_le_lem_132 _ _
            _ = ht (f.coeff i) + ht f.leadingCoeff := by rw [log_height_eq_lem_14]
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
  have IsPolyCoeffNatDegLePred6 : (f.natDegree : ℝ) + 1 ≤ n + 1 := by
    have : (f.natDegree : ℝ) ≤ n := by exact_mod_cast matrix_eq_lem_224
    linarith
  have h_ne_zero_hyp_608 : 0 ≤ ht f.leadingCoeff := log_height_le_lem_88 _
  have h3 : (f.natDegree + 1 : ℝ) * ht f.leadingCoeff ≤ (n + 1) * coeffNatDegSumDef_6 f :=
    mul_le_mul IsPolyCoeffNatDegLePred6 hlead h_ne_zero_hyp_608 (by positivity)
  have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9
    linarith
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := n.cast_nonneg
  nlinarith

private theorem artin_galois_prop_lem_548 {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    {α : Ω} (hα : IsIntegral K α) : NumberField K⟮α⟯ := by
  have : FiniteDimensional K K⟮α⟯ := adjoin.finiteDimensional hα
  have : CharZero K⟮α⟯ := charZero_of_injective_algebraMap (algebraMap K K⟮α⟯).injective
  have : FiniteDimensional ℚ K⟮α⟯ := Module.Finite.trans K K⟮α⟯
  exact ⟨⟩

private theorem artin_galois_eq_lem_6 {K Ω : Type} [Field K] [Field Ω] [Algebra K Ω] (α : Ω) :
    adjoin K ({AdjoinSimple.gen K α} : Set K⟮α⟯) = ⊤ := by
  apply lift_injective
  rw [lift_adjoin_simple, lift_top, AdjoinSimple.coe_gen]

private theorem discr_finrank_le_of_nat_deg_lem (hD : DiscrFinrankLogStruct48) {K Ω : Type} [Field K] [NumberField K] [Field Ω]
    [Algebra K Ω] {d n : ℕ} {S : ℝ} (hS : 0 ≤ S) {g : K[X]} (hg : g ≠ 0) (hgn : g.natDegree ≤ n)
    {α : Ω} (hα : aeval α g = 0) [NumberField K⟮α⟯] (h_det_mem_hyp : finrank ℚ K ≤ d * n ^ 2)
    (h_eq_hyp_7622 : ht (AdjoinSimple.gen K α) ≤ (n + 2) * (1 + S)) :
    finrank K K⟮α⟯ ≤ n ∧
      Real.log |(discr K⟮α⟯ : ℝ)| ≤ n * Real.log |(discr K : ℝ)| + IsCoreArithmeticLePred36 d n * (1 + S) := by
  have hint : IsIntegral K α := (show IsAlgebraic K α from ⟨g, hg, hα⟩).isIntegral
  have hm : finrank K K⟮α⟯ ≤ n := by
    rw [adjoin.finrank hint]
    exact (natDegree_le_of_dvd (minpoly.dvd K α hα) hg).trans hgn
  refine ⟨hm, ?_⟩
  have h := hD K K⟮α⟯ (AdjoinSimple.gen K α) (artin_galois_eq_lem_6 α)
  have hD0 := discr_abs_le_lem_22 K
  have infPlaceFinPlaceDiscrDef : 0 ≤ ht (AdjoinSimple.gen K α) := log_height_le_lem_88 _
  have h_abs_hyp_162 : (finrank K K⟮α⟯ : ℝ) ≤ n := by exact_mod_cast hm
  have hdR : (finrank ℚ K : ℝ) ≤ d * n ^ 2 := by exact_mod_cast h_det_mem_hyp
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := n.cast_nonneg
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := d.cast_nonneg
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
    _ = n * Real.log |(discr K : ℝ)| + IsCoreArithmeticLePred36 d n * (1 + S) := by
        unfold IsCoreArithmeticLePred36
        ring

private theorem discr_finrank_log_exists_lem_6 (hD : DiscrFinrankLogStruct48) (d n : ℕ) : ∃ C : ℝ,
    C = (n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * IsCoreArithmeticLePred36 d n + (n + 2) ∧ 0 ≤ C ∧
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
    ∀ f : F[X], f.natDegree ≤ n → 3 ≤ artinGaloisDef_202 (AlgebraicClosure F) n f →
      (∀ i, IsIntegral ℤ (f.coeff i)) →
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (p q : Fin 3 → L),
      finrank ℚ L ≤ d * n ^ 3 ∧
      Real.log |(discr L : ℝ)| ≤ C * (1 + coeffNatDegSumDef_6 f + Real.log |(discr F : ℝ)|) ∧
      (∀ i, ht (p i) + ht (q i) ≤ C * (1 + coeffNatDegSumDef_6 f)) ∧
      (∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) ∧
      (∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
        (p i = 1 ∧ q i = 0 ∧ f.natDegree < n)) := by
  classical
  refine ⟨(n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * IsCoreArithmeticLePred36 d n + (n + 2), rfl,
    add_nonneg (add_nonneg (by positivity) (mul_nonneg (by positivity) (discr_log_abs_le_lem_32 d n)))
      (by positivity), ?_⟩
  intro F _ _ hd f matrix_eq_lem_224 h_card_hyp_132 _
  have hf : f ≠ 0 := by
    rintro rfl
    unfold artinGaloisDef_202 at h_card_hyp_132
    rw [rootSet_zero, Set.ncard_empty, natDegree_zero] at h_card_hyp_132
    split_ifs at h_card_hyp_132 <;> omega
  have hS : 0 ≤ coeffNatDegSumDef_6 f := Finset.sum_nonneg fun i _ => log_height_le_lem_88 _
  obtain ⟨a, ha, P, Q, hPQ, hdist⟩ : ∃ a : Fin 3 → AlgebraicClosure F, (∀ i, aeval (a i) f = 0) ∧
      ∃ P Q : Fin 3 → AlgebraicClosure F,
        (∀ i, (Q i = 1 ∧ P i = a i) ∨ (P i = 1 ∧ Q i = 0 ∧ f.natDegree < n)) ∧
        ∀ i j, i ≠ j → P i * Q j - P j * Q i ≠ 0 := by
    have hfin : (f.rootSet (AlgebraicClosure F)).Finite := rootSet_finite f _
    have hmem : ∀ x ∈ f.rootSet (AlgebraicClosure F), aeval x f = 0 :=
      fun x hx => (mem_rootSet.1 hx).2
    unfold artinGaloisDef_202 at h_card_hyp_132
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
        simp only [h, ↓reduceIte, add_zero] at h_card_hyp_132
        omega
      have h2 : 1 < (f.rootSet (AlgebraicClosure F)).ncard := by
        simp only [hlt, ↓reduceIte] at h_card_hyp_132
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
    (fun x hx => (algebraMap F (AlgebraicClosure F)).injective (by rw [hx, map_zero]))).trans_le matrix_eq_lem_224
  have hint : ∀ i, IsIntegral F (a i) :=
    fun i => (show IsAlgebraic F (a i) from ⟨f, hf, ha i⟩).isIntegral
  have hdn : ∀ k : ℕ, k ≤ 2 → d * n ^ k ≤ d * n ^ 2 := fun k hk =>
    Nat.mul_le_mul_left d (Nat.pow_le_pow_right hn hk)
  set K₁ : IntermediateField F (AlgebraicClosure F) := F⟮a 0⟯
  have : NumberField K₁ := artin_galois_prop_lem_548 (hint 0)
  set g₁ : K₁[X] := f.map (algebraMap F K₁) with hg₁
  have h_lt_hyp_1140 : g₁ ≠ 0 := Polynomial.map_ne_zero hf
  have h_nat_deg_le_hyp_70 : g₁.natDegree ≤ n := by rw [hg₁, natDegree_map]; exact matrix_eq_lem_224
  have h_step_hyp_21802 : ∀ i, aeval (a i) g₁ = 0 := fun i => by rw [hg₁, aeval_map_algebraMap]; exact ha i
  set K₂ : IntermediateField K₁ (AlgebraicClosure F) := adjoin K₁ {a 1}
  have : NumberField K₂ := artin_galois_prop_lem_548 (IsIntegral.tower_top (A := K₁) (hint 1))
  set g₂ : K₂[X] := g₁.map (algebraMap K₁ K₂) with hg₂
  have h_le_hyp_2390 : g₂ ≠ 0 := Polynomial.map_ne_zero h_lt_hyp_1140
  have h_nat_deg_le_hyp_68 : g₂.natDegree ≤ n := by rw [hg₂, natDegree_map]; exact h_nat_deg_le_hyp_70
  have h_step_hyp_36912 : ∀ i, aeval (a i) g₂ = 0 := fun i => by rw [hg₂, aeval_map_algebraMap]; exact h_step_hyp_21802 i
  set K₃ : IntermediateField K₂ (AlgebraicClosure F) := adjoin K₂ {a 2}
  have : NumberField K₃ :=
    artin_galois_prop_lem_548 (IsIntegral.tower_top (A := K₂) (IsIntegral.tower_top (A := K₁) (hint 2)))
  let φ₁ : F →+* K₁ := algebraMap F K₁
  let φ₂ : F →+* K₂ := (algebraMap K₁ K₂).comp φ₁
  let φ₃ : F →+* K₃ := (algebraMap K₂ K₃).comp φ₂
  have hφ₁ : (algebraMap K₁ (AlgebraicClosure F)).comp φ₁ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have hφ₂ : (algebraMap K₂ (AlgebraicClosure F)).comp φ₂ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have h_eq_hyp_3580 : (algebraMap K₃ (AlgebraicClosure F)).comp φ₃ = algebraMap F (AlgebraicClosure F) :=
    RingHom.ext fun _ => rfl
  have h_eq_hyp_7622 : ∀ {K : Type} [Field K] [NumberField K] (φ : F →+* K) (ι : K →+* AlgebraicClosure F),
      ι.comp φ = algebraMap F (AlgebraicClosure F) → ∀ x : K, (∃ i, ι x = a i) →
        ht x ≤ (n + 2) * (1 + coeffNatDegSumDef_6 f) := by
    rintro K _ _ φ ι hι x ⟨i, hx⟩
    exact log_sum_le_lem_78 φ ι hι hf matrix_eq_lem_224 (by rw [hx]; exact ha i)
  obtain ⟨hm₁, h_le_hyp_11480⟩ := discr_finrank_le_of_nat_deg_lem (d := d) hD hS hf matrix_eq_lem_224 (ha 0) (by rw [hd]; simpa using hdn 0 (by norm_num))
    (h_eq_hyp_7622 φ₁ _ hφ₁ _ ⟨0, AdjoinSimple.algebraMap_gen F (a 0)⟩)
  have hd₁ : finrank ℚ K₁ ≤ d * n := by
    rw [← Module.finrank_mul_finrank ℚ F K₁, hd]
    exact Nat.mul_le_mul_left d hm₁
  obtain ⟨hm₂, h_le_hyp_440⟩ := discr_finrank_le_of_nat_deg_lem (d := d) hD hS h_lt_hyp_1140 h_nat_deg_le_hyp_70 (h_step_hyp_21802 1)
    (hd₁.trans (by simpa using hdn 1 (by norm_num)))
    (h_eq_hyp_7622 φ₂ _ hφ₂ _ ⟨1, AdjoinSimple.algebraMap_gen K₁ (a 1)⟩)
  have hd₂ : finrank ℚ K₂ ≤ d * n ^ 2 := by
    have : Module.Free K₁ K₂ := Module.Free.of_divisionRing K₁ K₂
    rw [← Module.finrank_mul_finrank ℚ K₁ K₂, pow_two, ← mul_assoc]
    exact Nat.mul_le_mul hd₁ hm₂
  obtain ⟨h_le_hyp_13718, h_le_hyp_740⟩ := discr_finrank_le_of_nat_deg_lem (d := d) hD hS h_le_hyp_2390 h_nat_deg_le_hyp_68 (h_step_hyp_36912 2) hd₂
    (h_eq_hyp_7622 φ₃ _ h_eq_hyp_3580 _ ⟨2, AdjoinSimple.algebraMap_gen K₂ (a 2)⟩)
  have hd₃ : finrank ℚ K₃ ≤ d * n ^ 3 := by
    have : Module.Free K₂ K₃ := Module.Free.of_divisionRing K₂ K₃
    rw [← Module.finrank_mul_finrank ℚ K₂ K₃, pow_succ, ← mul_assoc]
    exact Nat.mul_le_mul hd₂ h_le_hyp_13718
  have hmem : ∀ i, a i ∈ K₃ := by
    intro i
    fin_cases i
    · exact K₃.algebraMap_mem ⟨a 0, K₂.algebraMap_mem ⟨a 0, mem_adjoin_simple_self F (a 0)⟩⟩
    · exact K₃.algebraMap_mem ⟨a 1, mem_adjoin_simple_self K₁ (a 1)⟩
    · exact mem_adjoin_simple_self K₂ (a 2)
  have h_mem_hyp_1020 : ∀ i, P i ∈ K₃ := fun i => by
    rcases hPQ i with ⟨-, h⟩ | ⟨h, -, -⟩ <;> rw [h]
    · exact hmem i
    · exact K₃.one_mem
  have h_step_hyp_63258 : ∀ i, Q i ∈ K₃ := fun i => by
    rcases hPQ i with ⟨h, -⟩ | ⟨-, h, -⟩ <;> rw [h]
    · exact K₃.one_mem
    · exact K₃.zero_mem
  have hE := discr_log_abs_le_lem_32 d n
  have core_arithmetic_le_lem_1142 : (0 : ℝ) ≤ n := n.cast_nonneg
  have hC : (n : ℝ) + 2 ≤ (n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * IsCoreArithmeticLePred36 d n + (n + 2) := by
    have : 0 ≤ ((n : ℝ) ^ 2 + n + 1) * IsCoreArithmeticLePred36 d n := mul_nonneg (by positivity) hE
    nlinarith [pow_nonneg core_arithmetic_le_lem_1142 3]
  refine ⟨K₃, inferInstance, inferInstance, φ₃.toAlgebra, fun i => ⟨P i, h_mem_hyp_1020 i⟩,
    fun i => ⟨Q i, h_step_hyp_63258 i⟩, hd₃, ?_, ?_, ?_, ?_⟩
  · have h0 := discr_abs_le_lem_22 F
    have e₂ := h_le_hyp_440.trans (add_le_add (mul_le_mul_of_nonneg_left h_le_hyp_11480 core_arithmetic_le_lem_1142) le_rfl)
    have e₃ := h_le_hyp_740.trans (add_le_add (mul_le_mul_of_nonneg_left e₂ core_arithmetic_le_lem_1142) le_rfl)
    refine e₃.trans (le_of_sub_nonneg ?_)
    have key : ((n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * IsCoreArithmeticLePred36 d n + (n + 2)) *
          (1 + coeffNatDegSumDef_6 f + Real.log |(discr F : ℝ)|) -
        (n * (n * (n * Real.log |(discr F : ℝ)| + IsCoreArithmeticLePred36 d n * (1 + coeffNatDegSumDef_6 f)) +
          IsCoreArithmeticLePred36 d n * (1 + coeffNatDegSumDef_6 f)) + IsCoreArithmeticLePred36 d n * (1 + coeffNatDegSumDef_6 f)) =
        (n : ℝ) ^ 3 * (1 + coeffNatDegSumDef_6 f) +
          ((n : ℝ) ^ 2 + n + 1) * IsCoreArithmeticLePred36 d n * Real.log |(discr F : ℝ)| +
          (n + 2) * (1 + coeffNatDegSumDef_6 f + Real.log |(discr F : ℝ)|) := by
      ring
    rw [key]
    positivity
  · intro i
    dsimp only
    have hC' : ((n : ℝ) + 2) * (1 + coeffNatDegSumDef_6 f) ≤
        ((n : ℝ) ^ 3 + ((n : ℝ) ^ 2 + n + 1) * IsCoreArithmeticLePred36 d n + (n + 2)) * (1 + coeffNatDegSumDef_6 f) :=
      mul_le_mul_of_nonneg_right hC (by linarith)
    rcases hPQ i with ⟨hQ, hP⟩ | ⟨hP, hQ, -⟩
    · have hq : (⟨Q i, h_step_hyp_63258 i⟩ : K₃) = 1 := Subtype.ext hQ
      rw [hq, log_height_log_eq_zero_lem_2, add_zero]
      exact (h_eq_hyp_7622 φ₃ _ h_eq_hyp_3580 _ ⟨i, hP⟩).trans hC'
    · have hp : (⟨P i, h_mem_hyp_1020 i⟩ : K₃) = 1 := Subtype.ext hP
      have hq : (⟨Q i, h_step_hyp_63258 i⟩ : K₃) = 0 := Subtype.ext hQ
      rw [hp, hq, log_height_log_eq_zero_lem_2, mvpoly_poly_sum_ne_zero_lem_2, add_zero]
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
      rw [map_zero, eval_map, hom_eval₂, RingHom.algebraMap_toAlgebra, h_eq_hyp_3580, ← aeval_def]
      change aeval (P i) f = 0
      rw [hP]
      exact ha i
    · exact Or.inr ⟨Subtype.ext hP, Subtype.ext hQ, hlt⟩

def IsFinrankCoeffNatDegExistsPred4 (d n : ℕ) : ℕ :=
  n ^ 3 + (n ^ 2 + n + 1) * (2 * d * n ^ 4 * ((d * n ^ 3 + 1) * (n + 2) + 1)) + (n + 2)

theorem DiscrFinrankLogStruct (d n : ℕ) (F : Type) [Field F] [NumberField F]
    (hd : finrank ℚ F = d) (f : F[X]) (matrix_eq_lem_224 : f.natDegree ≤ n)
    (hroots : 3 ≤ artinGaloisDef_202 (AlgebraicClosure F) n f) (h_step_hyp_40776 : ∀ i, IsIntegral ℤ (f.coeff i)) :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L) (p q : Fin 3 → L),
      finrank ℚ L ≤ d * n ^ 3 ∧
      Real.log |(discr L : ℝ)| ≤
        IsFinrankCoeffNatDegExistsPred4 d n * (1 + coeffNatDegSumDef_6 f + Real.log |(discr F : ℝ)|) ∧
      (∀ i, ht (p i) + ht (q i) ≤ IsFinrankCoeffNatDegExistsPred4 d n * (1 + coeffNatDegSumDef_6 f)) ∧
      (∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0) ∧
      (∀ i, (q i = 1 ∧ (f.map (algebraMap F L)).IsRoot (p i)) ∨
        (p i = 1 ∧ q i = 0 ∧ f.natDegree < n)) := by
  obtain ⟨C, hCe, -, hC⟩ := discr_finrank_log_exists_lem_6 artin_galois_eq_lem_9402 d n
  have e : (IsFinrankCoeffNatDegExistsPred4 d n : ℝ) = C := by
    rw [hCe, IsFinrankCoeffNatDegExistsPred4, IsCoreArithmeticLePred36]
    push_cast
    ring
  rw [e]
  exact hC F hd f matrix_eq_lem_224 hroots h_step_hyp_40776

private theorem mvpoly_poly_prime_spectrum_le_lem {γ : WithZero (Multiplicative ℤ)} (h : γ < 1) : γ ≤ WithZero.exp (-1) := by
  rcases eq_or_ne γ 0 with rfl | h0
  · exact zero_le
  · rw [← WithZero.exp_log h0] at h ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at h
    rw [WithZero.exp_le_exp]
    omega

private theorem val_le_of_prime_spectrum_coeff_lem {L : Type} [Field L] [NumberField L]
    (v : HeightOneSpectrum (𝓞 L)) (n : ℕ) {g : L[X]} (hg : ∀ i, v.valuation L (g.coeff i) ≤ 1)
    {x z : L} (hx : v.valuation L x ≤ 1) (hz : v.valuation L z ≤ 1) :
    v.valuation L (coeffSumDef_4 n g x z) ≤ 1 := by
  unfold coeffSumDef_4
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [map_mul, map_mul, map_pow, map_pow]
  exact mul_le_one' (mul_le_one' (hg i) (pow_le_one' hx _)) (pow_le_one' hz _)

open Classical in
theorem artin_galois_prop_of_prime_spectrum_discr_lem {L : Type} [Field L] [NumberField L] {ε A : ℝ}
    (hA : ∀ y : L, y ≠ 0 → y ≠ 1 →
      ht y ≤ (1 + ε) * logarithmicRadical y + A * (1 + Real.log |(discr L : ℝ)|))
    (hε : 0 ≤ ε) {n : ℕ} {g : L[X]} (hg : g.natDegree ≤ n)
    (h_step_hyp_40776 : ∀ i, IsIntegral ℤ (g.coeff i)) (p q : Fin 3 → L)
    (hD : ∀ i j, i ≠ j → p i * q j - p j * q i ≠ 0)
    (matrix_linear_exists_lem_288 : ∀ i, (q i = 1 ∧ g.IsRoot (p i)) ∨ (p i = 1 ∧ q i = 0 ∧ g.natDegree < n))
    (S : Finset (HeightOneSpectrum (𝓞 L))) (μ w x z : L) (hμ : μ ≠ 0) (hw : AbelianHeightsNs324 S w)
    (hz : z ≠ 0) (hx : WittSubspaceNs1100 S x) (h_step_hyp_3496 : WittSubspaceNs1100 S z)
    (hF : coeffSumDef_4 n g x z = μ * w) :
    ht (x / z) ≤ (1 + ε) * (primeSpectrumIdealNormIdealDef_10 S + ht μ) +
      (1 + ε) * (8 * ∑ i, (ht (p i) + ht (q i)) + 6) +
      A * (1 + Real.log |(discr L : ℝ)|) + 5 * ∑ i, (ht (p i) + ht (q i)) + 5 := by
  obtain ⟨D, h_step_hyp_8568⟩ : ∃ D : Fin 3 → Fin 3 → L, D = fun i j => p i * q j - p j * q i := ⟨_, rfl⟩
  obtain ⟨ℓ, h_step_hyp_52982⟩ : ∃ ℓ : Fin 3 → L, ℓ = fun i => q i * x - p i * z := ⟨_, rfl⟩
  have h_finrank_ne_zero_hyp_2 : ∀ i j, i ≠ j → D i j ≠ 0 := fun i j h => by simpa [h_step_hyp_8568] using hD i j h
  have h_abs_eq_hyp_10 : w ≠ 0 := hw.1
  have h_ne_zero_hyp_796 : ∀ i, ℓ i ≠ 0 := by
    intro i
    rcases matrix_linear_exists_lem_288 i with ⟨hq, hr⟩ | ⟨hp, hq, -⟩
    · intro h0
      have hxz : x / z = p i := by
        have : x = p i * z := by simpa [h_step_hyp_52982, hq, sub_eq_zero] using h0
        rw [this, mul_div_cancel_right₀ _ hz]
      have := abelian_heights_eq_of_nat_deg_lem hg x hz
      rw [hxz, hr.eq_zero, mul_zero, hF] at this
      exact mul_ne_zero hμ h_abs_eq_hyp_10 this
    · simpa [h_step_hyp_52982, hp, hq] using hz
  set h_matrix_hyp_40 := (primeSpectrumFinPlaceValDef μ).filter (· ∉ S) with hTμ
  set B := primeSpectrumFinPlaceValDef (p 0) ∪ primeSpectrumFinPlaceValDef (p 1) ∪ primeSpectrumFinPlaceValDef (p 2) ∪
    primeSpectrumFinPlaceValDef (D 1 2) ∪ primeSpectrumFinPlaceValDef (D 2 0) ∪ primeSpectrumFinPlaceValDef (D 0 1) with hB
  set T := S ∪ h_matrix_hyp_40 ∪ B with hT
  have hint : ∀ (v : HeightOneSpectrum (𝓞 L)) i, v.valuation L (g.coeff i) ≤ 1 :=
    fun v i => val_le_of_prime_spectrum_lem_26 v (h_step_hyp_40776 i)
  have hunit : ∀ {y : L} (v : HeightOneSpectrum (𝓞 L)), y ≠ 0 → v ∉ primeSpectrumFinPlaceValDef y →
      v.valuation L y = 1 := fun {y} v hy core_arithmetic_eq_lem_15176 => by
    by_contra h
    exact core_arithmetic_eq_lem_15176 ((val_iff_of_prime_spectrum_lem_14 hy).2 h)
  have hle : ∀ {y : L} (v : HeightOneSpectrum (𝓞 L)), v ∉ primeSpectrumFinPlaceValDef y →
      v.valuation L y ≤ 1 := fun {y} v core_arithmetic_eq_lem_15176 => by
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · exact (hunit v hy core_arithmetic_eq_lem_15176).le
  have h_step_hyp_8132 : ∀ v ∉ T, ∀ i, v.valuation L (ℓ i) = 1 := by
    intro v core_arithmetic_eq_lem_15176 i
    have h_mem_hyp_2832 : v ∉ S := fun h => core_arithmetic_eq_lem_15176 (by simp [hT, h])
    have h_step_hyp_63228 : v ∉ h_matrix_hyp_40 := fun h => core_arithmetic_eq_lem_15176 (by simp [hT, h])
    have hp0 : v ∉ primeSpectrumFinPlaceValDef (p 0) := fun h => core_arithmetic_eq_lem_15176 (by simp [hT, hB, h])
    have hp1 : v ∉ primeSpectrumFinPlaceValDef (p 1) := fun h => core_arithmetic_eq_lem_15176 (by simp [hT, hB, h])
    have hp2 : v ∉ primeSpectrumFinPlaceValDef (p 2) := fun h => core_arithmetic_eq_lem_15176 (by simp [hT, hB, h])
    have h_val_hyp_204 : v.valuation L μ = 1 := by
      refine hunit v hμ fun h => h_step_hyp_63228 ?_
      simp [hTμ, h, h_mem_hyp_2832]
    have h_step_hyp_38258 : v.valuation L (coeffSumDef_4 n g x z) = 1 := by
      rw [hF, map_mul, h_val_hyp_204, hw.2 v h_mem_hyp_2832, one_mul]
    have h_step_hyp_45388 : ∀ j, v.valuation L (p j) ≤ 1 := by
      intro j
      fin_cases j
      · exact hle v hp0
      · exact hle v hp1
      · exact hle v hp2
    rcases matrix_linear_exists_lem_288 i with ⟨hq, hr⟩ | ⟨hp, hq, hlt⟩
    · simpa [h_step_hyp_52982, hq] using
        val_eq_of_prime_spectrum_coeff_lem_4 v hg (hint v) hr (h_step_hyp_45388 i) (hx v h_mem_hyp_2832) (h_step_hyp_3496 v h_mem_hyp_2832) h_step_hyp_38258
    · simpa [h_step_hyp_52982, hp, hq] using
        val_eq_of_prime_spectrum_coeff_lem v hlt (hint v) (hx v h_mem_hyp_2832) (h_step_hyp_3496 v h_mem_hyp_2832) h_step_hyp_38258
  have h_step_hyp_43102 : ∀ v ∉ T, v.valuation L (D 1 2) = 1 ∧ v.valuation L (D 2 0) = 1 ∧
      v.valuation L (D 0 1) = 1 := by
    intro v core_arithmetic_eq_lem_15176
    have h12 : v ∉ primeSpectrumFinPlaceValDef (D 1 2) := fun h => core_arithmetic_eq_lem_15176 (by simp [hT, hB, h])
    have h_le_hyp_11598 : v ∉ primeSpectrumFinPlaceValDef (D 2 0) := fun h => core_arithmetic_eq_lem_15176 (by simp [hT, hB, h])
    have matrix_linear_le_lem_662 : v ∉ primeSpectrumFinPlaceValDef (D 0 1) := fun h => core_arithmetic_eq_lem_15176 (by simp [hT, hB, h])
    exact ⟨hunit v (h_finrank_ne_zero_hyp_2 1 2 (by decide)) h12, hunit v (h_finrank_ne_zero_hyp_2 2 0 (by decide)) h_le_hyp_11598,
      hunit v (h_finrank_ne_zero_hyp_2 0 1 (by decide)) matrix_linear_le_lem_662⟩
  have hN : -(D 1 2 * ℓ 0) ≠ 0 := neg_ne_zero.2 (mul_ne_zero (h_finrank_ne_zero_hyp_2 1 2 (by decide)) (h_ne_zero_hyp_796 0))
  have h_exists_hyp_264 : D 2 0 * ℓ 1 ≠ 0 := mul_ne_zero (h_finrank_ne_zero_hyp_2 2 0 (by decide)) (h_ne_zero_hyp_796 1)
  have hdiff : -(D 1 2 * ℓ 0) - D 2 0 * ℓ 1 = D 0 1 * ℓ 2 := by
    simp only [h_step_hyp_8568, h_step_hyp_52982]
    ring
  have h_le_hyp_5692 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) ≠ 0 := div_ne_zero hN h_exists_hyp_264
  have h_step_hyp_12986 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) ≠ 1 := by
    rw [Ne, div_eq_one_iff_eq h_exists_hyp_264]
    intro h
    rw [h, sub_self] at hdiff
    exact mul_ne_zero (h_finrank_ne_zero_hyp_2 0 1 (by decide)) (h_ne_zero_hyp_796 2) hdiff.symm
  have h_step_hyp_50622 : -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) - 1 = D 0 1 * ℓ 2 / (D 2 0 * ℓ 1) := by
    rw [div_sub_one h_exists_hyp_264, hdiff]
  have h_step_hyp_15220 : logarithmicRadical (-(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1)) ≤ primeSpectrumIdealNormIdealDef_10 T := by
    refine abelian_heights_le_of_prime_spectrum_val_lem_10 T fun v core_arithmetic_eq_lem_15176 => ⟨?_, ?_⟩
    · rw [map_div₀, Valuation.map_neg, map_mul, map_mul, (h_step_hyp_43102 v core_arithmetic_eq_lem_15176).1, (h_step_hyp_43102 v core_arithmetic_eq_lem_15176).2.1,
        h_step_hyp_8132 v core_arithmetic_eq_lem_15176 0, h_step_hyp_8132 v core_arithmetic_eq_lem_15176 1]
      simp
    · rw [h_step_hyp_50622, map_div₀, map_mul, map_mul, (h_step_hyp_43102 v core_arithmetic_eq_lem_15176).2.1, (h_step_hyp_43102 v core_arithmetic_eq_lem_15176).2.2, h_step_hyp_8132 v core_arithmetic_eq_lem_15176 1,
        h_step_hyp_8132 v core_arithmetic_eq_lem_15176 2]
      simp
  have h_le_hyp_1078 : primeSpectrumIdealNormIdealDef_10 h_matrix_hyp_40 ≤ ht μ := by
    have h := witt_subspace_le_of_prime_spectrum_val_lem hμ h_matrix_hyp_40 1 fun v core_arithmetic_eq_lem_15176 => by
      rw [hTμ, Finset.mem_filter] at core_arithmetic_eq_lem_15176
      have coeff_ne_zero_of_val_lem : v.valuation L μ ≠ 1 := (val_iff_of_prime_spectrum_lem_14 hμ).1 core_arithmetic_eq_lem_15176.1
      have h_le_hyp_6994 := val_le_of_prime_spectrum_coeff_lem v n (hint v) (hx v core_arithmetic_eq_lem_15176.2) (h_step_hyp_3496 v core_arithmetic_eq_lem_15176.2)
      rw [hF, map_mul, hw.2 v core_arithmetic_eq_lem_15176.2, mul_one] at h_le_hyp_6994
      simpa using mvpoly_poly_prime_spectrum_le_lem (lt_of_le_of_ne h_le_hyp_6994 coeff_ne_zero_of_val_lem)
    simpa using h
  have h_eq_hyp_8844 : primeSpectrumIdealNormIdealDef_10 B ≤ 2 * (ht (p 0) + ht (p 1) + ht (p 2) + ht (D 1 2) + ht (D 2 0) +
      ht (D 0 1)) := by
    have u1 := witt_subspace_le_of_prime_spectrum_lem (primeSpectrumFinPlaceValDef (p 0) ∪ primeSpectrumFinPlaceValDef (p 1) ∪ primeSpectrumFinPlaceValDef (p 2) ∪
      primeSpectrumFinPlaceValDef (D 1 2) ∪ primeSpectrumFinPlaceValDef (D 2 0)) (primeSpectrumFinPlaceValDef (D 0 1))
    have core_arithmetic_eq_lem_20322 := witt_subspace_le_of_prime_spectrum_lem (primeSpectrumFinPlaceValDef (p 0) ∪ primeSpectrumFinPlaceValDef (p 1) ∪ primeSpectrumFinPlaceValDef (p 2) ∪
      primeSpectrumFinPlaceValDef (D 1 2)) (primeSpectrumFinPlaceValDef (D 2 0))
    have wittMvpolyPolyDef_84 := witt_subspace_le_of_prime_spectrum_lem (primeSpectrumFinPlaceValDef (p 0) ∪ primeSpectrumFinPlaceValDef (p 1) ∪
      primeSpectrumFinPlaceValDef (p 2)) (primeSpectrumFinPlaceValDef (D 1 2))
    have u4 := witt_subspace_le_of_prime_spectrum_lem (primeSpectrumFinPlaceValDef (p 0) ∪ primeSpectrumFinPlaceValDef (p 1)) (primeSpectrumFinPlaceValDef (p 2))
    have h_lt_hyp_1872 := witt_subspace_le_of_prime_spectrum_lem (primeSpectrumFinPlaceValDef (p 0)) (primeSpectrumFinPlaceValDef (p 1))
    have s0 := abs_le_lem_1994 (p 0)
    have s1 := abs_le_lem_1994 (p 1)
    have s2 := abs_le_lem_1994 (p 2)
    have witt_subspace_eq_lem_2272 := abs_le_lem_1994 (D 1 2)
    have witt_subspace_eq_lem_3180 := abs_le_lem_1994 (D 2 0)
    have witt_subspace_le_lem_560 := abs_le_lem_1994 (D 0 1)
    rw [hB]
    linarith
  have h_le_hyp_6890 : primeSpectrumIdealNormIdealDef_10 T ≤ primeSpectrumIdealNormIdealDef_10 S + ht μ + primeSpectrumIdealNormIdealDef_10 B := by
    have u1 := witt_subspace_le_of_prime_spectrum_lem (S ∪ h_matrix_hyp_40) B
    have core_arithmetic_eq_lem_20322 := witt_subspace_le_of_prime_spectrum_lem S h_matrix_hyp_40
    rw [hT]
    linarith
  have h_eq_hyp_6942 : ∀ i j, ht (D i j) ≤ ht (p i) + ht (q j) + ht (p j) + ht (q i) + Real.log 2 := by
    intro i j
    have h1 := abelian_heights_le_lem_870 (p i * q j) (p j * q i)
    have h2 := log_height_le_lem_132 (p i) (q j)
    have h3 := log_height_le_lem_132 (p j) (q i)
    rw [h_step_hyp_8568]
    linarith
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
  have h_log_eq_hyp_10 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have diff_det_eq_of_matrix_lem_6 : -(D 1 2 * q 0) * -(D 2 0 * p 1) - D 1 2 * p 0 * (D 2 0 * q 1) ≠ 0 := by
    have h : -(D 1 2 * q 0) * -(D 2 0 * p 1) - D 1 2 * p 0 * (D 2 0 * q 1) =
        D 1 2 * D 2 0 * D 1 0 := by
      simp only [h_step_hyp_8568]
      ring
    rw [h]
    exact mul_ne_zero (mul_ne_zero (h_finrank_ne_zero_hyp_2 1 2 (by decide)) (h_finrank_ne_zero_hyp_2 2 0 (by decide)))
      (h_finrank_ne_zero_hyp_2 1 0 (by decide))
  have h_step_hyp_7210 := log_le_lem_1148 (-(D 1 2 * q 0)) (D 1 2 * p 0) (D 2 0 * q 1)
    (-(D 2 0 * p 1)) x z diff_det_eq_of_matrix_lem_6
  have h_step_hyp_36368 : (-(D 1 2 * q 0) * x + D 1 2 * p 0 * z) / (D 2 0 * q 1 * x + -(D 2 0 * p 1) * z) =
      -(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1) := by
    congr 1 <;> (simp only [h_step_hyp_52982]; ring)
  rw [h_step_hyp_36368, log_height_le_lem_20, log_height_le_lem_20] at h_step_hyp_7210
  have m1 := log_height_le_lem_132 (D 1 2) (q 0)
  have log_sum_prod_exists_lem := log_height_le_lem_132 (D 1 2) (p 0)
  have abelian_heights_eq_lem_2914 := log_height_le_lem_132 (D 2 0) (q 1)
  have val_fld_1812 := log_height_le_lem_132 (D 2 0) (p 1)
  have habc := hA _ h_le_hyp_5692 h_step_hyp_12986
  have polynomial_rings_eq_lem_5398 := h_eq_hyp_6942 1 2
  have h_eq_hyp_630 := h_eq_hyp_6942 2 0
  have mvpoly_poly_fld_10 := h_eq_hyp_6942 0 1
  have hp0 := log_height_le_lem_88 (p 0)
  have hp1 := log_height_le_lem_88 (p 1)
  have hp2 := log_height_le_lem_88 (p 2)
  have polynomial_rings_eq_lem_1442 := log_height_le_lem_88 (q 0)
  have polynomial_rings_eq_lem_774 := log_height_le_lem_88 (q 1)
  have norm_le_lem_540 := log_height_le_lem_88 (q 2)
  simp only [Fin.sum_univ_three]
  have h_eq_hyp_6070 : logarithmicRadical (-(D 1 2 * ℓ 0) / (D 2 0 * ℓ 1)) ≤ primeSpectrumIdealNormIdealDef_10 S + ht μ +
      (8 * (ht (p 0) + ht (q 0) + (ht (p 1) + ht (q 1)) + (ht (p 2) + ht (q 2))) + 6) := by
    linarith
  have := mul_le_mul_of_nonneg_left h_eq_hyp_6070 (by linarith : (0 : ℝ) ≤ 1 + ε)
  nlinarith

end CoreArithmeticNs242
