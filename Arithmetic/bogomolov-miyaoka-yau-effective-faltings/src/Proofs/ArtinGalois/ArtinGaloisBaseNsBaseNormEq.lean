import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8.ArtinGaloisBaseNs

open CoreArithmeticNs3662 IntermediateField
open scoped NNReal Pointwise Classical

variable {K : Type} [Field K]

theorem norm_eq_lem (w : K → ℝ≥0) (hmul : ∀ x y, w (x * y) = w x * w y) (A B : Finset K) :
    (A * B).sup w = A.sup w * B.sup w := by
  apply le_antisymm
  · refine Finset.sup_le fun x hx => ?_
    obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_mul.mp hx
    rw [hmul]
    exact mul_le_mul' (Finset.le_sup ha) (Finset.le_sup hb)
  · rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    rcases B.eq_empty_or_nonempty with rfl | hB
    · simp
    obtain ⟨a, ha, matrix_linear_eq_lem_13958⟩ := Finset.exists_mem_eq_sup A hA w
    obtain ⟨b, hb, artin_galois_le_lem_2990⟩ := Finset.exists_mem_eq_sup B hB w
    rw [matrix_linear_eq_lem_13958, artin_galois_le_lem_2990, ← hmul]
    exact Finset.le_sup (Finset.mul_mem_mul ha hb)

theorem core_arithmetic_eq_lem_23708 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y) (A : Finset K) :
    ∀ n : ℕ, (A ^ n).sup w = A.sup w ^ n
  | 0 => by simp [h1]
  | n + 1 => by rw [pow_succ, norm_eq_lem w hmul, core_arithmetic_eq_lem_23708 w h1 hmul A n, pow_succ]

omit [Field K] in
theorem supp_coeff_norm_le_lem_2 (w : K → ℝ≥0) (A : Finset K) (h : 1 ≤ A.sup w) : ArtinGaloisNs214.size w A = A.sup w :=
  sup_eq_right.mpr h

theorem artin_galois_ne_zero_lem_652 (w : K → ℝ≥0) (h1 : w 1 = 1) {A : Finset K} (h : (1 : K) ∈ A) : 1 ≤ A.sup w :=
  h1 ▸ Finset.le_sup h

theorem artin_galois_mem_lem_84 {S : Finset K} {s : K} (hs : s ∈ S) (h0 : s ≠ 0) : (1 : K) ∈ {s⁻¹} * S := by
  simpa [inv_mul_cancel₀ h0] using Finset.mul_mem_mul (Finset.mem_singleton_self s⁻¹) hs

theorem artin_galois_eq_lem_6838 {Ω : Type} [Field Ω] (i : K →+* Ω) (b : Valuation Ω ℝ≥0) (A : Finset K)
    (hA : A.Nonempty) : ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b⟩ A = ((A.sup fun a => b (i a) : ℝ≥0) : ℝ) := by
  obtain ⟨y, hy, mvpolyPolyMvpolyDef_202⟩ := Finset.exists_mem_eq_sup A hA fun a => b (i a)
  have : Nonempty A := ⟨⟨y, hy⟩⟩
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    show ((b (i a) : ℝ≥0) : ℝ) ≤ _
    exact_mod_cast Finset.le_sup (f := fun a => b (i a)) a.2
  · rw [mvpolyPolyMvpolyDef_202]
    exact le_ciSup (f := fun a : A => (IsIntegralExistsPred b) (i a)) (Set.finite_range _).bddAbove ⟨y, hy⟩

theorem artin_galois_eq_lem_1352 [CharZero K] {β : Valuation K ℝ≥0} (hβ : ArtinGaloisNs356 β) (c : ℚ) (hc : c ≠ 0) :
    β (algebraMap ℚ K c) = 1 := by
  have hint : ∀ z : ℤ, z ≠ 0 → β (z : K) = 1 := by
    intro z hz
    obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
    · rw [Int.cast_natCast]
      exact hβ k (by exact_mod_cast hz)
    · rw [Int.cast_neg, Valuation.map_neg, Int.cast_natCast]
      exact hβ k (by rintro rfl; simp at hz)
  rw [eq_ratCast, Rat.cast_def, map_div₀, hint _ (Rat.num_ne_zero.mpr hc), hβ _ c.den_nz, div_one]

theorem combinatorics_graph_le_lem_28 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y) {A : Finset K}
    (hA : (1 : K) ∈ A) (m : ℕ) : ArtinGaloisNs214.size w (A ^ m) = ArtinGaloisNs214.size w A ^ m := by
  have a1 := artin_galois_ne_zero_lem_652 w h1 hA
  have hP : 1 ≤ (A ^ m).sup w := by
    rw [core_arithmetic_eq_lem_23708 w h1 hmul]
    exact one_le_pow₀ a1
  rw [supp_coeff_norm_le_lem_2 w _ hP, supp_coeff_norm_le_lem_2 w A a1, core_arithmetic_eq_lem_23708 w h1 hmul]

theorem artin_galois_eq_lem_1674 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A B : Finset K} (hA : (1 : K) ∈ A) (hB : (1 : K) ∈ B) (m : ℕ) :
    ArtinGaloisNs214.size w (A ^ m * B) = ArtinGaloisNs214.size w A ^ m * ArtinGaloisNs214.size w B := by
  have a1 := artin_galois_ne_zero_lem_652 w h1 hA
  have mvpoly_poly_eq_lem_1986 := artin_galois_ne_zero_lem_652 w h1 hB
  have hP : 1 ≤ (A ^ m * B).sup w := by
    rw [norm_eq_lem w hmul, core_arithmetic_eq_lem_23708 w h1 hmul]
    exact one_le_mul (one_le_pow₀ a1) mvpoly_poly_eq_lem_1986
  rw [supp_coeff_norm_le_lem_2 w _ hP, supp_coeff_norm_le_lem_2 w A a1, supp_coeff_norm_le_lem_2 w B mvpoly_poly_eq_lem_1986, norm_eq_lem w hmul, core_arithmetic_eq_lem_23708 w h1 hmul]

omit [Field K] in
theorem mvpoly_poly_le_lem_124 (w : K → ℝ≥0) (A : Finset K) : 0 < (ArtinGaloisNs214.size w A : ℝ) := by
  have : (1 : ℝ≥0) ≤ ArtinGaloisNs214.size w A := le_sup_left
  exact_mod_cast zero_lt_one.trans_le this

theorem log_eq_lem_170 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A : Finset K} (hA : (1 : K) ∈ A) (m : ℕ) :
    Real.log (ArtinGaloisNs214.size w (A ^ m)) = m * Real.log (ArtinGaloisNs214.size w A) := by
  rw [combinatorics_graph_le_lem_28 w h1 hmul hA m, NNReal.coe_pow, Real.log_pow]

theorem log_eq_lem_232 (w : K → ℝ≥0) (h1 : w 1 = 1) (hmul : ∀ x y, w (x * y) = w x * w y)
    {A B : Finset K} (hA : (1 : K) ∈ A) (hB : (1 : K) ∈ B) (m : ℕ) :
    Real.log (ArtinGaloisNs214.size w (A ^ m * B)) =
      m * Real.log (ArtinGaloisNs214.size w A) + Real.log (ArtinGaloisNs214.size w B) := by
  rw [artin_galois_eq_lem_1674 w h1 hmul hA hB m, NNReal.coe_mul, NNReal.coe_pow,
    Real.log_mul (pow_ne_zero _ (mvpoly_poly_le_lem_124 w A).ne') (mvpoly_poly_le_lem_124 w B).ne', Real.log_pow]

section Base

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {τ : Ω}

theorem log_eq_lem_62 (hM : IsMatrixLinearExistsPred210) (hB : CoreArithmeticValuesNs L τ) (i : K →+* Ω) {A : Finset K} (hA : (1 : K) ∈ A) :
    ConvexMeasureNs18 fun b : ArtinGaloisDefsNs6 L τ => Real.log (ArtinGaloisNs214.size (fun a => b.1 (i a)) A) := by
  have hs := ((hM K L Ω τ hB i).2 A 1 hA one_ne_zero).1
  have e : (fun b : ArtinGaloisDefsNs6 L τ => Real.log (ArtinGaloisNs214.size (fun a => b.1 (i a)) A)) =
      fun b : ArtinGaloisDefsNs6 L τ => Real.log (ConvexMeasureNs42.abs_eq_lem_14 ⟨Ω, i, IsIntegralExistsPred b.1⟩ A) := by
    funext b
    rw [artin_galois_eq_lem_6838 i b.1 A ⟨1, hA⟩, supp_coeff_norm_le_lem_2 _ A (artin_galois_ne_zero_lem_652 _ (by simp) hA)]
  rw [e]
  exact hs

theorem artin_galois_eq_lem_4370 (hA : DegStruct10) (hB : CoreArithmeticValuesNs L τ) (c : ℝ) {φ ψ : ArtinGaloisDefsNs6 L τ → ℝ} (hφ : ConvexMeasureNs18 φ)
    (hψ : ConvexMeasureNs18 ψ) : integrable_integral_eq_of_tendsto_lem (fun b => c * φ b + ψ b) = c * integrable_integral_eq_of_tendsto_lem φ + integrable_integral_eq_of_tendsto_lem ψ := by
  have IsExpNormAbsExistsPred2 := hA.mean L Ω τ hB
  have hs : ConvexMeasureNs18 (c • φ) := IsExpNormAbsExistsPred2.map₂ (fun x _ => c * x) φ φ (by simp) hφ hφ
  have e : (fun b => c * φ b + ψ b) = c • φ + ψ := rfl
  rw [e, IsExpNormAbsExistsPred2.val_fld_2324.add _ _ hs hψ, IsExpNormAbsExistsPred2.val_fld_2324.smul c φ hφ]

theorem integral_le_lem_12 (hA : DegStruct10) (hB : CoreArithmeticValuesNs L τ) (c : ℝ) {φ : ArtinGaloisDefsNs6 L τ → ℝ} (hφ : ConvexMeasureNs18 φ) :
    integrable_integral_eq_of_tendsto_lem (fun b => c * φ b) = c * integrable_integral_eq_of_tendsto_lem φ :=
  (hA.mean L Ω τ hB).val_fld_2324.smul c φ hφ

end Base

end Arithmetic2.Parshin.LinearRecurrenceNs8.ArtinGaloisBaseNs

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open CoreArithmeticNs3662 IntermediateField ArtinGaloisBaseNs
open scoped NNReal Pointwise Classical

theorem polynomial_rings_eq_lem_3270 : IsWittSubspaceEqPred344 := by
  rintro hA hD - hM K _ _ _ S T H m h_mem_hyp_1742 ⟨s, hs, hs0⟩ ⟨t, ht, matrix_linear_exists_lem_1318⟩ halg h_eq_hyp_8354
  refine (fun hex => ?_) (hD ℚ K ((({s⁻¹} : Finset K) * S) ^ m * H) ((({t⁻¹} : Finset K) * T) ^ m) H
    ({t⁻¹} * T) 1 one_pos halg ?_)
  · obtain ⟨n, f, hf, hdom⟩ := hex
    refine ⟨f * s ^ (m * n) / t ^ (m * n + 1), n,
      div_ne_zero (mul_ne_zero hf (pow_ne_zero _ hs0)) (pow_ne_zero _ matrix_linear_exists_lem_1318), ?_⟩
    intro β hβ x hx
    have key := hdom β (artin_galois_eq_lem_1352 hβ)
    have abelianHeightsDef_260 : β 1 = 1 := map_one β
    have matrix_linear_mem_lem_2754 : ∀ x y, β (x * y) = β x * β y := map_mul β
    have ha : β s ≠ 0 := (Valuation.ne_zero_iff β).mpr hs0
    have coreArithmeticDef_1410 : (({s⁻¹} : Finset K) * S).sup β = (β s)⁻¹ * S.sup β := by
      rw [norm_eq_lem _ matrix_linear_mem_lem_2754, Finset.sup_singleton, map_inv₀]
    have eT : (({t⁻¹} : Finset K) * T).sup β = (β t)⁻¹ * T.sup β := by
      rw [norm_eq_lem _ matrix_linear_mem_lem_2754, Finset.sup_singleton, map_inv₀]
    have hS1 : 1 ≤ (({s⁻¹} : Finset K) * S).sup β := artin_galois_ne_zero_lem_652 _ abelianHeightsDef_260 (artin_galois_mem_lem_84 hs hs0)
    have h_le_hyp_1782 : 1 ≤ H.sup β := artin_galois_ne_zero_lem_652 _ abelianHeightsDef_260 h_mem_hyp_1742
    have artin_galois_eq_lem_4406 : β f * (((β t)⁻¹ * T.sup β) ^ m) ^ n * ((β t)⁻¹ * T.sup β) ≤
        (((β s)⁻¹ * S.sup β) ^ m * H.sup β) ^ n := by
      have coreArithmeticDef_660 : ArtinGaloisNs214.size β ((({s⁻¹} : Finset K) * S) ^ m * H) =
          ((β s)⁻¹ * S.sup β) ^ m * H.sup β := by
        rw [supp_coeff_norm_le_lem_2 _ _ (by rw [norm_eq_lem _ matrix_linear_mem_lem_2754, core_arithmetic_eq_lem_23708 _ abelianHeightsDef_260 matrix_linear_mem_lem_2754]; exact one_le_mul (one_le_pow₀ hS1) h_le_hyp_1782),
          norm_eq_lem _ matrix_linear_mem_lem_2754, core_arithmetic_eq_lem_23708 _ abelianHeightsDef_260 matrix_linear_mem_lem_2754, coreArithmeticDef_1410]
      have idealNormIdealDiscrDef_2 : ((β t)⁻¹ * T.sup β) ^ m ≤ ArtinGaloisNs214.size β ((({t⁻¹} : Finset K) * T) ^ m) := by
        rw [← eT, ← core_arithmetic_eq_lem_23708 _ abelianHeightsDef_260 matrix_linear_mem_lem_2754]
        exact le_sup_right
      have h_step_hyp_60890 : (β t)⁻¹ * T.sup β ≤ ArtinGaloisNs214.size β (({t⁻¹} : Finset K) * T) := by
        rw [← eT]
        exact le_sup_right
      rw [← coreArithmeticDef_660]
      refine le_trans ?_ key
      gcongr
    obtain ⟨u, hu, y, hy, rfl⟩ := Finset.mem_mul.mp hx
    rw [Finset.mem_singleton.mp hu]
    have coeff_ne_zero_of_val_lem : (S ^ (m * n) * H ^ n).Nonempty :=
      (Finset.Nonempty.pow ⟨s, hs⟩).mul (Finset.Nonempty.pow ⟨1, h_mem_hyp_1742⟩)
    obtain ⟨z, hz, complexAnalyticDef_58⟩ := Finset.exists_mem_eq_sup _ coeff_ne_zero_of_val_lem β
    refine ⟨z, hz, ?_⟩
    rw [← complexAnalyticDef_58, norm_eq_lem _ matrix_linear_mem_lem_2754, core_arithmetic_eq_lem_23708 _ abelianHeightsDef_260 matrix_linear_mem_lem_2754, core_arithmetic_eq_lem_23708 _ abelianHeightsDef_260 matrix_linear_mem_lem_2754]
    have hy' : β y ≤ T.sup β ^ (m * n + 1) := by
      rw [← core_arithmetic_eq_lem_23708 _ abelianHeightsDef_260 matrix_linear_mem_lem_2754]
      exact Finset.le_sup hy
    rw [map_mul, map_div₀, map_mul, map_pow, map_pow]
    calc β f * β s ^ (m * n) / β t ^ (m * n + 1) * β y
        ≤ β f * β s ^ (m * n) / β t ^ (m * n + 1) * T.sup β ^ (m * n + 1) := by gcongr
      _ = β s ^ (m * n) * (β f * (((β t)⁻¹ * T.sup β) ^ m) ^ n * ((β t)⁻¹ * T.sup β)) := by
          rw [← pow_mul, div_eq_mul_inv, ← inv_pow]
          ring
      _ ≤ β s ^ (m * n) * (((β s)⁻¹ * S.sup β) ^ m * H.sup β) ^ n := by gcongr
      _ = S.sup β ^ (m * n) * H.sup β ^ n := by
          rw [mul_pow, ← pow_mul, mul_pow, ← mul_assoc, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ ha,
            one_pow, one_mul]
  · intro L Ω _ _ _ τ hB i _
    have abelianHeightsDef_260 : ∀ b : ArtinGaloisDefsNs6 L τ, b.1 (i 1) = 1 := fun b => by simp
    have matrix_linear_mem_lem_2754 : ∀ (b : ArtinGaloisDefsNs6 L τ) x y, b.1 (i (x * y)) = b.1 (i x) * b.1 (i y) := fun b x y => by simp
    have hS' := artin_galois_mem_lem_84 hs hs0
    have hT' := artin_galois_mem_lem_84 ht matrix_linear_exists_lem_1318
    have coreArithmeticDef_1410 := ((hM K L Ω τ hB i).2 S s hs hs0).2
    have eT := ((hM K L Ω τ hB i).2 T t ht matrix_linear_exists_lem_1318).2
    have hcmp := h_eq_hyp_8354 L Ω τ hB i
    rw [coreArithmeticDef_1410, eT] at hcmp
    have coreArithmeticDef_660 : ArtinGaloisNs214.ht L τ i ((({s⁻¹} : Finset K) * S) ^ m * H) =
        m * ArtinGaloisNs214.ht L τ i ({s⁻¹} * S) + ArtinGaloisNs214.ht L τ i H := by
      unfold ArtinGaloisNs214.ht
      rw [← artin_galois_eq_lem_4370 hA hB _ (log_eq_lem_62 hM hB i hS') (log_eq_lem_62 hM hB i h_mem_hyp_1742)]
      congr 1
      funext b
      exact log_eq_lem_232 _ (abelianHeightsDef_260 b) (matrix_linear_mem_lem_2754 b) hS' h_mem_hyp_1742 m
    have coreArithmeticDef_782 : ArtinGaloisNs214.ht L τ i ((({t⁻¹} : Finset K) * T) ^ m) = m * ArtinGaloisNs214.ht L τ i ({t⁻¹} * T) := by
      unfold ArtinGaloisNs214.ht
      rw [← integral_le_lem_12 hA hB _ (log_eq_lem_62 hM hB i hT')]
      congr 1
      funext b
      exact log_eq_lem_170 _ (abelianHeightsDef_260 b) (matrix_linear_mem_lem_2754 b) hT' m
    rw [coreArithmeticDef_660, coreArithmeticDef_782]
    nlinarith [mul_le_mul_of_nonneg_left hcmp (Nat.cast_nonneg (α := ℝ) m)]

end Arithmetic2.Parshin.LinearRecurrenceNs8
