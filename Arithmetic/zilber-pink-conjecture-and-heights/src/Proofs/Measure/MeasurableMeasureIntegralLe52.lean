module
public import Proofs.Measure.MeasurableMeasureIntegrable153
public import Proofs.Measure.MeasurableMeasureIntegrable171
public import Proofs.Measure.MeasurableMeasureIntegralLt7
public import Proofs.Measure.MeasureZmodPrime179
public import Proofs.Measure.MeasurableMeasureIntegrable158
public import Proofs.Measure.MeasurableMeasurePrimeLe10

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.Cone.AuxNs2527
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}
  {E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)} {A C : ℕ → ℝ → ℝ≥0} {J : Type} [Fintype J] {ι : Type} [Fintype ι]

theorem zmod_dist_le_of_measurable_lem (hW : auxDef_5356) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : AuxNs5949 n A)
    (hC : AuxNs5949 n C) (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (aux_sym_3718 aux_sym_2291 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, AuxNs5949 n (aux_sym_3718 j)) (h_step_15598 : ∀ j, AuxNs5949 n (aux_sym_2291 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ aux_decl_165 p, (ρ j m μ : ℝ) ≤ μ)
    (h_step_43467 : ∀ j m, ∀ μ ∈ aux_decl_165 p, C m μ < A m μ → aux_sym_2291 j m μ + ρ j m μ ≤ aux_sym_3718 j m μ)
    (h_step_49295 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ aux_decl_165 p, ρ j m μ ≤ t ∧ t ≤ aux_sym_3718 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ aux_decl_165 p, aux_sym_2291 j m μ ≤ aux_sym_3718 j m μ ∧ aux_sym_3718 j (m + 1) μ ≤ aux_sym_2291 j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), measurableIUnionDef_2 p δ' (nnrealIndicatorDef_7 p n A C ρ) U →
      ∀ s : OnePoint (ZMod p), dist ((zmodNnrealFinsetDef_22 S n N' U A C E₁ E₂).aux_sym_347 (aux_sym_138 (K := aux_sym_7932 p) p s)) (zmodNnrealDef_14 S n A C E₁ E₂ s) ≤
        (N'.card : ℝ)⁻¹ * √(2 * aux_decl_156 p n (A - C) (A - C)) + δ := by
  obtain ⟨aux_sym_4949, hBA⟩ := hA.2.1
  have h_step_14704 : 0 ≤ (measureEnnrealDef p).real Set.univ := measureReal_nonneg
  have hK0 : 0 ≤ 2 * (p : ℝ) * aux_sym_4949 + (p : ℝ) ^ 2 := by positivity
  have hD : 0 < (n : ℝ) * (2 * (p : ℝ) * aux_sym_4949 + (p : ℝ) ^ 2) * (measureEnnrealDef p).real Set.univ + 1 := by positivity
  refine ⟨min 1 (δ ^ 2 / ((n : ℝ) * (2 * (p : ℝ) * aux_sym_4949 + (p : ℝ) ^ 2) * (measureEnnrealDef p).real Set.univ + 1)),
    lt_min one_pos (by positivity), ?_⟩
  intro δ' aux_sym_5513 h_step_40278 ι _ U hU s
  have h_step_3300 : δ' ≤ 1 := h_step_40278.trans (min_le_left _ _)
  have h_step_15964 := (le_div_iff₀ hD).1 (h_step_40278.trans (min_le_right _ _))
  obtain ⟨hpos, hUI, hγ⟩ := aux_eq_zero_lem_168 (A := A) (C := C) (n := n) hU
  obtain ⟨h_step_14736, aux_sym_6465, hUc, -, h_step_35147⟩ := hU
  have hφ := of_measurable_i_union_lem hC h_step_14736 aux_sym_6465 hpos hUc hAC
  have h_step_23817 := (zmod_nnreal_le_of_measurable_lem_2 S hW hN' hE h_step_14736 aux_sym_6465 hUI (auxDef_11240 n U A C) hγ hφ).2.2.1 s
  have hu1 : (N'.card : ℝ≥0)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N'.card))
  have hsC := eq_of_i_union_lem (n := n) aux_sym_6465 hpos hUc hAC
  have e1 : (fun m μ => nnrealFinsetSumDef n U (auxDef_11240 n U A C) (nnrealFinsetSumDef_3 n U A C) m μ + nnrealSumDef_14 U (auxDef_11240 n U A C) m μ -
      (N'.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U (auxDef_11240 n U A C) m μ) =
      fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * nnrealSumDef_14 U (auxDef_11240 n U A C) m μ := by
    funext m μ
    rw [hsC, tsub_mul, one_mul, add_tsub_assoc_of_le (mul_le_of_le_one_left zero_le hu1)]
  have e2 : (fun m μ => nnrealFinsetSumDef n U (auxDef_11240 n U A C) (nnrealFinsetSumDef_3 n U A C) m μ +
      (N'.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U (auxDef_11240 n U A C) m μ) =
      fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U (auxDef_11240 n U A C) m μ := by
    funext m μ
    rw [hsC]
  unfold zmodNnrealFinsetDef_22
  rw [h_step_23817, e1, e2]
  have htm : ∀ m, Measurable (nnrealSumDef_14 U (auxDef_11240 n U A C) m) := measurable_of_nnreal_lem_7 h_step_14736 _
  have h_step_37723 : ∀ m μ, nnrealSumDef_14 U (auxDef_11240 n U A C) m μ ≤ A m μ - C m μ := aux_le_lem_1602 aux_sym_6465 hpos
  have h_step_44223 : ∀ m μ, μ ∉ aux_decl_165 p → nnrealSumDef_14 U (auxDef_11240 n U A C) m μ = 0 :=
    fun m μ hμ => eq_zero_of_nnreal_lem_60 _ m fun i hi => hμ (hUI i hi)
  have aux_sym_1982 : ∀ m, n ≤ m → nnrealSumDef_14 U (auxDef_11240 n U A C) m = 0 := fun m hm => by
    funext μ
    simp [nnrealSumDef_14, hγ m hm]
  have hA' := AuxNs6429.of_measurable_nnreal_lem_21 hA hC hAC htm h_step_37723 h_step_44223 aux_sym_1982 (s := 1 - (N'.card : ℝ≥0)⁻¹) tsub_le_self
  have hC' := AuxNs6429.of_measurable_nnreal_lem_21 hA hC hAC htm h_step_37723 h_step_44223 aux_sym_1982 hu1
  have hd := dist_eq_of_zmod_lem_3 S hA' hC' hA hC hE s
  have aux_sym_2756 : ∀ {a : ℕ → ℝ → ℝ≥0}, AuxNs5949 n a → ∀ i, AuxNs1532.aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p (a i) μ : ℝ)) :=
    fun ha i => AuxNs1532.of_measurable_nnreal_lem_17 (ha.1 i) (fun μ _ => ha.2.1.choose_spec i μ)
  have h_step_16194 : ∀ i, AuxNs1532.aux_sym_10922 (fun μ => (aux_sym_9833.aux_sym_23 p ((A - C) i) μ : ℝ)) :=
    fun i => AuxNs1532.of_measurable_nnreal_lem_17 ((hA.1 i).sub (hC.1 i)) (fun μ _ => tsub_le_self.trans (hBA i μ))
  have aux_sym_2202 : ∀ i < n, aux_decl_804 p (aux_sym_9833.aux_sym_23 p ((fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * nnrealSumDef_14 U (auxDef_11240 n U A C) m μ) i))
        (aux_sym_9833.aux_sym_23 p (A i)) +
      aux_decl_804 p (aux_sym_9833.aux_sym_23 p ((fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U (auxDef_11240 n U A C) m μ) i))
        (aux_sym_9833.aux_sym_23 p (C i)) ≤
      2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((A - C) i)) (aux_sym_9833.aux_sym_23 p ((A - C) i)) +
        δ' * (2 * (p : ℝ) * aux_sym_4949 + (p : ℝ) ^ 2) * (measureEnnrealDef p).real Set.univ := by
    intro i hi
    have aux_sym_8407 := AuxNs6429.aux_lem_8530 ((aux_sym_2756 hA' i).aux_sym_60 (aux_sym_2756 hA i))
    have aux_sym_6691 := AuxNs6429.aux_lem_8530 ((aux_sym_2756 hC' i).aux_sym_60 (aux_sym_2756 hC i))
    have aux_sym_5404 := ((h_step_16194 i).mul (h_step_16194 i)).aux_lem_188 (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2)
    have aux_sym_9087 : AuxNs1532.aux_sym_10922 (fun _ : ℝ => δ' * (2 * (p : ℝ) * aux_sym_4949 + (p : ℝ) ^ 2)) :=
      ⟨measurable_const, _, fun _ => le_abs_self _⟩
    simp only [aux_decl_804, integralPrimeNnrealDef]
    rw [AuxNs1532.aux_lem_32405 aux_sym_8407 aux_sym_6691]
    calc _ ≤ ∫ μ, (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 *
            ((aux_sym_9833.aux_sym_23 p ((A - C) i) μ : ℝ) * (aux_sym_9833.aux_sym_23 p ((A - C) i) μ : ℝ)) +
            δ' * (2 * (p : ℝ) * aux_sym_4949 + (p : ℝ) ^ 2)) ∂measureEnnrealDef p := by
          refine integral_mono (aux_sym_8407.add aux_sym_6691).integrable_lem (aux_sym_5404.add aux_sym_9087).integrable_lem fun μ => ?_
          dsimp only
          by_cases hμ : μ ∈ aux_decl_165 p
          · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
            obtain ⟨j, hj⟩ := Set.mem_iUnion.1 (hUc.symm ▸ hμ : μ ∈ ⋃ i, U i)
            have hμ0 := hpos j μ hj
            have hμp := (aux_lt_lem_227 hW hμ).2
            have hCA := (hAC i μ hμ).1
            have hw : ((A i μ : ℝ) - C i μ) / μ - δ' ≤ (auxDef_11240 n U A C i j : ℝ) := by
              rcases le_or_gt (((A i μ : ℝ) - C i μ) / μ - δ') 0 with h | h
              · exact h.trans (NNReal.coe_nonneg _)
              · refine Real.toNNReal_le_iff_le_coe.1 ?_
                unfold auxDef_11240
                simp only [hi, ↓reduceIte]
                have : Nonempty (U j) := ⟨⟨μ, hj⟩⟩
                refine le_ciInf fun x => ?_
                have hx := x.2
                have h_step_39085 := hUI j hx
                have hx0 := hpos j x hx
                have ho := h_step_35147 (Sum.inl ⟨i, hi⟩) j μ hj x hx
                simp only [nnrealIndicatorDef_7, Sum.elim_inl, Set.indicator_of_mem hμ, Set.indicator_of_mem h_step_39085] at ho
                rw [Real.toNNReal_le_iff_le_coe, NNReal.coe_div, NNReal.coe_sub (hAC i x h_step_39085).1,
                  Real.coe_toNNReal _ hx0.le]
                have := (abs_le.1 ho).2
                linarith
            have h_step_959 : ((A i μ : ℝ) - C i μ) - (auxDef_11240 n U A C i j : ℝ) * μ ≤ δ' * μ := by
              have := mul_le_mul_of_nonneg_right hw hμ0.le
              rw [sub_mul, div_mul_cancel₀ _ hμ0.ne'] at this
              linarith
            have ht : (nnrealSumDef_14 U (auxDef_11240 n U A C) i μ : ℝ) = (auxDef_11240 n U A C i j : ℝ) * μ := by
              rw [eq_of_nnreal_lem_514 aux_sym_6465 _ _ hj, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
            have h_step_2268 : (nnrealSumDef_14 U (auxDef_11240 n U A C) i μ : ℝ) ≤ (A i μ : ℝ) - C i μ := by
              have := NNReal.coe_le_coe.2 (h_step_37723 i μ)
              rwa [NNReal.coe_sub hCA] at this
            have hq := AuxNs6429.aux_le_lem_5850 (u := ((N'.card : ℝ))⁻¹) (τ := (A i μ : ℝ) - C i μ)
              (t := (nnrealSumDef_14 U (auxDef_11240 n U A C) i μ : ℝ)) (μ := μ) (B := aux_sym_4949) (P := p) (by positivity)
              (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ N'.card))) (NNReal.coe_nonneg _) h_step_2268 (by rw [ht]; exact h_step_959) aux_sym_5513.le h_step_3300 hμp.le
              hμ0.le (by have := hBA i μ; have := NNReal.coe_nonneg (C i μ); push_cast at *; linarith)
            have c2 : ((A - C) i μ : ℝ) = (A i μ : ℝ) - C i μ := NNReal.coe_sub hCA
            rw [c2, NNReal.coe_add, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_sub hu1, NNReal.coe_one,
              NNReal.coe_inv, NNReal.coe_natCast]
            calc _ = ((nnrealSumDef_14 U (auxDef_11240 n U A C) i μ : ℝ) - ((N'.card : ℝ))⁻¹ * nnrealSumDef_14 U (auxDef_11240 n U A C) i μ -
                  ((A i μ : ℝ) - C i μ)) ^ 2 + (((N'.card : ℝ))⁻¹ * nnrealSumDef_14 U (auxDef_11240 n U A C) i μ) ^ 2 := by ring
              _ ≤ _ := hq
              _ = _ := by ring
          · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, NNReal.coe_zero, sub_zero, mul_zero, zero_add]
            norm_num
            positivity
      _ = _ := by
          rw [integral_add aux_sym_5404.integrable_lem aux_sym_9087.integrable_lem, integral_const_mul, integral_const, smul_eq_mul]
          ring
  have hG : 0 ≤ aux_decl_156 p n (A - C) (A - C) :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun μ => by positivity
  have hsq : dist (zmodNnrealDef_14 S n (fun m μ => C m μ + (1 - (N'.card : ℝ≥0)⁻¹) * nnrealSumDef_14 U (auxDef_11240 n U A C) m μ)
      (fun m μ => C m μ + (N'.card : ℝ≥0)⁻¹ * nnrealSumDef_14 U (auxDef_11240 n U A C) m μ) E₁ E₂ s)
      (zmodNnrealDef_14 S n A C E₁ E₂ s) ^ 2 ≤ 2 * ((N'.card : ℝ))⁻¹ ^ 2 * aux_decl_156 p n (A - C) (A - C) + δ ^ 2 := by
    rw [hd]
    unfold aux_sym_6029 aux_decl_156
    rw [← Finset.sum_add_distrib]
    calc _ ≤ ∑ i ∈ Finset.range n, (2 * ((N'.card : ℝ≥0)⁻¹ : ℝ) ^ 2 *
          integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((A - C) i)) (aux_sym_9833.aux_sym_23 p ((A - C) i)) +
          δ' * (2 * (p : ℝ) * aux_sym_4949 + (p : ℝ) ^ 2) * (measureEnnrealDef p).real Set.univ) :=
          Finset.sum_le_sum fun i hi => aux_sym_2202 i (Finset.mem_range.1 hi)
      _ = 2 * ((N'.card : ℝ))⁻¹ ^ 2 * ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p ((A - C) i)) (aux_sym_9833.aux_sym_23 p ((A - C) i)) +
          n * (δ' * (2 * (p : ℝ) * aux_sym_4949 + (p : ℝ) ^ 2) * (measureEnnrealDef p).real Set.univ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ _ := by
          have h0 : 0 ≤ (n : ℝ) * (2 * (p : ℝ) * aux_sym_4949 + (p : ℝ) ^ 2) * (measureEnnrealDef p).real Set.univ := by positivity
          nlinarith
  have hs := Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * aux_decl_156 p n (A - C) (A - C))
  have aux_sym_6142 : 0 ≤ ((N'.card : ℝ))⁻¹ := by positivity
  have h_step_54353 : 0 ≤ ((N'.card : ℝ))⁻¹ * √(2 * aux_decl_156 p n (A - C) (A - C)) + δ := by positivity
  refine (pow_le_pow_iff_left₀ dist_nonneg h_step_54353 two_ne_zero).1 (hsq.trans ?_)
  have e : (((N'.card : ℝ))⁻¹ * √(2 * aux_decl_156 p n (A - C) (A - C)) + δ) ^ 2 =
      ((N'.card : ℝ))⁻¹ ^ 2 * √(2 * aux_decl_156 p n (A - C) (A - C)) ^ 2 +
        2 * (((N'.card : ℝ))⁻¹ * √(2 * aux_decl_156 p n (A - C) (A - C))) * δ + δ ^ 2 := by ring
  rw [e, hs]
  nlinarith [mul_nonneg (mul_nonneg aux_sym_6142 (Real.sqrt_nonneg (2 * aux_decl_156 p n (A - C) (A - C)))) hδ.le]

theorem le_of_measurable_zmod_lem_5 (hW : auxDef_5356) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : AuxNs5949 n A)
    (hC : AuxNs5949 n C) (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (aux_sym_3718 aux_sym_2291 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, AuxNs5949 n (aux_sym_3718 j)) (h_step_15598 : ∀ j, AuxNs5949 n (aux_sym_2291 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ aux_decl_165 p, (ρ j m μ : ℝ) ≤ μ)
    (h_step_43467 : ∀ j m, ∀ μ ∈ aux_decl_165 p, C m μ < A m μ → aux_sym_2291 j m μ + ρ j m μ ≤ aux_sym_3718 j m μ)
    (h_step_49295 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ aux_decl_165 p, ρ j m μ ≤ t ∧ t ≤ aux_sym_3718 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ aux_decl_165 p, aux_sym_2291 j m μ ≤ aux_sym_3718 j m μ ∧ aux_sym_3718 j (m + 1) μ ≤ aux_sym_2291 j m μ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), measurableIUnionDef_2 p δ' (nnrealIndicatorDef_7 p n A C ρ) U →
      ∀ B : aux_sym_788, -aux_sym_127 p n A - aux_sym_127 p n C - δ ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (B.aux_sym_191 W)) (zmodNnrealFinsetDef_22 S n N' U A C E₁ E₂) := by
  refine ⟨1, one_pos, fun δ' aux_sym_5513 _ ι _ U hU B => ?_⟩
  obtain ⟨hpos, hUI, hγ⟩ := aux_eq_zero_lem_168 (A := A) (C := C) (n := n) hU
  have hφ := of_measurable_i_union_lem hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have aux_sym_9320 : ∀ (a c : ℕ → ℝ → ℝ≥0), AuxNs5949 n a → AuxNs5949 n c → ∀ w : OnePoint (ZMod p),
      -(aux_sym_127 p n a + aux_sym_127 p n c) ≤ aux_sym_6129 (zmodNnrealDef_14 S n a c E₁ E₂ w) (B.aux_sym_191 W) := by
    intro a c ha hc w
    rw [aux_sym_9833.Cone.AuxStruct209.eq_of_zmod_nnreal_lem_10]
    have := sum_le_lem_65 S (aux_sym_9833.Cone.AuxStruct209.aux_lem_19158 ha hc) (aux_sym_9833.Cone.AuxStruct209.of_zmod_lem_120 hE w) B
    simpa [Fin.sum_univ_two] using this
  have h_step_19583 : ∀ V : Set ℝ, MeasurableSet V → ∀ b : ℝ≥0, (∀ μ, aux_sym_9676 V μ ≤ b) → ∀ m, m < n →
      -(aux_sym_127 p n (auxDef_5939 (m + 1) (aux_sym_9676 V)) + aux_sym_127 p n (auxDef_5939 m (aux_sym_9676 V))) ≤
        aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (B.aux_sym_191 W)) (zmodNnrealFinsetDef S n N' V m E₁ E₂) := by
    intro V hV b hb m hm
    have hgm : Measurable (aux_sym_9676 V) := Measurable.indicator measurable_real_toNNReal hV
    have ha : AuxNs5949 n (auxDef_5939 (m + 1) (aux_sym_9676 V)) := AuxNs6429.aux_lem_15404 (by omega) hgm hb
    have hc : AuxNs5949 n (auxDef_5939 m (aux_sym_9676 V)) := AuxNs6429.aux_lem_15404 (by omega) hgm hb
    have hk : (0 : ℝ) < N'.card := by exact_mod_cast (by omega : 0 < N'.card)
    unfold zmodNnrealFinsetDef
    rw [eq_of_nnreal_lem_359]
    have hg := sum_le_of_zmod_lem_3 N' (fun v => zmodNnrealDef_14 S n (auxDef_5939 (m + 1) (aux_sym_9676 V)) (auxDef_5939 m (aux_sym_9676 V)) E₁ E₂ v) (B.aux_sym_191 W)
    have hs := Finset.sum_le_sum fun w (_ : w ∈ N') => aux_sym_9320 _ _ ha hc w
    rw [Finset.sum_const, nsmul_eq_mul] at hs
    have hinv : (((N'.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = (N'.card : ℝ)⁻¹ := by push_cast; rfl
    rw [hinv, le_inv_mul_iff₀ hk]
    linarith
  unfold zmodNnrealFinsetDef_22 zmodNnrealFinsetDef_19
  set γ := auxDef_11240 n U A C with h_step_12806
  set φ := nnrealFinsetSumDef_3 n U A C with h_step_6776
  choose lo h_step_54627 h_step_15378 using hU.2.2.2.1
  have hgb : ∀ i, ∀ μ, aux_sym_9676 (U i) μ ≤ ((1 + δ') * lo i).toNNReal := by
    intro i μ
    by_cases hμ : μ ∈ U i
    · simp only [aux_sym_9676, Set.indicator_of_mem hμ]
      exact Real.toNNReal_le_toNNReal (h_step_15378 i hμ).2
    · simp [aux_sym_9676, Set.indicator_of_notMem hμ]
  have h_step_42243 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
      (aux_sym_127 p n (auxDef_5939 (q.1 + 1) (aux_sym_9676 (U q.2))) + aux_sym_127 p n (auxDef_5939 q.1 (aux_sym_9676 (U q.2)))) +
      (aux_sym_127 p n φ + aux_sym_127 p n φ) ≤ aux_sym_127 p n A + aux_sym_127 p n C := by
    have h_step_41271 : ∀ i, aux_sym_9833.aux_sym_23 p (aux_sym_9676 (U i)) = aux_sym_9676 (U i) := by
      intro i
      funext μ
      by_cases hμ : μ ∈ U i
      · simp [aux_sym_9833.aux_sym_23, Set.indicator_of_mem (hUI i hμ)]
      · by_cases h2 : μ ∈ aux_decl_165 p <;> simp [aux_sym_9833.aux_sym_23, h2, aux_sym_9676, Set.indicator_of_notMem hμ]
    have h_step_45713 : ∀ k, k ≤ n → ∀ x : ℝ, ∑ j ∈ Finset.range n, (if j < k then x else 0) = k * x := by
      intro k hk x
      rw [← Finset.sum_filter, show (Finset.range n).filter (· < k) = Finset.range k by
        ext j
        simp only [Finset.mem_filter, Finset.mem_range]
        omega]
      simp
    have h_step_8119 : ∀ i, aux_sym_5666 p (aux_sym_9676 (U i)) := fun i =>
      ⟨Measurable.indicator measurable_real_toNNReal (hU.1 i), ⟨_, by rintro _ ⟨x, -, rfl⟩; exact hgb i x⟩⟩
    obtain ⟨aux_sym_4949, hBA⟩ := hA.2.1
    have h_step_13443 : ∀ m μ, nnrealSumDef_14 U γ m μ ≤ A m μ := fun m μ =>
      (aux_le_lem_1602 (n := n) hU.2.1 hpos m μ).trans tsub_le_self
    have h_step_4294 : ∀ m, aux_sym_5666 p (nnrealSumDef_14 U γ m) := fun m =>
      ⟨measurable_of_nnreal_lem_7 hU.1 γ m, ⟨aux_sym_4949, by rintro _ ⟨x, -, rfl⟩; exact (h_step_13443 m x).trans (hBA m x)⟩⟩
    have aux_sym_5369 : ∀ i k, k ≤ n → aux_sym_127 p n (auxDef_5939 k (aux_sym_9676 (U i))) = k * integralPrimeNnrealDef_3 p (aux_sym_9676 (U i)) := by
      intro i k hk
      unfold aux_sym_127
      rw [← h_step_45713 k hk]
      refine Finset.sum_congr rfl fun j _ => ?_
      unfold auxDef_5939
      split_ifs
      · rw [h_step_41271 i]
      · simp [aux_sym_9833.aux_sym_23, integralPrimeNnrealDef_3]
    have aux_sym_10335 : ∀ m, integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) = ∑ i, (γ m i : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 (U i)) := by
      intro m
      unfold integralPrimeNnrealDef_3 nnrealSumDef_14
      push_cast
      rw [integral_finsetSum _ fun i _ => (aux_lem_23691 (h_step_8119 i)).const_mul _]
      exact Finset.sum_congr rfl fun i _ => integral_const_mul _ _
    have aux_sym_4354 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
        (aux_sym_127 p n (auxDef_5939 (q.1 + 1) (aux_sym_9676 (U q.2))) + aux_sym_127 p n (auxDef_5939 q.1 (aux_sym_9676 (U q.2)))) =
        ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hm' := Finset.mem_range.1 hm
      rw [aux_sym_10335, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [aux_sym_5369 i (m + 1) (by omega), aux_sym_5369 i m (by omega)]
      push_cast
      ring
    have aux_sym_4995 : ∀ j, integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (C j)) = integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (φ j)) +
        ∑ m ∈ (Finset.range n).filter (j < ·), integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) := by
      intro j
      have aux_sym_2202 : ∀ μ, (aux_sym_9833.aux_sym_23 p (C j) μ : ℝ) =
          aux_sym_9833.aux_sym_23 p (φ j) μ + ∑ m ∈ (Finset.range n).filter (j < ·), (nnrealSumDef_14 U γ m μ : ℝ) := by
        intro μ
        by_cases hμ : μ ∈ aux_decl_165 p
        · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
          rw [← eq_of_i_union_lem (n := n) hU.2.1 hpos hU.2.2.1 hAC j μ]
          simp only [nnrealFinsetSumDef, NNReal.coe_add, NNReal.coe_sum]
          rfl
        · have hμ' : ∀ i, μ ∉ U i := fun i h => hμ (hUI i h)
          simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, eq_zero_of_nnreal_lem_60 _ _ hμ']
      unfold integralPrimeNnrealDef_3
      simp_rw [aux_sym_2202]
      rw [integral_add (aux_lem_23691 (AuxNs6429.aux_lem_31717 hφ j))
          (integrable_finsetSum _ fun m _ => aux_lem_23691 (h_step_4294 m)),
        integral_finsetSum _ fun m _ => aux_lem_23691 (h_step_4294 m)]
    have aux_sym_3149 : ∀ j, integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (C j)) + integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ j) ≤ integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (A j)) := by
      intro j
      unfold integralPrimeNnrealDef_3
      rw [← integral_add (aux_lem_23691 (AuxNs6429.aux_lem_31717 hC j)) (aux_lem_23691 (h_step_4294 j))]
      refine integral_mono ((aux_lem_23691 (AuxNs6429.aux_lem_31717 hC j)).add (aux_lem_23691 (h_step_4294 j)))
        (aux_lem_23691 (AuxNs6429.aux_lem_31717 hA j)) fun μ => ?_
      by_cases hμ : μ ∈ aux_decl_165 p
      · simp only [aux_sym_9833.aux_sym_23, Set.indicator_of_mem hμ]
        have h1 := aux_le_lem_1602 (n := n) (A := A) (C := C) hU.2.1 hpos j μ
        have h2 := (hAC j μ hμ).1
        have h3 : C j μ + nnrealSumDef_14 U γ j μ ≤ A j μ :=
          calc C j μ + nnrealSumDef_14 U γ j μ ≤ C j μ + (A j μ - C j μ) := add_le_add_right h1 _
            _ = A j μ := add_tsub_cancel_of_le h2
        exact_mod_cast h3
      · have hμ' : ∀ i, μ ∉ U i := fun i h => hμ (hUI i h)
        simp [aux_sym_9833.aux_sym_23, Set.indicator_of_notMem hμ, eq_zero_of_nnreal_lem_60 _ _ hμ']
    have aux_sym_6763 : ∑ j ∈ Finset.range n, ∑ m ∈ (Finset.range n).filter (j < ·), integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) =
        ∑ m ∈ Finset.range n, (m : ℝ) * integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun m hm => h_step_45713 m (Finset.mem_range.1 hm).le _
    have h_step_32964 : aux_sym_127 p n φ = aux_sym_127 p n C - ∑ m ∈ Finset.range n, (m : ℝ) * integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) := by
      unfold aux_sym_127
      rw [← aux_sym_6763, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [aux_sym_4995 j]; ring
    have h_step_5902 : aux_sym_127 p n C + ∑ m ∈ Finset.range n, integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) ≤ aux_sym_127 p n A := by
      unfold aux_sym_127
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => aux_sym_3149 j
    have hsplit : ∑ m ∈ Finset.range n, (2 * (m : ℝ) + 1) * integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) =
        2 * ∑ m ∈ Finset.range n, (m : ℝ) * integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) +
          ∑ m ∈ Finset.range n, integralPrimeNnrealDef_3 p (nnrealSumDef_14 U γ m) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring
    rw [aux_sym_4354, hsplit, h_step_32964]
    linarith
  have h1 := aux_lem_27896 (AuxNs4528.aux_sym_2745 _ (B.aux_sym_191 W))
    (aux_sym_4518 (Finset.range n ×ˢ Finset.univ) fun q : ℕ × ι => γ q.1 q.2 • zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂)
    (AuxNs4528.aux_sym_2745 _ (zmodNnrealDef_14 S n φ φ E₁ E₂ ((0 : ZMod p) : OnePoint (ZMod p))))
  have h2 := sum_lem_175 (AuxNs4528.aux_sym_2745 _ (B.aux_sym_191 W)) (Finset.range n ×ˢ Finset.univ)
    fun q : ℕ × ι => γ q.1 q.2 • zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂
  simp only [eq_of_nnreal_lem_359] at h2
  rw [AuxNs4528.aux_eq_lem_8995] at h1
  have h3 := aux_sym_9320 φ φ hφ hφ ((0 : ZMod p) : OnePoint (ZMod p))
  rw [aux_sym_876] at h3
  have h4 : ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
      -(aux_sym_127 p n (auxDef_5939 (q.1 + 1) (aux_sym_9676 (U q.2))) + aux_sym_127 p n (auxDef_5939 q.1 (aux_sym_9676 (U q.2)))) ≤
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (γ q.1 q.2 : ℝ) *
        aux_sym_6129 (AuxNs4528.aux_sym_2745 _ (B.aux_sym_191 W)) (zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂) :=
    Finset.sum_le_sum fun q hq => mul_le_mul_of_nonneg_left
      (h_step_19583 (U q.2) (hU.1 q.2) _ (hgb q.2) q.1 (Finset.mem_range.1 (Finset.mem_product.1 hq).1)) (NNReal.coe_nonneg _)
  simp only [mul_neg, Finset.sum_neg_distrib] at h4
  linarith

end aux_sym_9833.Cone.AuxNs2527
