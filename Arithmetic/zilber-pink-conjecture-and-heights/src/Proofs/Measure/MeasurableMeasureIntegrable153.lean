module
public import Proofs.Measure.MeasurableMeasurePrimeEqZero2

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

def nnrealIndicatorDef_7 (p n : ℕ) (A C : ℕ → ℝ → ℝ≥0) {J : Type} (ρ : J → ℕ → ℝ → ℝ≥0) : Fin n ⊕ (J × Fin n) → ℝ → ℝ :=
  Sum.elim (fun m => (aux_decl_165 p).indicator fun μ => ((A m μ : ℝ) - C m μ) / μ)
    (fun q => (aux_decl_165 p).indicator fun μ => (ρ q.1 q.2 μ : ℝ))

def zmodNnrealFinsetDef_22 (S : aux_sym_10109 D) (n : ℕ) (N' : Finset (OnePoint (ZMod p))) (U : ι → Set ℝ) (A C : ℕ → ℝ → ℝ≥0)
    (E₁ E₂ : aux_sym_1797 → ZMod (p ^ n)) : aux_sym_3096 p W.M :=
  zmodNnrealFinsetDef_19 S n N' U (auxDef_11240 n U A C) (nnrealFinsetSumDef_3 n U A C) E₁ E₂

omit [Fintype ι] [Fintype J] in
theorem of_measurable_lem_19 (hW : auxDef_5356) {V : Set ℝ} (hV : MeasurableSet V) (h_step_51990 : V ⊆ aux_decl_165 p) {j : ℕ}
    (hj : j ≤ n) : AuxNs5949 n (auxDef_5939 j (aux_sym_9676 V)) := by
  refine ⟨fun m => ?_, ⟨(p : ℝ).toNNReal, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [auxDef_5939]
    split_ifs
    · exact Measurable.indicator measurable_real_toNNReal hV
    · exact measurable_const
  · simp only [auxDef_5939]
    split_ifs
    · by_cases hμ : μ ∈ V
      · have h := h_step_51990 hμ
        rw [hW.1 p] at h
        simp only [aux_sym_9676, Set.indicator_of_mem hμ]
        exact Real.toNNReal_le_toNNReal h.2.le
      · simp [aux_sym_9676, Set.indicator_of_notMem hμ]
    · exact zero_le
  · simp only [auxDef_5939]
    split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; omega)
  · simp only [auxDef_5939]
    rw [if_neg (by omega)]

theorem aux_eq_zero_lem_168 {δ' : ℝ} {κ : Type} {f : κ → ℝ → ℝ} {U : ι → Set ℝ} (hU : measurableIUnionDef_2 p δ' f U) :
    (∀ i, ∀ μ ∈ U i, 0 < μ) ∧ (∀ i, U i ⊆ aux_decl_165 p) ∧ ∀ m, n ≤ m → auxDef_11240 n U A C m = 0 := by
  obtain ⟨-, -, hUc, hlo, -⟩ := hU
  refine ⟨fun i μ hμ => ?_, fun i => (Set.subset_iUnion U i).trans hUc.le, fun m hm => ?_⟩
  · obtain ⟨lo, h_step_54627, hsub⟩ := hlo i
    exact lt_of_lt_of_le h_step_54627 (hsub hμ).1
  · funext i
    simp [auxDef_11240, not_lt.2 hm]

omit [Fintype J] in
theorem measurable_le_of_nnreal_lem (hW : auxDef_5356) (hA : AuxNs5949 n A) (hC : AuxNs5949 n C) (ρ : J → ℕ → ℝ → ℝ≥0)
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ aux_decl_165 p, (ρ j m μ : ℝ) ≤ μ) :
    ∀ k, Measurable (nnrealIndicatorDef_7 p n A C ρ k) ∧ ∃ B : ℝ, ∀ μ, |nnrealIndicatorDef_7 p n A C ρ k μ| ≤ B := by
  have h_step_41930 : MeasurableSet (aux_decl_165 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  obtain ⟨aux_sym_4949, hBA⟩ := hA.2.1
  obtain ⟨aux_sym_8415, hBC⟩ := hC.2.1
  intro k
  rcases k with m | q
  · simp only [nnrealIndicatorDef_7, Sum.elim_inl]
    refine ⟨Measurable.indicator ((((hA.1 m).coe_nnreal_real).sub (hC.1 m).coe_nnreal_real).div measurable_id) h_step_41930,
      aux_sym_4949 + aux_sym_8415, fun μ => ?_⟩
    by_cases hμ : μ ∈ aux_decl_165 p
    · rw [Set.indicator_of_mem hμ]
      have h1 : (1 : ℝ) < μ := by
        have h := hμ
        rw [hW.1 p] at h
        exact h.1
      rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < μ)]
      refine (div_le_self (abs_nonneg _) h1.le).trans ?_
      have hA' : ((A m μ : ℝ)) ≤ aux_sym_4949 := by exact_mod_cast hBA m μ
      have hC' : ((C m μ : ℝ)) ≤ aux_sym_8415 := by exact_mod_cast hBC m μ
      have h0 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have h_step_51736 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      rw [abs_le]
      constructor <;> push_cast <;> linarith
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity
  · simp only [nnrealIndicatorDef_7, Sum.elim_inr]
    refine ⟨Measurable.indicator (hρ q.1 q.2).1.coe_nnreal_real h_step_41930, p, fun μ => ?_⟩
    by_cases hμ : μ ∈ aux_decl_165 p
    · rw [Set.indicator_of_mem hμ, abs_of_nonneg (NNReal.coe_nonneg _)]
      have h := hμ
      rw [hW.1 p] at h
      exact ((hρ q.1 q.2).2 μ hμ).trans h.2.le
    · rw [Set.indicator_of_notMem hμ, abs_zero]
      positivity

theorem of_measurable_zmod_lem_2 (hW : auxDef_5356) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : AuxNs5949 n A)
    (hC : AuxNs5949 n C) (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (aux_sym_3718 aux_sym_2291 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, AuxNs5949 n (aux_sym_3718 j)) (h_step_15598 : ∀ j, AuxNs5949 n (aux_sym_2291 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ aux_decl_165 p, (ρ j m μ : ℝ) ≤ μ)
    (h_step_43467 : ∀ j m, ∀ μ ∈ aux_decl_165 p, C m μ < A m μ → aux_sym_2291 j m μ + ρ j m μ ≤ aux_sym_3718 j m μ)
    (h_step_49295 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ aux_decl_165 p, ρ j m μ ≤ t ∧ t ≤ aux_sym_3718 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ aux_decl_165 p, aux_sym_2291 j m μ ≤ aux_sym_3718 j m μ ∧ aux_sym_3718 j (m + 1) μ ≤ aux_sym_2291 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : measurableIUnionDef_2 p δ' (nnrealIndicatorDef_7 p n A C ρ) U) : (zmodNnrealFinsetDef_22 S n N' U A C E₁ E₂).AuxNs1207 := by
  obtain ⟨hpos, hUI, hγ⟩ := aux_eq_zero_lem_168 (A := A) (C := C) (n := n) hU
  exact (zmod_nnreal_le_of_measurable_lem_2 S hW hN' hE hU.1 hU.2.1 hUI (auxDef_11240 n U A C) hγ
    (of_measurable_i_union_lem hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)).1

theorem of_measurable_zmod_lem_3 (hW : auxDef_5356) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : AuxNs5949 n A)
    (hC : AuxNs5949 n C) (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (aux_sym_3718 aux_sym_2291 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, AuxNs5949 n (aux_sym_3718 j)) (h_step_15598 : ∀ j, AuxNs5949 n (aux_sym_2291 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ aux_decl_165 p, (ρ j m μ : ℝ) ≤ μ)
    (h_step_43467 : ∀ j m, ∀ μ ∈ aux_decl_165 p, C m μ < A m μ → aux_sym_2291 j m μ + ρ j m μ ≤ aux_sym_3718 j m μ)
    (h_step_49295 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ aux_decl_165 p, ρ j m μ ≤ t ∧ t ≤ aux_sym_3718 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ aux_decl_165 p, aux_sym_2291 j m μ ≤ aux_sym_3718 j m μ ∧ aux_sym_3718 j (m + 1) μ ≤ aux_sym_2291 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : measurableIUnionDef_2 p δ' (nnrealIndicatorDef_7 p n A C ρ) U) :
    ∀ s : OnePoint (aux_sym_7932 p), aux_sym_34 (aux_sym_352 E₁ E₂) ((zmodNnrealFinsetDef_22 S n N' U A C E₁ E₂).aux_sym_347 s) := by
  obtain ⟨hpos, hUI, hγ⟩ := aux_eq_zero_lem_168 (A := A) (C := C) (n := n) hU
  exact (zmod_nnreal_le_of_measurable_lem_2 S hW hN' hE hU.1 hU.2.1 hUI (auxDef_11240 n U A C) hγ
    (of_measurable_i_union_lem hC hU.1 hU.2.1 hpos hU.2.2.1 hAC)).2.1

theorem le_of_measurable_zmod_lem_3 (hW : auxDef_5356) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : AuxNs5949 n A)
    (hC : AuxNs5949 n C) (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (aux_sym_3718 aux_sym_2291 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, AuxNs5949 n (aux_sym_3718 j)) (h_step_15598 : ∀ j, AuxNs5949 n (aux_sym_2291 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ aux_decl_165 p, (ρ j m μ : ℝ) ≤ μ)
    (h_step_43467 : ∀ j m, ∀ μ ∈ aux_decl_165 p, C m μ < A m μ → aux_sym_2291 j m μ + ρ j m μ ≤ aux_sym_3718 j m μ)
    (h_step_49295 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ aux_decl_165 p, ρ j m μ ≤ t ∧ t ≤ aux_sym_3718 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ aux_decl_165 p, aux_sym_2291 j m μ ≤ aux_sym_3718 j m μ ∧ aux_sym_3718 j (m + 1) μ ≤ aux_sym_2291 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : measurableIUnionDef_2 p δ' (nnrealIndicatorDef_7 p n A C ρ) U) :
    ∀ u : W.M.F, AuxNs3134 u → 0 ≤ aux_sym_6129 (AuxNs4528.aux_sym_2745 _ u) (zmodNnrealFinsetDef_22 S n N' U A C E₁ E₂) := by
  obtain ⟨hpos, hUI, hγ⟩ := aux_eq_zero_lem_168 (A := A) (C := C) (n := n) hU
  have hφ := of_measurable_i_union_lem hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  intro u hu
  have aux_sym_9320 : ∀ {b e : ℕ → ℝ → ℝ≥0}, AuxNs5949 n b → AuxNs5949 n e → ∀ w,
      0 ≤ aux_sym_6129 u (zmodNnrealDef_14 S n b e E₁ E₂ w) := by
    intro b e hb he w
    have hl := (aux_lem_14401 (p := p) hE w).1
    simp only [zmodNnrealDef_14, aux_sym_5829]
    have h1 := aux_lem_3482 S hb (AuxNs2909.aux_decl_90 hl) hu
    have h2 := aux_lem_3482 S he (AuxNs2909.snd hl) hu
    rw [aux_sym_876] at h1 h2
    linarith [aux_lem_27896 u (zmodPrimeNnrealDef_6 S n b (aux_sym_4010 E₁ E₂ w)) (zmodPrimeNnrealDef_6 S n e (aux_sym_8286 E₁ E₂ w))]
  unfold zmodNnrealFinsetDef_22 zmodNnrealFinsetDef_19
  refine le_trans ?_ (aux_lem_27896 _ _ _)
  refine add_nonneg ?_ ?_
  · refine le_trans ?_ (sum_lem_175 _ _ _)
    refine Finset.sum_nonneg fun q hq => ?_
    rw [eq_of_nnreal_lem_359]
    refine mul_nonneg (NNReal.coe_nonneg _) ?_
    have hm : q.1 < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    have hg := card_sum_le_of_measurable_lem_2 S hW (hU.1 q.2) (hUI q.2) hm hN' hE u
    refine le_trans (mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun w _ => aux_sym_9320 ?_ ?_ w)) hg
    · exact of_measurable_lem_19 hW (hU.1 q.2) (hUI q.2) (by omega)
    · exact of_measurable_lem_19 hW (hU.1 q.2) (hUI q.2) (by omega)
  · rw [AuxNs4528.aux_eq_lem_8995]
    exact aux_sym_9320 hφ hφ _

theorem sum_le_of_finset_lem_90 {K : Type} [Field K] [Infinite K] {Λ : AuxNs1460 K} {M : aux_sym_3844.{0} K} {κ : Type} (t : Finset κ)
    (ξ : κ → AuxNs4528 Λ M) : (aux_sym_4518 t ξ).aux_sym_235 ≤ ∑ i ∈ t, (ξ i).aux_sym_235 := by
  have h0 : (0 : AuxNs4528 Λ M).aux_sym_235 = 0 := by
    rw [← aux_sym_10020.nnreal_eq_zero_lem_2 (0 : AuxNs4528 Λ M), AuxNs4528.aux_eq_lem_6298]
    simp
  have key : ∀ l : List κ, ((l.map ξ).foldr (· ⊞₂ ·) 0 : AuxNs4528 Λ M).aux_sym_235 ≤ (l.map fun i => (ξ i).aux_sym_235).sum := by
    intro l
    induction l with
    | nil => simp [h0]
    | cons a l ih =>
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      exact (AuxNs4528.aux_le_lem_6423 _ _).trans (add_le_add le_rfl ih)
  rw [← Finset.sum_map_toList]
  exact key t.toList

theorem integral_finset_le_of_measurable_lem (hW : auxDef_5356) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : AuxNs5949 n A)
    (hC : AuxNs5949 n C) (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (aux_sym_3718 aux_sym_2291 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, AuxNs5949 n (aux_sym_3718 j)) (h_step_15598 : ∀ j, AuxNs5949 n (aux_sym_2291 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ aux_decl_165 p, (ρ j m μ : ℝ) ≤ μ)
    (h_step_43467 : ∀ j m, ∀ μ ∈ aux_decl_165 p, C m μ < A m μ → aux_sym_2291 j m μ + ρ j m μ ≤ aux_sym_3718 j m μ)
    (h_step_49295 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ aux_decl_165 p, ρ j m μ ≤ t ∧ t ≤ aux_sym_3718 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ aux_decl_165 p, aux_sym_2291 j m μ ≤ aux_sym_3718 j m μ ∧ aux_sym_3718 j (m + 1) μ ≤ aux_sym_2291 j m μ) {δ' : ℝ} {U : ι → Set ℝ} (hU : measurableIUnionDef_2 p δ' (nnrealIndicatorDef_7 p n A C ρ) U) :
    (zmodNnrealFinsetDef_22 S n N' U A C E₁ E₂).aux_sym_92 ≤ ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((A m μ : ℝ) - C m μ) * μ ∂measureEnnrealDef p := by
  classical
  haveI hfm : IsFiniteMeasure (measureEnnrealDef p) := by
    haveI : IsFiniteMeasure (volume.restrict (Set.Ico (1 : ℝ) p)) :=
      isFiniteMeasure_restrict.2 measure_Ico_lt_top.ne
    have hinv : Integrable (fun μ : ℝ => μ⁻¹) (volume.restrict (Set.Ico (1 : ℝ) p)) := by
      refine Integrable.of_bound measurable_inv.aestronglyMeasurable 1
        ((ae_restrict_iff' measurableSet_Ico).2 (ae_of_all _ fun μ hμ => ?_))
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith [hμ.1]))]
      exact inv_le_one_of_one_le₀ hμ.1
    unfold measureEnnrealDef
    exact isFiniteMeasure_withDensity_ofReal hinv.2
  obtain ⟨hpos, hUI, -⟩ := aux_eq_zero_lem_168 (A := A) (C := C) (n := n) hU
  have h_step_41930 : MeasurableSet (aux_decl_165 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hmem : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), q.1 < n :=
    fun q hq => Finset.mem_range.1 (Finset.mem_product.1 hq).1
  have hfin : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂).AuxNs1207 :=
    fun q hq => of_measurable_card_lem S hW (hU.1 q.2) (hUI q.2) (hmem q hq) hN' hE
  have h_step_5815 : (zmodNnrealFinsetDef_22 S n N' U A C E₁ E₂).aux_sym_235 ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (auxDef_11240 n U A C q.1 q.2 : ENNReal) * (zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂).aux_sym_235 := by
    unfold zmodNnrealFinsetDef_22 zmodNnrealFinsetDef_19
    refine (AuxNs4528.aux_le_lem_6423 _ _).trans ?_
    rw [AuxNs4528.aux_eq_zero_lem_167, add_zero]
    exact (sum_le_of_finset_lem_90 _ _).trans (le_of_eq (Finset.sum_congr rfl fun q _ => AuxNs4528.aux_eq_lem_6298 _ _))
  have aux_sym_8036 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (auxDef_11240 n U A C q.1 q.2 : ENNReal) * (zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂).aux_sym_235 ≠ ⊤ :=
    fun q hq => ENNReal.mul_ne_top ENNReal.coe_ne_top (hfin q hq)
  have h1 : (zmodNnrealFinsetDef_22 S n N' U A C E₁ E₂).aux_sym_92 ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (auxDef_11240 n U A C q.1 q.2 : ℝ) * (zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂).aux_sym_92 := by
    have h := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 aux_sym_8036) h_step_5815
    rw [ENNReal.toReal_sum aux_sym_8036] at h
    simpa only [AuxNs4528.aux_sym_92, ENNReal.toReal_mul, ENNReal.coe_toReal] using h
  have h2 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (auxDef_11240 n U A C q.1 q.2 : ℝ) * (zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂).aux_sym_92 ≤
        (auxDef_11240 n U A C q.1 q.2 : ℝ) * integralPrimeNnrealDef p (aux_sym_9676 (U q.2)) (aux_sym_9676 (U q.2)) := by
    intro q hq
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    have hd := card_le_of_measurable_lem S hW (hU.1 q.2) (hUI q.2) (hmem q hq) hN' hE
    have h_step_33196 : 0 ≤ integralPrimeNnrealDef p (aux_sym_9676 (U q.2)) (aux_sym_9676 (U q.2)) := by
      unfold integralPrimeNnrealDef
      exact integral_nonneg fun μ => by positivity
    have hk : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    nlinarith
  have aux_sym_2022 : ∀ i μ, (aux_sym_9676 (U i) μ : ℝ) ≤ p := by
    intro i μ
    by_cases hμ : μ ∈ U i
    · have h := hUI i hμ
      rw [hW.1 p] at h
      simp only [aux_sym_9676, Set.indicator_of_mem hμ, Real.coe_toNNReal _ (hpos i μ hμ).le]
      exact h.2.le
    · simp [aux_sym_9676, Set.indicator_of_notMem hμ]
  have h3 : ∀ m, ∑ i, (auxDef_11240 n U A C m i : ℝ) * integralPrimeNnrealDef p (aux_sym_9676 (U i)) (aux_sym_9676 (U i)) ≤
      ∫ μ in aux_decl_165 p, ((A m μ : ℝ) - C m μ) * μ ∂measureEnnrealDef p := by
    intro m
    have hmeas : ∀ i, Measurable fun μ => (aux_sym_9676 (U i) μ : ℝ) * aux_sym_9676 (U i) μ := fun i =>
      have h := (Measurable.indicator measurable_real_toNNReal (hU.1 i)).coe_nnreal_real
      h.mul h
    have hint : ∀ i ∈ (Finset.univ : Finset ι),
        Integrable (fun μ => (auxDef_11240 n U A C m i : ℝ) * ((aux_sym_9676 (U i) μ : ℝ) * aux_sym_9676 (U i) μ)) (measureEnnrealDef p) := by
      intro i _
      refine (Integrable.of_bound (hmeas i).aestronglyMeasurable ((p : ℝ) * p)
        (ae_of_all _ fun μ => ?_)).const_mul _
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul (aux_sym_2022 i μ) (aux_sym_2022 i μ) (NNReal.coe_nonneg _) (Nat.cast_nonneg _)
    have aux_sym_2202 : ∀ μ, ∑ i, (auxDef_11240 n U A C m i : ℝ) * ((aux_sym_9676 (U i) μ : ℝ) * aux_sym_9676 (U i) μ) =
        (nnrealSumDef_14 U (auxDef_11240 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) := by
      intro μ
      unfold nnrealSumDef_14
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hμ : μ ∈ U i
      · simp only [aux_sym_9676, Set.indicator_of_mem hμ]
        ring
      · simp [aux_sym_9676, Set.indicator_of_notMem hμ]
    have aux_sym_6647 : ∀ μ, μ ∉ aux_decl_165 p → (nnrealSumDef_14 U (auxDef_11240 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) = 0 := by
      intro μ hμ
      rw [eq_zero_of_nnreal_lem_60 _ _ fun i hi => hμ (hUI i hi)]
      simp
    obtain ⟨aux_sym_4949, hBA⟩ := hA.2.1
    obtain ⟨aux_sym_8415, hBC⟩ := hC.2.1
    have hf_int : Integrable (fun μ => (nnrealSumDef_14 U (auxDef_11240 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ)) (measureEnnrealDef p) := by
      refine Integrable.of_bound (((measurable_of_nnreal_lem_7 hU.1 _ m).coe_nnreal_real).mul
        measurable_real_toNNReal.coe_nnreal_real).aestronglyMeasurable ((aux_sym_4949 : ℝ) * p) (ae_of_all _ fun μ => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      by_cases hμ : μ ∈ aux_decl_165 p
      · have h := hμ
        rw [hW.1 p] at h
        have hs := aux_le_lem_1602 (n := n) (A := A) (C := C) hU.2.1 hpos m μ
        have hs' : (nnrealSumDef_14 U (auxDef_11240 n U A C) m μ : ℝ) ≤ aux_sym_4949 := by
          have : nnrealSumDef_14 U (auxDef_11240 n U A C) m μ ≤ aux_sym_4949 := hs.trans (tsub_le_self.trans (hBA m μ))
          exact_mod_cast this
        rw [Real.coe_toNNReal _ (by linarith [h.1])]
        exact mul_le_mul hs' h.2.le (by linarith [h.1]) (NNReal.coe_nonneg _)
      · rw [aux_sym_6647 μ hμ]
        positivity
    have hg_int : IntegrableOn (fun μ => ((A m μ : ℝ) - C m μ) * μ) (aux_decl_165 p) (measureEnnrealDef p) := by
      show Integrable (fun μ => ((A m μ : ℝ) - C m μ) * μ) ((measureEnnrealDef p).restrict (aux_decl_165 p))
      refine Integrable.of_bound ((((hA.1 m).coe_nnreal_real).sub (hC.1 m).coe_nnreal_real).mul
        measurable_id).aestronglyMeasurable (((aux_sym_4949 : ℝ) + aux_sym_8415) * p) ((ae_restrict_iff' h_step_41930).2 (ae_of_all _ fun μ hμ => ?_))
      have h := hμ
      rw [hW.1 p] at h
      have hA' : ((A m μ : ℝ)) ≤ aux_sym_4949 := by exact_mod_cast hBA m μ
      have hC' : ((C m μ : ℝ)) ≤ aux_sym_8415 := by exact_mod_cast hBC m μ
      have h0 : (0 : ℝ) ≤ A m μ := NNReal.coe_nonneg _
      have h_step_51736 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith [h.1] : (0 : ℝ) < μ)]
      have habs : |(A m μ : ℝ) - C m μ| ≤ aux_sym_4949 + aux_sym_8415 := by
        rw [abs_le]
        constructor <;> linarith
      exact mul_le_mul habs h.2.le (by linarith [h.1]) (by positivity)
    calc ∑ i, (auxDef_11240 n U A C m i : ℝ) * integralPrimeNnrealDef p (aux_sym_9676 (U i)) (aux_sym_9676 (U i))
        = ∫ μ, ∑ i, (auxDef_11240 n U A C m i : ℝ) * ((aux_sym_9676 (U i) μ : ℝ) * aux_sym_9676 (U i) μ) ∂measureEnnrealDef p := by
          rw [integral_finsetSum _ hint]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul]
          rfl
      _ = ∫ μ, (nnrealSumDef_14 U (auxDef_11240 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) ∂measureEnnrealDef p :=
          integral_congr_ae (ae_of_all _ aux_sym_2202)
      _ = ∫ μ in aux_decl_165 p, (nnrealSumDef_14 U (auxDef_11240 n U A C) m μ : ℝ) * (μ.toNNReal : ℝ) ∂measureEnnrealDef p :=
          (setIntegral_eq_integral_of_forall_compl_eq_zero aux_sym_6647).symm
      _ ≤ ∫ μ in aux_decl_165 p, ((A m μ : ℝ) - C m μ) * μ ∂measureEnnrealDef p := by
          refine setIntegral_mono_on hf_int.integrableOn hg_int h_step_41930 fun μ hμ => ?_
          have h := hμ
          rw [hW.1 p] at h
          have hs := aux_le_lem_1602 (n := n) (A := A) (C := C) hU.2.1 hpos m μ
          have hs' : (nnrealSumDef_14 U (auxDef_11240 n U A C) m μ : ℝ) ≤ (A m μ : ℝ) - C m μ := by
            rw [← NNReal.coe_sub (hAC m μ hμ).1]
            exact_mod_cast hs
          rw [Real.coe_toNNReal _ (by linarith [h.1])]
          exact mul_le_mul_of_nonneg_right hs' (by linarith [h.1])
  calc (zmodNnrealFinsetDef_22 S n N' U A C E₁ E₂).aux_sym_92
      ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (auxDef_11240 n U A C q.1 q.2 : ℝ) * (zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂).aux_sym_92 := h1
    _ ≤ ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
          (auxDef_11240 n U A C q.1 q.2 : ℝ) * integralPrimeNnrealDef p (aux_sym_9676 (U q.2)) (aux_sym_9676 (U q.2)) := Finset.sum_le_sum h2
    _ = ∑ m ∈ Finset.range n, ∑ i, (auxDef_11240 n U A C m i : ℝ) * integralPrimeNnrealDef p (aux_sym_9676 (U i)) (aux_sym_9676 (U i)) :=
          Finset.sum_product _ _ _
    _ ≤ ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((A m μ : ℝ) - C m μ) * μ ∂measureEnnrealDef p :=
          Finset.sum_le_sum fun m _ => h3 m

end aux_sym_9833.Cone.AuxNs2527
