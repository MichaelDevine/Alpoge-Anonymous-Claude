module
public import Proofs.Measure.MeasurableMeasureIntegrable153
public import Proofs.Measure.MeasurableMeasureZmodLe30
public import Proofs.Measure.MeasurableMeasureIntegrableEq56
public import Proofs.Measure.MeasurableMeasureIntegrableLe89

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

theorem integral_zmod_le_of_measurable_lem (hW : auxDef_5356) {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) (hA : AuxNs5949 n A)
    (hC : AuxNs5949 n C) (hAC : ∀ m, ∀ μ ∈ aux_decl_165 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) (hE : AuxNs2909 (aux_sym_352 E₁ E₂))
    (aux_sym_3718 aux_sym_2291 ρ : J → ℕ → ℝ → ℝ≥0) (haJ : ∀ j, AuxNs5949 n (aux_sym_3718 j)) (h_step_15598 : ∀ j, AuxNs5949 n (aux_sym_2291 j))
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ aux_decl_165 p, (ρ j m μ : ℝ) ≤ μ)
    (h_step_43467 : ∀ j m, ∀ μ ∈ aux_decl_165 p, C m μ < A m μ → aux_sym_2291 j m μ + ρ j m μ ≤ aux_sym_3718 j m μ)
    (h_step_49295 : ∀ j, (∃ t : ℝ≥0, ∀ m, ∀ μ ∈ aux_decl_165 p, ρ j m μ ≤ t ∧ t ≤ aux_sym_3718 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ aux_decl_165 p, aux_sym_2291 j m μ ≤ aux_sym_3718 j m μ ∧ aux_sym_3718 j (m + 1) μ ≤ aux_sym_2291 j m μ) {δ : ℝ} (hδ : 0 < δ) : ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ' : ℝ, 0 < δ' → δ' ≤ δ₀ → ∀ (ι : Type) [Fintype ι] (U : ι → Set ℝ), measurableIUnionDef_2 p δ' (nnrealIndicatorDef_7 p n A C ρ) U →
      ∀ (N : Finset (OnePoint (ZMod p))), Disjoint N N' → ∀ (aux_sym_10603 : OnePoint (ZMod p) → J)
        (L L' : OnePoint (ZMod p) → aux_sym_1797 → ZMod (p ^ n)), (∀ v ∈ N, AuxNs6901 E₁ E₂ v (L v) (L' v)) →
        ∑ v ∈ N, (aux_decl_156 p n (aux_sym_3718 (aux_sym_10603 v) + aux_sym_2291 (aux_sym_10603 v)) C +
            ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 (aux_sym_10603 v) m + ρ (aux_sym_10603 v) m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) -
            4 * n * (N'.card : ℝ)⁻¹ *
              ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (ρ (aux_sym_10603 v) m)) (aux_sym_9833.aux_sym_23 p (A m - C m))) -
          ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((A m μ : ℝ) - C m μ) * μ ∂measureEnnrealDef p - N.card * δ ≤
        AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p))
          (fun v => zmodPrimeNnrealDef_6 S n (aux_sym_3718 (aux_sym_10603 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))) (L (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) ⊞₂
            zmodPrimeNnrealDef_6 S n (aux_sym_2291 (aux_sym_10603 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))) (L' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))) (zmodNnrealFinsetDef_22 S n N' U A C E₁ E₂) := by
  obtain ⟨aux_sym_4949, hBA⟩ := hA.2.1
  choose aux_sym_7990 hBc using fun j => (h_step_15598 j).2.1
  set h_step_53115 : ℝ≥0 := ∑ j, aux_sym_7990 j with h_step_46480
  have h_step_29197 : ∀ j m μ, aux_sym_2291 j m μ ≤ h_step_53115 := fun j m μ =>
    (hBc j m μ).trans (Finset.single_le_sum (f := aux_sym_7990) (fun _ _ => zero_le) (Finset.mem_univ j))
  set Λ : ℝ := (measureEnnrealDef p).real Set.univ with h_step_34381
  have h_step_24673 : 0 ≤ Λ := measureReal_nonneg
  have aux_sym_6640 : (1 : ℝ) ≤ N'.card := by exact_mod_cast (show 1 ≤ N'.card by omega)
  have hε0 : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
  have aux_sym_3785 : (N'.card : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ aux_sym_6640
  set aux_sym_8323 : ℝ := (1 + 4 * n) * (p ^ 2 + aux_sym_4949 * p) + (2 * n + 3) * aux_sym_4949 * p ^ 2 with h_step_52606
  set AuxStruct224 : ℝ := n * (h_step_53115 * p * Λ + aux_sym_8323 * Λ) with h_step_4558
  have h_step_12115 : 0 ≤ AuxStruct224 := by positivity
  refine ⟨δ / (AuxStruct224 + 1), by positivity, fun δ' aux_sym_6898 h_step_40278 ι _ U hU N hNN' aux_sym_10603 L L' h_step_51169 => ?_⟩
  have h_step_1806 : δ' * AuxStruct224 ≤ δ := by
    calc δ' * AuxStruct224 ≤ δ / (AuxStruct224 + 1) * AuxStruct224 := mul_le_mul_of_nonneg_right h_step_40278 h_step_12115
      _ ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith
  obtain ⟨hpos, hUI, hγ⟩ := aux_eq_zero_lem_168 (A := A) (C := C) (n := n) hU
  have hφ := of_measurable_i_union_lem hC hU.1 hU.2.1 hpos hU.2.2.1 hAC
  have h_step_41930 : ∀ μ ∈ aux_decl_165 p, 1 < μ ∧ μ < p := fun μ hμ => by
    rw [hW.1 p] at hμ
    exact hμ
  have h_step_11012 : MeasurableSet (aux_decl_165 p) := by
    rw [hW.1 p]
    exact measurableSet_Ioo
  have hinv : ∀ v, Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 (K := aux_sym_7932 p) p v) = v := fun v =>
    Function.leftInverse_invFun (aux_sym_138 (K := aux_sym_7932 p) p).injective v
  unfold zmodNnrealFinsetDef_22
  refine le_trans ?_ ((zmod_nnreal_le_of_measurable_lem_2 S hW hN' hE hU.1 hU.2.1 hUI (auxDef_11240 n U A C) hγ hφ).2.2.2
    (N.map (aux_sym_138 (K := aux_sym_7932 p) p)) _)
  set aux_sym_3981 : ℝ := 1 - (2 * n + 2) * (N'.card : ℝ)⁻¹ - (2 * n + 3) * δ' with h_step_52416
  set aux_sym_10140 : OnePoint (ZMod p) → ℕ × ι → ℝ := fun v q =>
    aux_decl_156 p n (aux_sym_3718 (aux_sym_10603 v) + aux_sym_2291 (aux_sym_10603 v)) (auxDef_5939 q.1 (aux_sym_9676 (U q.2))) +
      integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 (aux_sym_10603 v) q.1)) (aux_sym_9676 (U q.2)) +
      ((⨅ μ : U q.2, ρ (aux_sym_10603 v) q.1 μ : ℝ≥0) : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9676 (U q.2)) * aux_sym_3981 with h_step_14695
  have h_step_19583 : ∀ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (auxDef_11240 n U A C q.1 q.2 : ℝ) * (∑ v ∈ N, aux_sym_10140 v q - integralPrimeNnrealDef p (aux_sym_9676 (U q.2)) (aux_sym_9676 (U q.2))) ≤
        (auxDef_11240 n U A C q.1 q.2 : ℝ) * AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p))
          (fun v => zmodPrimeNnrealDef_6 S n (aux_sym_3718 (aux_sym_10603 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)))
              (L (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) ⊞₂
            zmodPrimeNnrealDef_6 S n (aux_sym_2291 (aux_sym_10603 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)))
              (L' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v))) (zmodNnrealFinsetDef S n N' (U q.2) q.1 E₁ E₂) := by
    rintro ⟨m, i⟩ hq
    have hm : m < n := Finset.mem_range.1 (Finset.mem_product.1 hq).1
    rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ auxDef_11240 n U A C m i from zero_le) with h0 | h_step_47541
    · simp [← h0]
    refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg _)
    unfold AuxNs4528.AuxNs6552
    rw [Finset.sum_map]
    have aux_sym_4448 := card_le_of_measurable_lem S hW (hU.1 i) (hUI i) hm hN' hE (E₁ := E₁) (E₂ := E₂)
    have hκ : 0 ≤ integralPrimeNnrealDef p (aux_sym_9676 (U i)) (aux_sym_9676 (U i)) :=
      integral_nonneg fun μ => mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)
    have h_step_13757 : (zmodNnrealFinsetDef S n N' (U i) m E₁ E₂).aux_sym_92 ≤ integralPrimeNnrealDef p (aux_sym_9676 (U i)) (aux_sym_9676 (U i)) := by
      refine aux_sym_4448.trans ?_
      nlinarith
    have aux_sym_6589 : ∀ v ∈ N, aux_sym_10140 v (m, i) ≤ AuxNs4528.aux_sym_281 (aux_sym_138 (K := aux_sym_7932 p) p v)
        (zmodPrimeNnrealDef_6 S n (aux_sym_3718 (aux_sym_10603 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 (K := aux_sym_7932 p) p v))))
            (L (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 (K := aux_sym_7932 p) p v))) ⊞₂
          zmodPrimeNnrealDef_6 S n (aux_sym_2291 (aux_sym_10603 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 (K := aux_sym_7932 p) p v))))
            (L' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) (aux_sym_138 (K := aux_sym_7932 p) p v))))
        (zmodNnrealFinsetDef S n N' (U i) m E₁ E₂) := by
      intro v aux_sym_6589
      rw [hinv v]
      obtain ⟨lo, hlo, h_step_52389⟩ := hU.2.2.2.1 i
      refine le_of_zmod_lem_31 S hW hN' hE (hU.1 i) (hUI i) hlo aux_sym_6898.le h_step_52389 hm
        (Finset.disjoint_left.1 hNN' aux_sym_6589) (h_step_51169 v aux_sym_6589) (haJ _) (h_step_15598 _)
        (fun μ hμ => (hρ _ _).2 μ (hUI i hμ)) (fun μ hμ => ?_) ?_
      · refine h_step_43467 _ m μ (hUI i hμ) ?_
        have h1 := aux_le_lem_10612 (A := A) (C := C) (U := U) hm hμ (hpos i μ hμ)
        have h2 : 0 < auxDef_11240 n U A C m i * μ.toNNReal :=
          mul_pos h_step_47541 (Real.toNNReal_pos.2 (hpos i μ hμ))
        exact tsub_pos_iff_lt.1 (h2.trans_le h1)
      · rcases h_step_49295 (aux_sym_10603 v) with ⟨t, ht⟩ | hint
        · exact Or.inl ⟨t, fun μ hμ => ht m μ hμ⟩
        · exact Or.inr hint
    have := Finset.sum_le_sum aux_sym_6589
    simp only [aux_sym_10140] at this ⊢
    linarith
  have hcst : ∑ v ∈ N, aux_decl_156 p n (aux_sym_3718 (aux_sym_10603 v) + aux_sym_2291 (aux_sym_10603 v)) (nnrealFinsetSumDef_3 n U A C) ≤
      AuxNs4528.AuxNs6552 (N.map (aux_sym_138 (K := aux_sym_7932 p) p))
          (fun v => zmodPrimeNnrealDef_6 S n (aux_sym_3718 (aux_sym_10603 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)))
              (L (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)) ⊞₂
            zmodPrimeNnrealDef_6 S n (aux_sym_2291 (aux_sym_10603 (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)))
              (L' (Function.invFun (aux_sym_138 (K := aux_sym_7932 p) p) v)))
        (AuxNs4528.aux_sym_2745 (AuxNs1460.aux_decl_111 (aux_sym_7932 p) p) (zmodNnrealDef_14 S n (nnrealFinsetSumDef_3 n U A C) (nnrealFinsetSumDef_3 n U A C) E₁ E₂
          ((0 : ZMod p) : OnePoint (ZMod p)))) := by
    rw [AuxNs4528.sum_eq_lem_863, Finset.sum_map]
    refine Finset.sum_le_sum fun v aux_sym_6589 => ?_
    simp only [hinv v]
    have h := finset_sum_le_of_zmod_lem_6 S (haJ (aux_sym_10603 v)) (h_step_15598 (aux_sym_10603 v)) hφ hφ (fun m μ _ => ⟨le_rfl, hφ.2.2.1 m μ⟩) hE (h_step_51169 v aux_sym_6589)
      ((0 : ZMod p) : OnePoint (ZMod p))
    have h0 : ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_3718 (aux_sym_10603 v) m ⊓ aux_sym_2291 (aux_sym_10603 v) m))
        (aux_sym_9833.aux_sym_23 p (nnrealFinsetSumDef_3 n U A C m - nnrealFinsetSumDef_3 n U A C m)) = 0 :=
      Finset.sum_eq_zero fun m _ => by simp [integralPrimeNnrealDef, aux_sym_9833.aux_sym_23]
    linarith
  have h_step_55146 : ∀ v ∈ N,
      aux_decl_156 p n (aux_sym_3718 (aux_sym_10603 v) + aux_sym_2291 (aux_sym_10603 v)) C +
          ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 (aux_sym_10603 v) m + ρ (aux_sym_10603 v) m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) -
          4 * n * (N'.card : ℝ)⁻¹ *
            ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (ρ (aux_sym_10603 v) m)) (aux_sym_9833.aux_sym_23 p (A m - C m)) ≤
        aux_decl_156 p n (aux_sym_3718 (aux_sym_10603 v) + aux_sym_2291 (aux_sym_10603 v)) (nnrealFinsetSumDef_3 n U A C) +
          ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (auxDef_11240 n U A C q.1 q.2 : ℝ) * aux_sym_10140 v q + δ :=
    fun v _ => nnreal_finset_le_of_measurable_lem hW hA hC hAC hBA h_step_29197 hρ aux_sym_6898.le hU (aux_sym_10603 v) (haJ (aux_sym_10603 v)) (h_step_15598 (aux_sym_10603 v)) hε0 aux_sym_3785 h_step_1806
  have h_step_14260 := integral_finset_le_lem_5 hW hA hC hAC hU
  have hsum := Finset.sum_le_sum h_step_19583
  simp only [mul_sub, Finset.sum_sub_distrib] at hsum
  have hswap : ∑ v ∈ N, ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι),
      (auxDef_11240 n U A C q.1 q.2 : ℝ) * aux_sym_10140 v q =
      ∑ q ∈ Finset.range n ×ˢ (Finset.univ : Finset ι), (auxDef_11240 n U A C q.1 q.2 : ℝ) * ∑ v ∈ N, aux_sym_10140 v q := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ => (Finset.mul_sum _ _ _).symm
  have aux_sym_9320 := Finset.sum_le_sum h_step_55146
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hswap] at aux_sym_9320
  linarith

end aux_sym_9833.Cone.AuxNs2527
