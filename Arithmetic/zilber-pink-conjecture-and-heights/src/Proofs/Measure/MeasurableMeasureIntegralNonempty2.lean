module
public import Proofs.Measure.MeasureIntegralZmodDefs3
public import Proofs.Measure.MeasurableMeasureIntegrable165
public import Proofs.Measure.MeasureZmodPrimeLe84

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_9833.Cone aux_sym_9833.AuxNs6633 aux_sym_9833.AuxNs1532 aux_sym_9833.AuxNs5703

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (aux_sym_9860 : aux_sym_10109 D)


theorem card_nonempty_of_zmod_log_lem (hw : auxDef_5356) {t lam e S : ℝ} {k i₀ n : ℕ} {om : ℕ → ℝ → ℝ≥0}
    (h : NnrealStruct4 t lam e S k i₀ n om) {h_step_36706 h_step_26997 : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 (aux_sym_352 h_step_36706 h_step_26997))
    {N' : Finset (OnePoint (ZMod p))} (hN' : 3 ≤ N'.card) {δ M : ℝ} (hδ : 0 < δ) (hM : 1 ≤ M)
    (hn : (n : ℝ) ≤ M) (hnp : n * Real.log p ≤ M) (hSM : S ≤ M) (ht : 1 ≤ t) :
    Nonempty (ZmodNnrealFinsetStruct aux_sym_9860 n h_step_36706 h_step_26997 t lam e k om N' (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) δ) := by
  classical
  have aux_sym_9449 : 0 < t := h.aux_sym_2130
  have hpos : ∀ μ ∈ aux_decl_165 p, 0 < μ := fun μ hμ => one_pos.trans (aux_lt_lem_227 hw hμ).1
  have h_step_45122 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hng : (i₀ : ℝ) + 3 ≤ n := by
    have h1 := h.fld_2754
    have h2 : 0 < 1 / (2 * e) := by have := h.aux_sym_1729; positivity
    linarith
  have hi₀ : i₀ ≤ n := by exact_mod_cast (by linarith : (i₀ : ℝ) ≤ n)
  have hn1 : 1 ≤ n := by exact_mod_cast (by linarith [(Nat.cast_nonneg i₀ : (0 : ℝ) ≤ i₀)] : (1 : ℝ) ≤ n)
  set tt : ℝ≥0 := t.toNNReal with h_step_47243
  have h_step_36891 : (tt : ℝ) = t := Real.coe_toNNReal t aux_sym_9449.le
  obtain ⟨hpS, h_step_32101, h_step_51427, h_step_20570⟩ := aux_lem_19954 h
  obtain ⟨-, -, h_step_13127, -⟩ := aux_lem_14819 h
  obtain ⟨h_step_46079, h_step_5450⟩ := aux_lem_1513 h
  obtain ⟨h_step_4123, aux_sym_10160, h_step_28783, haN⟩ := AuxNs1532.aux_lem_3743 h
  have hom : AuxNs5949 n om := aux_lem_17639 h.aux_sym_3831 hi₀
  obtain ⟨aux_sym_7990, hBc⟩ := h_step_13127.2.1
  obtain ⟨aux_sym_10112, h_step_44554⟩ := hpS.2.1
  have h_step_44126 : ∀ μ, (AuxNs1532.aux_sym_7793 t μ : ℝ) ≤ t := fun μ => by
    simp only [AuxNs1532.aux_sym_7793, Real.coe_toNNReal']; exact max_le (min_le_right _ _) aux_sym_9449.le
  have h_step_15258 : ∀ μ, AuxNs1532.aux_sym_7793 t μ ≤ tt := fun μ => Real.toNNReal_le_toNNReal (min_le_right _ _)
  have h_step_2873 : ∀ μ ∈ aux_decl_165 p, (AuxNs1532.aux_sym_7793 t μ : ℝ) ≤ μ := fun μ hμ => by
    simp only [AuxNs1532.aux_sym_7793, Real.coe_toNNReal']; exact max_le (min_le_left _ _) (hpos μ hμ).le
  have h_step_21234 : Measurable (AuxNs1532.aux_sym_7793 t) := (measurable_id.min measurable_const).real_toNNReal
  have aux_sym_8854 : ∀ μ, 0 < μ → t * AuxNs6633.aux_decl_274 t μ = min μ t := fun μ hμ => by
    simp only [AuxNs6633.aux_decl_274, auxDef_6450, max_eq_left hμ.le]
    rw [mul_min_of_nonneg _ _ aux_sym_9449.le, mul_one, mul_div_cancel₀ _ aux_sym_9449.ne', min_comm]
  have h_step_10728 : ∀ μ, 0 ≤ AuxNs6633.aux_decl_274 t μ := fun μ => by
    simp only [AuxNs6633.aux_decl_274, auxDef_6450]; exact le_min zero_le_one (div_nonneg (le_max_right _ _) aux_sym_9449.le)
  have hτ1 : ∀ m, ∀ μ ∈ aux_decl_165 p, ((pS t lam e om n m μ - aux_sym_6561 t lam e om n m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    obtain ⟨hp, hq, -⟩ := aux_le_lem_7806 h (hpos μ hμ) m
    have h1 := AuxNs4213.aux_le_lem_2934 (aux_lem_7883 h (hpos μ hμ)) m
    have h2 := h_step_10728 μ
    have h3 : pS t lam e om n m μ ≤ aux_sym_6561 t lam e om n m μ + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast; rw [hp, hq]; unfold AuxNs4213.p; linarith
    exact_mod_cast tsub_le_iff_left.2 h3
  have h_step_4467 : ∀ m, ∀ μ ∈ aux_decl_165 p, aux_sym_6561 t lam e om n m μ ≤ pS t lam e om n m μ :=
    fun m μ hμ => (aux_sym_10025 h m (hpos μ hμ)).1.1
  have aux_sym_5014 : ∀ m, ∀ μ ∈ aux_decl_165 p, nnrealDef_77 e om m μ ≤ nnrealDef_49 t lam e om m μ :=
    fun m μ hμ => (aux_sym_10025 h m (hpos μ hμ)).2.2.2.1
  have hb1 : ∀ m, ∀ μ ∈ aux_decl_165 p, ((nnrealDef_49 t lam e om m μ - nnrealDef_77 e om m μ : ℝ≥0) : ℝ) ≤ 1 := by
    intro m μ hμ
    obtain ⟨hX, hY⟩ := eq_of_nnreal_lem_166 t lam e om m μ
    obtain ⟨h1, h2⟩ := AuxNs4213.aux_le_lem_413 (aux_lem_7883 h (hpos μ hμ)) m
    have h3 : nnrealDef_49 t lam e om m μ ≤ nnrealDef_77 e om m μ + 1 := by
      rw [← NNReal.coe_le_coe]; push_cast
      simp only [nnrealDef_49, nnrealDef_77]; rw [hX, hY]; linarith
    exact_mod_cast tsub_le_iff_left.2 h3
  have h_step_1806 : ∀ R : ℝ, R ≤ n * (t * 1 * Real.log p) →
      4 * n * (N'.card : ℝ)⁻¹ * R + δ ≤ t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) := by
    intro R hR
    have hc : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have h1 : (n : ℝ) * R ≤ t * M ^ 2 := by
      calc (n : ℝ) * R ≤ n * (n * (t * 1 * Real.log p)) := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg n)
        _ = t * (n * (n * Real.log p)) := by ring
        _ ≤ t * (M * M) := mul_le_mul_of_nonneg_left
            (mul_le_mul hn hnp (mul_nonneg (Nat.cast_nonneg n) h_step_45122) (by linarith)) aux_sym_9449.le
        _ = t * M ^ 2 := by ring
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h2 : 1 ≤ t * M ^ 2 := by nlinarith
    have h3 := mul_le_mul_of_nonneg_left h1 hc
    nlinarith [mul_nonneg hc (by linarith : (0 : ℝ) ≤ t * M ^ 2), mul_le_mul_of_nonneg_right h2 hδ.le]
  have h_step_23817 : ∀ g : ℝ, g ≤ n * (1 * 1 * Real.log p) →
      (N'.card : ℝ)⁻¹ * √(2 * g) + δ ≤ 10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ) := by
    intro g hg
    have hc : 0 ≤ (N'.card : ℝ)⁻¹ := by positivity
    have hM2 : 1 ≤ M ^ 2 := one_le_pow₀ hM
    have h1 : √(2 * g) ≤ 10 * M ^ 2 := by
      calc √(2 * g) ≤ √((10 * M ^ 2) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = 10 * M ^ 2 := Real.sqrt_sq (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h1 hc, mul_le_mul_of_nonneg_right hM2 hδ.le]
  have h_step_41797 : aux_decl_156 p n (pS t lam e om n - aux_sym_6561 t lam e om n) (pS t lam e om n - aux_sym_6561 t lam e om n) ≤
      n * (1 * 1 * Real.log p) := log_finset_le_of_nnreal_lem zero_le_one zero_le_one hτ1 hτ1
  have hgb : aux_decl_156 p n (nnrealDef_49 t lam e om - nnrealDef_77 e om) (nnrealDef_49 t lam e om - nnrealDef_77 e om) ≤
      n * (1 * 1 * Real.log p) := log_finset_le_of_nnreal_lem zero_le_one zero_le_one hb1 hb1
  let h_step_2312 : ℕ → ℝ → ℝ≥0 := fun m μ =>
    if aux_sym_6561 t lam e om n m μ < pS t lam e om n m μ then tt * (nnrealDef_223 t lam e om n m μ - nnrealDef_66 t lam e om n m μ) else 0
  have h_step_55334 : ∀ m μ, aux_sym_6561 t lam e om n m μ < pS t lam e om n m μ → m < n := by
    intro m μ hlt
    by_contra hm
    rw [hpS.2.2.2 m (not_lt.1 hm)] at hlt
    exact (not_lt_zero hlt)
  have h_step_25798 : ∀ m, ∀ μ ∈ aux_decl_165 p, (h_step_2312 m μ : ℝ) ≤ min μ t := by
    intro m μ hμ
    have hμ0 := hpos μ hμ
    by_cases hlt : aux_sym_6561 t lam e om n m μ < pS t lam e om n m μ
    · have hm := h_step_55334 m μ hlt
      obtain ⟨hp, hq, hx, -⟩ := aux_le_lem_7806 h hμ0 m
      obtain ⟨h_step_22226, h_step_24374, -⟩ := hx hm
      have hxy := (aux_sym_10025 h m hμ0).2.1.1
      have hτ : 0 < AuxNs4213.aux_sym_358 e (AuxNs6633.aux_decl_274 t μ) (AuxNs6633.aux_sym_4184 lam μ) (AuxNs6633.aux_decl_232 om μ) m := by
        have : (aux_sym_6561 t lam e om n m μ : ℝ) < pS t lam e om n m μ := by exact_mod_cast hlt
        rw [hp, hq] at this; unfold AuxNs4213.p at this; linarith
      obtain ⟨-, hd⟩ := AuxNs4213.aux_le_lem_414 (aux_lem_7883 h hμ0) m hm hτ
      have aux_sym_1515 : (h_step_2312 m μ : ℝ) = t * ((nnrealDef_223 t lam e om n m μ : ℝ) - nnrealDef_66 t lam e om n m μ) := by
        simp only [h_step_2312, hlt, ↓reduceIte]; push_cast [NNReal.coe_sub hxy, h_step_36891]; ring
      rw [aux_sym_1515, ← aux_sym_8854 μ hμ0, h_step_22226, h_step_24374]
      unfold AuxNs4213.d at hd
      exact mul_le_mul_of_nonneg_left hd aux_sym_9449.le
    · simp only [h_step_2312, hlt, ↓reduceIte, NNReal.coe_zero]; exact le_min hμ0.le aux_sym_9449.le
  have h_step_54669 : ∀ m, Measurable (h_step_2312 m) := fun m =>
    Measurable.ite (measurableSet_lt (h_step_32101.1 m) (hpS.1 m))
      (measurable_const.mul ((h_step_51427.1 m).sub (h_step_20570.1 m))) measurable_const
  let aux_sym_3718 : Bool → ℕ → ℝ → ℝ≥0 := fun j => bif j then tt • aux_sym_5446 t lam e om n else tt • nnrealDef_223 t lam e om n
  let aux_sym_2291 : Bool → ℕ → ℝ → ℝ≥0 := fun j => bif j then tt • auxDef_222 t lam e om n else tt • nnrealDef_66 t lam e om n
  let h_step_27761 : Bool → ℕ → ℝ → ℝ≥0 := fun j m => bif j then AuxNs1532.aux_sym_7793 t else h_step_2312 m
  have h_step_50078 : ∀ j m, ∀ μ ∈ aux_decl_165 p, aux_sym_6561 t lam e om n m μ < pS t lam e om n m μ →
      aux_sym_2291 j m μ + h_step_27761 j m μ ≤ aux_sym_3718 j m μ := by
    intro j m μ hμ hlt
    have hμ0 := hpos μ hμ
    have hm := h_step_55334 m μ hlt
    cases j
    · show tt * nnrealDef_66 t lam e om n m μ + h_step_2312 m μ ≤ tt * nnrealDef_223 t lam e om n m μ
      have hxy := (aux_sym_10025 h m hμ0).2.1.1
      simp only [h_step_2312, hlt, ↓reduceIte]
      rw [← mul_add, add_tsub_cancel_of_le hxy]
    · show tt * auxDef_222 t lam e om n m μ + AuxNs1532.aux_sym_7793 t μ ≤ tt * aux_sym_5446 t lam e om n m μ
      obtain ⟨-, -, hx, ha⟩ := aux_le_lem_7806 h hμ0 m
      have hc := (hx hm).2.2.2.2
      have haS := ha hm.le
      have hτ := AuxNs4213.aux_le_lem_2934 (aux_lem_7883 h hμ0) m
      have h_step_48180 : aux_sym_5446 t lam e om n m μ = aux_sym_6180 t lam e om n m μ := by simp [aux_sym_5446, hm]
      have hr : (AuxNs1532.aux_sym_7793 t μ : ℝ) = min μ t := by
        simp only [AuxNs1532.aux_sym_7793, Real.coe_toNNReal']; exact max_eq_left (le_min hμ0.le aux_sym_9449.le)
      rw [← NNReal.coe_le_coe]; push_cast
      rw [h_step_48180, h_step_36891, hc, haS, hr, ← aux_sym_8854 μ hμ0]
      have := mul_le_mul_of_nonneg_left hτ aux_sym_9449.le
      simp only [AuxNs4213.a', AuxNs4213.c', AuxNs4213.p]
      nlinarith
  have h_step_50274 : ∀ j, (∃ t0 : ℝ≥0, ∀ m, ∀ μ ∈ aux_decl_165 p, h_step_27761 j m μ ≤ t0 ∧ t0 ≤ aux_sym_3718 j (n - 1) μ) ∨
      ∀ m, ∀ μ ∈ aux_decl_165 p, aux_sym_2291 j m μ ≤ aux_sym_3718 j m μ ∧ aux_sym_3718 j (m + 1) μ ≤ aux_sym_2291 j m μ := by
    intro j
    cases j
    · right
      intro m μ hμ
      have hi := (aux_sym_10025 h m (hpos μ hμ)).2.1
      exact ⟨mul_le_mul_of_nonneg_left hi.1 (by positivity), mul_le_mul_of_nonneg_left hi.2 (by positivity)⟩
    · left
      refine ⟨tt, fun m μ hμ => ⟨h_step_15258 μ, ?_⟩⟩
      show tt ≤ tt * aux_sym_5446 t lam e om n (n - 1) μ
      have hμ0 := hpos μ hμ
      have hlt : n - 1 < n := by omega
      obtain ⟨hp, hq, -, ha⟩ := aux_le_lem_7806 h hμ0 (n - 1)
      have aux_sym_2439 := (AuxNs4213.aux_le_lem_4025 (aux_lem_7883 h hμ0) (n - 1)).1
      have h1 : 1 ≤ aux_sym_5446 t lam e om n (n - 1) μ := by
        have h_step_48180 : aux_sym_5446 t lam e om n (n - 1) μ = aux_sym_6180 t lam e om n (n - 1) μ := by simp [aux_sym_5446, hlt]
        rw [h_step_48180, ← NNReal.coe_le_coe, ha hlt.le]
        simp only [AuxNs4213.a', AuxNs6633.aux_decl_232, NNReal.coe_one]
        have := (om (n - 1) μ).2
        linarith
      exact le_mul_of_one_le_right (by positivity) h1
  obtain ⟨η₁, h_step_31306, h_step_23875, h_step_49862, h_step_47521, hpos₁, h_step_45512, h_step_34616, h_step_24199⟩ :=
    integral_zmod_le_of_measurable_lem_2 aux_sym_9860 hw hN' (A := pS t lam e om n) (C := aux_sym_6561 t lam e om n) hpS h_step_32101
      (fun m μ hμ => (aux_sym_10025 h m (hpos μ hμ)).1) hE hδ aux_sym_3718 aux_sym_2291 h_step_27761
      (fun j => by cases j; exacts [of_nnreal_lem_3 h_step_51427 tt, of_nnreal_lem_3 haN tt])
      (fun j => by cases j; exacts [of_nnreal_lem_3 h_step_20570 tt, of_nnreal_lem_3 h_step_13127 tt])
      (fun j m => by
        cases j
        exacts [⟨h_step_54669 m, fun μ hμ => (h_step_25798 m μ hμ).trans (min_le_left _ _)⟩, ⟨h_step_21234, h_step_2873⟩])
      h_step_50078 h_step_50274
  have h_step_9257 : ∀ (_ : Unit) m, ∀ μ ∈ aux_decl_165 p, nnrealDef_77 e om m μ < nnrealDef_49 t lam e om m μ →
      auxDef_6095 t om m μ + AuxNs1532.aux_sym_7793 t μ ≤ nnrealDef_11 t om n m μ := by
    intro _ m μ _ hlt
    have hm : m < n := by
      by_contra hm
      rw [show nnrealDef_49 t lam e om m = 0 from h_step_46079.2.2.2 m (not_lt.1 hm)] at hlt
      exact not_lt_zero hlt
    calc auxDef_6095 t om m μ + AuxNs1532.aux_sym_7793 t μ ≤ tt * om m μ + tt := add_le_add le_rfl (h_step_15258 μ)
      _ = nnrealDef_11 t om n m μ := by simp [nnrealDef_11, hm, mul_add, tt]
  obtain ⟨η₂, h_step_39470, h_step_3714, h_step_24315, h_step_1234, hpos₂, h_step_27650, h_step_10641, h_step_28006⟩ :=
    integral_zmod_le_of_measurable_lem_2 aux_sym_9860 hw hN' (A := nnrealDef_49 t lam e om) (C := nnrealDef_77 e om) (J := Unit) h_step_46079 h_step_5450
      (fun m μ hμ => (aux_sym_10025 h m (hpos μ hμ)).2.2.2) hE hδ
      (fun _ => nnrealDef_11 t om n) (fun _ => auxDef_6095 t om) (fun _ _ => AuxNs1532.aux_sym_7793 t)
      (fun _ => h_step_4123) (fun _ => aux_sym_10160) (fun _ _ => ⟨h_step_21234, h_step_2873⟩) h_step_9257
      (fun _ => Or.inl ⟨tt, fun m μ _ => ⟨h_step_15258 μ, by
        show tt ≤ nnrealDef_11 t om n (n - 1) μ
        rw [show nnrealDef_11 t om n (n - 1) μ = tt * (om (n - 1) μ + 1) from by simp [nnrealDef_11, (by omega : n - 1 < n), tt]]
        exact le_mul_of_one_le_right (by positivity) le_add_self⟩⟩)
  refine ⟨⟨⟨η₁, h_step_31306, h_step_23875, fun s => (h_step_49862 s).trans (h_step_23817 _ h_step_41797), h_step_47521, hpos₁, h_step_45512, h_step_34616⟩,
    ⟨η₂, h_step_39470, h_step_3714, fun s => (h_step_24315 s).trans (h_step_23817 _ hgb), h_step_1234, hpos₂, h_step_27650, h_step_10641⟩, ?_, ?_, ?_⟩⟩
  · intro s hs L L' hF
    have h_step_14446 := of_zmod_lem_117 hE hF
    have key := h_step_24199 {s} (Finset.disjoint_singleton_left.2 hs) (fun _ => true) (fun _ => L) (fun _ => L')
      (fun v aux_sym_6589 => by rw [Finset.mem_singleton.1 aux_sym_6589]; exact hF)
    simp only [Finset.map_singleton, Finset.sum_singleton, Finset.card_singleton, Nat.cast_one, one_mul] at key
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : aux_decl_156 p n (aux_sym_3718 true + aux_sym_2291 true) (aux_sym_6561 t lam e om n) =
          t * aux_decl_156 p n (fun i μ => aux_sym_5446 t lam e om n i μ + auxDef_222 t lam e om n i μ) (aux_sym_6561 t lam e om n) := by
        have := eq_of_nnreal_lem_433 (p := p) n tt (aux_sym_5446 t lam e om n) (auxDef_222 t lam e om n) (aux_sym_6561 t lam e om n)
        rw [h_step_36891] at this; exact this
      have e2 : ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 true m + h_step_27761 true m))
            (aux_sym_9833.aux_sym_23 p (pS t lam e om n m - aux_sym_6561 t lam e om n m)) =
          t * ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (auxDef_222 t lam e om n m)) (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n m)) +
            ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (AuxNs1532.aux_sym_7793 t)) (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n m)) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ => ?_
        have := of_measurable_nnreal_lem_22 (p := p) (f := tt • auxDef_222 t lam e om n m) (g := AuxNs1532.aux_sym_7793 t)
          (h := aux_sym_2121 t lam e om n m) ((h_step_13127.1 m).const_smul tt) h_step_21234 ((hpS.1 m).sub (h_step_32101.1 m))
          ⟨tt * aux_sym_7990, fun μ => mul_le_mul_of_nonneg_left (hBc m μ) (by positivity)⟩ ⟨tt, h_step_15258⟩
          ⟨aux_sym_10112, fun μ => tsub_le_self.trans (h_step_44554 m μ)⟩
        rw [eq_of_nnreal_lem_431, h_step_36891] at this; exact this
      have aux_sym_7858 : ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (h_step_27761 true m))
            (aux_sym_9833.aux_sym_23 p (pS t lam e om n m - aux_sym_6561 t lam e om n m)) =
          ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (AuxNs1532.aux_sym_7793 t)) (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n m)) := rfl
      have aux_sym_755 : ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((pS t lam e om n m μ : ℝ) - aux_sym_6561 t lam e om n m μ) * μ ∂measureEnnrealDef p =
          ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n m)) (aux_sym_9833.aux_sym_23 p nnrealDef_3) :=
        Finset.sum_congr rfl fun m _ => (integral_eq_of_nnreal_lem_8 hw (h_step_4467 m)).symm
      have aux_sym_6595 := AuxNs1532.finset_sum_mem_lem_27 (p := p) hw h
      have hR := log_finset_le_of_nnreal_lem (p := p) (n := n) (f := fun _ => AuxNs1532.aux_sym_7793 t) (g := aux_sym_2121 t lam e om n)
        aux_sym_9449.le zero_le_one (fun _ μ _ => h_step_44126 μ) hτ1
      have := h_step_1806 _ hR
      rw [e1, e2, aux_sym_7858, aux_sym_755]
      unfold AuxNs1532.aux_sym_8378
      linarith
    · congr 1; funext v
      show zmodPrimeNnrealDef_6 aux_sym_9860 n (tt • aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (tt • auxDef_222 t lam e om n) L' =
        tt • (zmodPrimeNnrealDef_6 aux_sym_9860 n (aux_sym_5446 t lam e om n) L ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_222 t lam e om n) L')
      rw [aux_lem_17964 aux_sym_9860 haN tt (aux_lem_2441 h_step_14446), aux_lem_17964 aux_sym_9860 h_step_13127 tt (aux_lem_25148 h_step_14446), aux_sym_7451]
  · intro N hN hcard L L' hF
    have key := h_step_24199 N hN (fun _ => false) L L' hF
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : aux_decl_156 p n (aux_sym_3718 false + aux_sym_2291 false) (aux_sym_6561 t lam e om n) =
          t * aux_decl_156 p n (fun i μ => nnrealDef_223 t lam e om n i μ + nnrealDef_66 t lam e om n i μ) (aux_sym_6561 t lam e om n) := by
        have := eq_of_nnreal_lem_433 (p := p) n tt (nnrealDef_223 t lam e om n) (nnrealDef_66 t lam e om n) (aux_sym_6561 t lam e om n)
        rw [h_step_36891] at this; exact this
      have e2 : ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2291 false m + h_step_27761 false m))
            (aux_sym_9833.aux_sym_23 p (pS t lam e om n m - aux_sym_6561 t lam e om n m)) =
          t * ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (nnrealDef_223 t lam e om n m)) (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n m)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [show t * integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (nnrealDef_223 t lam e om n m)) (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n m)) =
          integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (tt • nnrealDef_223 t lam e om n m)) (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n m)) by rw [eq_of_nnreal_lem_431, h_step_36891]]
        refine eq_of_nnreal_lem_249 fun μ hμ => ?_
        show (tt * nnrealDef_66 t lam e om n m μ + h_step_2312 m μ) * (pS t lam e om n m μ - aux_sym_6561 t lam e om n m μ) =
          (tt * nnrealDef_223 t lam e om n m μ) * (pS t lam e om n m μ - aux_sym_6561 t lam e om n m μ)
        by_cases hlt : aux_sym_6561 t lam e om n m μ < pS t lam e om n m μ
        · have hxy := (aux_sym_10025 h m (hpos μ hμ)).2.1.1
          simp only [h_step_2312, hlt, ↓reduceIte]
          rw [← mul_add, add_tsub_cancel_of_le hxy]
        · rw [tsub_eq_zero_of_le (not_lt.1 hlt), mul_zero, mul_zero]
      have aux_sym_7858 : ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (h_step_27761 false m))
            (aux_sym_9833.aux_sym_23 p (pS t lam e om n m - aux_sym_6561 t lam e om n m)) =
          ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (h_step_2312 m)) (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n m)) := rfl
      have aux_sym_755 : ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((pS t lam e om n m μ : ℝ) - aux_sym_6561 t lam e om n m μ) * μ ∂measureEnnrealDef p =
          ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (aux_sym_2121 t lam e om n m)) (aux_sym_9833.aux_sym_23 p nnrealDef_3) :=
        Finset.sum_congr rfl fun m _ => (integral_eq_of_nnreal_lem_8 hw (h_step_4467 m)).symm
      have aux_sym_6595 := AuxNs1532.finset_sum_mem_lem_66 (p := p) hw h
      have hR := log_finset_le_of_nnreal_lem (p := p) (n := n) (f := h_step_2312) (g := aux_sym_2121 t lam e om n) aux_sym_9449.le zero_le_one
        (fun m μ hμ => (h_step_25798 m μ hμ).trans (min_le_right _ _)) hτ1
      have aux_sym_10106 := mul_le_mul_of_nonneg_left (h_step_1806 _ hR) (Nat.cast_nonneg k)
      have h7 : lam * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) =
          k * (t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ))) := by rw [h.aux_sym_2466]; ring
      rw [Finset.sum_const, hcard, nsmul_eq_mul, e1, e2, aux_sym_7858, aux_sym_755]
      linarith
    · refine aux_eq_lem_7671 fun v aux_sym_6589 => ?_
      have h_step_14446 := of_zmod_lem_117 hE (hF v aux_sym_6589)
      simp only [AuxNs5099.eq_of_zmod_lem_284]
      show zmodPrimeNnrealDef_6 aux_sym_9860 n (tt • nnrealDef_223 t lam e om n) (L v) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (tt • nnrealDef_66 t lam e om n) (L' v) =
        tt • (zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_223 t lam e om n) (L v) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_66 t lam e om n) (L' v))
      rw [aux_lem_17964 aux_sym_9860 h_step_51427 tt (aux_lem_2441 h_step_14446), aux_lem_17964 aux_sym_9860 h_step_20570 tt (aux_lem_25148 h_step_14446), aux_sym_7451]
  · intro N hN hcard L L' hF
    have key := h_step_28006 N hN (fun _ => ()) L L' hF
    refine le_trans ?_ (key.trans_eq ?_)
    · have e1 : aux_decl_156 p n (nnrealDef_11 t om n + auxDef_6095 t om) (nnrealDef_77 e om) =
          aux_decl_156 p n (fun i μ => nnrealDef_11 t om n i μ + auxDef_6095 t om i μ) (nnrealDef_77 e om) := rfl
      have e2 : ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (auxDef_6095 t om m + AuxNs1532.aux_sym_7793 t))
            (aux_sym_9833.aux_sym_23 p (nnrealDef_49 t lam e om m - nnrealDef_77 e om m)) =
          ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (fun μ => auxDef_6095 t om i μ + AuxNs1532.aux_sym_7793 t μ))
            (aux_sym_9833.aux_sym_23 p (fun μ => nnrealDef_49 t lam e om i μ - nnrealDef_77 e om i μ)) :=
        Finset.sum_congr rfl fun _ _ => rfl
      have aux_sym_7858 : ∑ m ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (AuxNs1532.aux_sym_7793 t))
            (aux_sym_9833.aux_sym_23 p (nnrealDef_49 t lam e om m - nnrealDef_77 e om m)) =
          ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (AuxNs1532.aux_sym_7793 t))
            (aux_sym_9833.aux_sym_23 p (fun μ => nnrealDef_49 t lam e om i μ - nnrealDef_77 e om i μ)) :=
        Finset.sum_congr rfl fun _ _ => rfl
      have aux_sym_755 : ∑ m ∈ Finset.range n, ∫ μ in aux_decl_165 p, ((nnrealDef_49 t lam e om m μ : ℝ) - nnrealDef_77 e om m μ) * μ ∂measureEnnrealDef p =
          ∑ i ∈ Finset.range n, integralPrimeNnrealDef p (aux_sym_9833.aux_sym_23 p (fun μ => nnrealDef_49 t lam e om i μ - nnrealDef_77 e om i μ))
            (aux_sym_9833.aux_sym_23 p nnrealDef_3) :=
        Finset.sum_congr rfl fun m _ => (integral_eq_of_nnreal_lem_8 hw (aux_sym_5014 m)).symm
      have aux_sym_6595 := AuxNs1532.aux_decl_171 (p := p) hw h
      have hR := log_finset_le_of_nnreal_lem (p := p) (n := n) (f := fun _ => AuxNs1532.aux_sym_7793 t)
        (g := fun i μ => nnrealDef_49 t lam e om i μ - nnrealDef_77 e om i μ) aux_sym_9449.le zero_le_one (fun _ μ _ => h_step_44126 μ) hb1
      have aux_sym_10106 := mul_le_mul_of_nonneg_left (h_step_1806 _ hR) (Nat.cast_nonneg k)
      have h7 : lam * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ)) =
          k * (t * (10 * M ^ 2 * ((N'.card : ℝ)⁻¹ + δ))) := by rw [h.aux_sym_2466]; ring
      rw [Finset.sum_const, hcard, nsmul_eq_mul, e1, e2, aux_sym_7858, aux_sym_755]
      linarith
    · refine aux_eq_lem_7671 fun v aux_sym_6589 => ?_
      have h_step_14446 := of_zmod_lem_117 hE (hF v aux_sym_6589)
      simp only [AuxNs5099.eq_of_zmod_lem_284]
      have hA : nnrealDef_11 t om n = tt • auxDef_8061 om n := by
        funext i μ
        simp only [nnrealDef_11, auxDef_8061, Pi.smul_apply, smul_eq_mul]
        split_ifs <;> simp [tt]
      show zmodPrimeNnrealDef_6 aux_sym_9860 n (nnrealDef_11 t om n) (L v) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_6095 t om) (L' v) =
        tt • (zmodPrimeNnrealDef_6 aux_sym_9860 n (auxDef_8061 om n) (L v) ⊞₂ zmodPrimeNnrealDef_6 aux_sym_9860 n om (L' v))
      rw [hA, show auxDef_6095 t om = tt • om from rfl, aux_lem_17964 aux_sym_9860 h_step_28783 tt (aux_lem_2441 h_step_14446),
        aux_lem_17964 aux_sym_9860 hom tt (aux_lem_25148 h_step_14446), aux_sym_7451]

end aux_sym_9833
