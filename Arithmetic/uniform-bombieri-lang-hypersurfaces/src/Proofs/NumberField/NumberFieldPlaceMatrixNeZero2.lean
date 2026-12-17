module
public import Proofs.NumberField.NumberFieldPlaceMatrixNeZero5

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs417.NumberFieldPlaceNs17
open Finset NumberField Height Module

theorem place_finset_ne_zero_of_number_field_lem {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (f : ι → F) :
    ∃ T : Finset (FinitePlace F), ∀ w ∉ T, ∀ i, f i ≠ 0 → w (f i) = 1 := by
  classical
  have hfin : (⋃ i ∈ {i | f i ≠ 0}, Function.mulSupport fun w : FinitePlace F => w (f i)).Finite :=
    Set.Finite.biUnion (Set.toFinite _) fun i hi => FinitePlace.hasFiniteMulSupport hi
  refine ⟨hfin.toFinset, fun w hw i hi => ?_⟩
  by_contra aux_sym_8036
  apply hw
  rw [Set.Finite.mem_toFinset]
  exact Set.mem_biUnion hi aux_sym_8036

theorem place_log_eq_lem {F : Type} [Field F] [NumberField F] {ι : Type} [Finite ι] (y : ι → F) (i0 : ι)
    (hy : y i0 = 1) (T : Finset (FinitePlace F)) (hT : ∀ w ∉ T, ∀ i, y i ≠ 0 → w (y i) = 1) :
    logHeight y = ∑ v : InfinitePlace F, (v.mult : ℝ) * Real.log (⨆ i, v (y i)) +
      ∑ w ∈ T, Real.log (⨆ i, w (y i)) := by
  have hy0 : y ≠ 0 := fun h0 => by
    have := congrFun h0 i0
    rw [hy, Pi.zero_apply] at this
    exact one_ne_zero this
  have hinf : ∀ v : InfinitePlace F, 1 ≤ ⨆ i, v (y i) := fun v =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hfin : ∀ w : FinitePlace F, 1 ≤ ⨆ i, w (y i) := fun w =>
    le_ciSup_of_le (Finite.bddAbove_range _) i0 (by rw [hy, map_one])
  have hout : ∀ w ∉ T, (⨆ i, w (y i)) = 1 := fun w hw =>
    le_antisymm (Real.iSup_le (fun i => by
      by_cases hi : y i = 0
      · rw [hi, map_zero]; exact zero_le_one
      · rw [hT w hw i hi]) zero_le_one) (hfin w)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    finprod_eq_prod_of_mulSupport_subset (s := T) _ (fun w hw => by
      by_contra h_step_41654
      exact hw (hout w h_step_41654))]
  have h1 : 0 < ∏ v : InfinitePlace F, (⨆ i, v (y i)) ^ v.mult :=
    Finset.prod_pos fun v _ => pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _
  have h2 : 0 < ∏ w ∈ T, ⨆ i, w (y i) := Finset.prod_pos fun w _ => lt_of_lt_of_le zero_lt_one (hfin w)
  rw [Real.log_mul h1.ne' h2.ne', Real.log_prod (fun v _ => (pow_pos (lt_of_lt_of_le zero_lt_one (hinf v)) _).ne'),
    Real.log_prod (fun w _ => (lt_of_lt_of_le zero_lt_one (hfin w)).ne')]
  simp only [Real.log_pow]

end aux_sym_5167.V.AuxNs417.NumberFieldPlaceNs17

namespace aux_sym_5167.V.AuxNs417
open Finset NumberField Height Module System AuxNs2565 NumberFieldPlaceNs17 NumberFieldPlaceNs21

theorem aux_lem_32365 : numberFieldPlaceFinrankDef_68 := by
  intro S lead hl
  refine ⟨Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3), ?_⟩
  intro F _ _ x v h hN
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  have hinf := fun w : InfinitePlace F => of_number_field_place_lem_14 S h hl hN w
  have hfin := fun w : FinitePlace F => of_number_field_place_lem_19 S h hl hN w
  choose a ha hab using hinf
  choose b hb hbu h_step_51704 using hfin
  refine ⟨a, b, ha, hb, ?_⟩
  obtain ⟨T1, aux_sym_9572⟩ := place_finset_ne_zero_of_number_field_lem x
  obtain ⟨aux_sym_1183, aux_sym_10464⟩ := place_finset_ne_zero_of_number_field_lem (S.aux_decl_650 v)
  obtain ⟨aux_sym_6445, aux_sym_9278⟩ := place_finset_ne_zero_of_number_field_lem (fun k : S.Frame => S.matrixDetDef_8 lead x v k)
  set T := T1 ∪ aux_sym_1183 ∪ aux_sym_6445 with hT
  have h_step_50869 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have h_step_49059 : ∀ w ∉ T, w ∉ aux_sym_1183 := fun w hw h2 => hw (by simp [hT, h2])
  have h_step_33771 : ∀ w ∉ T, w ∉ aux_sym_6445 := fun w hw h3 => hw (by simp [hT, h3])
  have aux_sym_8526 : S.aux_decl_650 v ⟨Sum.inl, rfl⟩ = 1 := by
    have aux_sym_6589 := h.2.2.1
    show (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [aux_sym_6589, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.aux_decl_650 v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.aux_decl_650 v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ := fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l))
    with hM'
  set aux_sym_10930 : InfinitePlace F → ℝ := fun w => Real.log (w (S.matrixDetDef_8 lead x v (a w))) with h_step_19878
  set h_step_222 : FinitePlace F → ℝ := fun w => Real.log (w (S.matrixDetDef_8 lead x v (b w))) with h_step_34225
  have hH : logHeight (S.aux_decl_650 v) = ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    place_log_eq_lem (S.aux_decl_650 v) ⟨Sum.inl, rfl⟩ aux_sym_8526 T fun w hw i hi => aux_sym_10464 w (h_step_49059 w hw) i hi
  have hB : ∀ s, numberFieldDef_113 S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    place_log_eq_lem (fun l : {l // S.β l = S.β (.inl s)} => x l) ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T
      fun w hw l hl' => aux_sym_9572 w (h_step_50869 w hw) l hl'
  have hF : aux_sym_5267 (S.matrixDetDef_8 lead x v) (S.aux_sym_8902 lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * aux_sym_10930 w + ∑ w ∈ T, h_step_222 w := by
    rw [aux_sym_5267]
    congr 1
    refine (finsum_congr (g := h_step_222) fun w => ?_).trans ?_
    · have hn : ¬ ∃ i, w (S.aux_sym_8902 lead x (b w) i) ≠ 1 := fun ⟨i, hi⟩ => hi (hbu w i)
      rw [if_neg hn, sub_zero, h_step_34225]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_step_41654
    apply hw
    simp only [h_step_34225]
    rw [aux_sym_9278 w (h_step_33771 w h_step_41654) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ aux_sym_10930 w + ∑ s, M s w + c0 := by
    intro w
    have h_step_15765 : 0 < w (S.matrixDetDef_8 lead x v (a w)) := w.1.pos (ha w).1
    have h_step_52482 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have h_step_5230 : 0 < ⨆ J, w (S.aux_decl_650 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [aux_sym_8526, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by positivity
    have aux_sym_8200 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => h_step_52482 s
    have hle : (⨆ J, w (S.aux_decl_650 v J)) ≤ (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixDetDef_8 lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have aux_sym_5417 := Real.log_le_log h_step_5230 hle
    rw [Real.log_mul hK.ne' (mul_pos aux_sym_8200 h_step_15765).ne', Real.log_mul aux_sym_8200.ne' h_step_15765.ne',
      Real.log_prod (fun s _ => (h_step_52482 s).ne'), ← mul_pow, Real.log_pow] at aux_sym_5417
    simp only [hP, h_step_19878, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ h_step_222 w + ∑ s, M' s w := by
    intro w
    have h_step_15765 : 0 < w (S.matrixDetDef_8 lead x v (b w)) := w.1.pos (hb w).1
    have h_step_52482 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)}) (by rw [hN.2 s, map_one]))
    have h_step_5230 : 0 < ⨆ J, w (S.aux_decl_650 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [aux_sym_8526, map_one]))
    have aux_sym_8200 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := Finset.prod_pos fun s _ => h_step_52482 s
    have hle : (⨆ J, w (S.aux_decl_650 v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixDetDef_8 lead x v (b w)) :=
      Real.iSup_le (h_step_51704 w) (by positivity)
    have aux_sym_5417 := Real.log_le_log h_step_5230 hle
    rw [Real.log_mul aux_sym_8200.ne' h_step_15765.ne', Real.log_prod (fun s _ => (h_step_52482 s).ne')] at aux_sym_5417
    simp only [hP', h_step_34225, hM']
    linarith
  have h_step_5457 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * aux_sym_10930 w +
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F, ((w.mult : ℝ) * aux_sym_10930 w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul, h_step_5457,
          mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, h_step_222 w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (h_step_222 w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have aux_sym_7858 : ∑ s, numberFieldDef_113 S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, aux_sym_7858]
  linarith

end aux_sym_5167.V.AuxNs417
