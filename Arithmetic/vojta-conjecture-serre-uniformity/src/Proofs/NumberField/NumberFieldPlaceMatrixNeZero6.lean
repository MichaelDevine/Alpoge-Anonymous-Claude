module
public import Proofs.NumberField.NumberFieldPlaceMvpoly12
public import Proofs.NumberField.NumberFieldPlaceMatrixNeZero2

@[expose] public section

noncomputable section
namespace aux_sym_5167.V.AuxNs391
open Finset NumberField Height Module aux_sym_5167.V.aux_sym_7037 aux_sym_5167.V.aux_sym_7037.aux_sym_8946 aux_sym_5167.V.AuxNs417 AuxNs2565 System
  NumberFieldPlaceNs17 NumberFieldPlaceNs21

private theorem place_finrank_ne_zero_of_number_field_lem_2 (S : System) (lead : S.B → S.σ) (hl : S.auxDef_12805 lead)
    (F : Type) [Field F] [NumberField F] (x : S.σ ⊕ S.ν → F) (v : S.σ → S.σ ⊕ S.ν → F)
    (h : S.AuxNs327 x v) (hN : S.auxDef_3065 lead x) :
    ∃ (a : InfinitePlace F → S.Frame) (b : FinitePlace F → S.Frame),
      (∀ w, S.matrixDetDef_8 lead x v (a w) ≠ 0) ∧ (∀ w, S.matrixDetDef_8 lead x v (b w) ≠ 0) ∧
      logHeight (S.aux_decl_650 v) ≤ aux_sym_5267 (S.matrixDetDef_8 lead x v) (S.aux_sym_8902 lead x) a b +
        ∑ s, numberFieldDef_113 S.β x (S.β (.inl s)) +
        Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) * finrank ℚ F := by
  classical
  set c0 : ℝ := Fintype.card S.σ * Real.log (((Fintype.card S.σ : ℝ) + 1) * 3) with hc0
  choose a ha hab using fun w : InfinitePlace F => of_number_field_place_lem_14 S h hl hN w
  choose b hb hbu h_step_51704 using fun w : FinitePlace F => of_number_field_place_lem_19 S h hl hN w
  refine ⟨a, b, fun w => (ha w).1, fun w => (hb w).1, ?_⟩
  obtain ⟨T1, aux_sym_9572⟩ := place_finset_ne_zero_of_number_field_lem x
  obtain ⟨aux_sym_1183, aux_sym_10464⟩ := place_finset_ne_zero_of_number_field_lem (S.aux_decl_650 v)
  obtain ⟨aux_sym_6445, aux_sym_9278⟩ := place_finset_ne_zero_of_number_field_lem (fun k : S.Frame => S.matrixDetDef_8 lead x v k)
  set T := T1 ∪ aux_sym_1183 ∪ aux_sym_6445 with hT
  have h_step_50869 : ∀ w ∉ T, w ∉ T1 := fun w hw h1 => hw (by simp [hT, h1])
  have h_step_49059 : ∀ w ∉ T, w ∉ aux_sym_1183 := fun w hw h2 => hw (by simp [hT, h2])
  have h_step_33771 : ∀ w ∉ T, w ∉ aux_sym_6445 := fun w hw h3 => hw (by simp [hT, h3])
  have aux_sym_8526 : S.aux_decl_650 v ⟨Sum.inl, rfl⟩ = 1 := by
    change (Matrix.of fun s t => v s (Sum.inl t)).det = 1
    convert Matrix.det_one (n := S.σ) (R := F)
    ext s t
    simp [h.2.2.1, Matrix.one_apply]
  set P : InfinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.aux_decl_650 v J)) with hP
  set P' : FinitePlace F → ℝ := fun w => Real.log (⨆ J, w (S.aux_decl_650 v J)) with hP'
  set M : S.σ → InfinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM
  set M' : S.σ → FinitePlace F → ℝ :=
    fun s w => Real.log (⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) with hM'
  set aux_sym_10930 : InfinitePlace F → ℝ := fun w => Real.log (w (S.matrixDetDef_8 lead x v (a w))) with h_step_19878
  set h_step_222 : FinitePlace F → ℝ := fun w => Real.log (w (S.matrixDetDef_8 lead x v (b w))) with h_step_34225
  have hH : logHeight (S.aux_decl_650 v) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * P w + ∑ w ∈ T, P' w :=
    place_log_eq_lem (S.aux_decl_650 v) ⟨Sum.inl, rfl⟩ aux_sym_8526 T fun w hw i hi => aux_sym_10464 w (h_step_49059 w hw) i hi
  have hB : ∀ s, numberFieldDef_113 S.β x (S.β (.inl s)) =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ w ∈ T, M' s w := fun s =>
    place_log_eq_lem (fun l : {l // S.β l = S.β (.inl s)} => x l)
      ⟨.inl (lead (S.β (.inl s))), hl s⟩ (hN.2 s) T fun w hw l hl' => aux_sym_9572 w (h_step_50869 w hw) l hl'
  have hF : aux_sym_5267 (S.matrixDetDef_8 lead x v) (S.aux_sym_8902 lead x) a b =
      ∑ w : InfinitePlace F, (w.mult : ℝ) * aux_sym_10930 w + ∑ w ∈ T, h_step_222 w := by
    rw [aux_sym_5267]
    congr 1
    refine (finsum_congr (g := h_step_222) fun w => ?_).trans ?_
    · have hn : ¬ ∃ i, w (S.aux_sym_8902 lead x (b w) i) ≠ 1 := fun ⟨i, hi⟩ => hi (hbu w i)
      simp only [hn, ↓reduceIte, sub_zero, h_step_34225]
    apply finsum_eq_sum_of_support_subset
    intro w hw
    by_contra h_step_41654
    apply hw
    dsimp only
    rw [aux_sym_9278 w (h_step_33771 w h_step_41654) (b w) (hb w).1, Real.log_one]
  have hvb : ∀ w : InfinitePlace F, P w ≤ aux_sym_10930 w + ∑ s, M s w + c0 := by
    intro w
    have h_step_15765 : 0 < w (S.matrixDetDef_8 lead x v (a w)) := w.1.pos (ha w).1
    have h_step_49038 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have h_step_5868 : 0 < ⨆ J, w (S.aux_decl_650 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [aux_sym_8526, map_one]))
    have hK : 0 < ((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ := by
      positivity
    have aux_sym_8200 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => h_step_49038 s
    have hle : (⨆ J, w (S.aux_decl_650 v J)) ≤
        (((Fintype.card S.σ : ℝ) + 1) ^ Fintype.card S.σ * 3 ^ Fintype.card S.σ) *
        ((∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixDetDef_8 lead x v (a w))) :=
      Real.iSup_le (hab w) (by positivity)
    have aux_sym_5417 := Real.log_le_log h_step_5868 hle
    rw [Real.log_mul hK.ne' (mul_pos aux_sym_8200 h_step_15765).ne', Real.log_mul aux_sym_8200.ne' h_step_15765.ne',
      Real.log_prod (fun s _ => (h_step_49038 s).ne'), ← mul_pow, Real.log_pow] at aux_sym_5417
    simp only [hP, h_step_19878, hM, hc0]
    linarith
  have hwb : ∀ w : FinitePlace F, P' w ≤ h_step_222 w + ∑ s, M' s w := by
    intro w
    have h_step_15765 : 0 < w (S.matrixDetDef_8 lead x v (b w)) := w.1.pos (hb w).1
    have h_step_49038 : ∀ s, 0 < ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) := fun s =>
      lt_of_lt_of_le zero_lt_one (le_ciSup_of_le (Finite.bddAbove_range _)
        (⟨.inl (lead (S.β (.inl s))), hl s⟩ : {l // S.β l = S.β (.inl s)})
        (by rw [hN.2 s, map_one]))
    have h_step_5868 : 0 < ⨆ J, w (S.aux_decl_650 v J) := lt_of_lt_of_le zero_lt_one
      (le_ciSup_of_le (Finite.bddAbove_range _) ⟨Sum.inl, rfl⟩ (by rw [aux_sym_8526, map_one]))
    have aux_sym_8200 : 0 < ∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l) :=
      Finset.prod_pos fun s _ => h_step_49038 s
    have hle : (⨆ J, w (S.aux_decl_650 v J)) ≤
        (∏ s, ⨆ l : {l // S.β l = S.β (.inl s)}, w (x l)) * w (S.matrixDetDef_8 lead x v (b w)) :=
      Real.iSup_le (h_step_51704 w) (by positivity)
    have aux_sym_5417 := Real.log_le_log h_step_5868 hle
    rw [Real.log_mul aux_sym_8200.ne' h_step_15765.ne', Real.log_prod (fun s _ => (h_step_49038 s).ne')] at aux_sym_5417
    simp only [hP', h_step_34225, hM']
    linarith
  have h_step_5457 : ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have e1 : ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * aux_sym_10930 w +
        ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + c0 * finrank ℚ F := by
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * P w ≤
          ∑ w : InfinitePlace F,
            ((w.mult : ℝ) * aux_sym_10930 w + ∑ s, (w.mult : ℝ) * M s w + (w.mult : ℝ) * c0) :=
        Finset.sum_le_sum fun w _ => by
          rw [← Finset.mul_sum, ← mul_add, ← mul_add]
          exact mul_le_mul_of_nonneg_left (hvb w) (Nat.cast_nonneg _)
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.sum_mul,
          h_step_5457, mul_comm (finrank ℚ F : ℝ)]
  have e2 : ∑ w ∈ T, P' w ≤ ∑ w ∈ T, h_step_222 w + ∑ s, ∑ w ∈ T, M' s w := by
    calc ∑ w ∈ T, P' w ≤ ∑ w ∈ T, (h_step_222 w + ∑ s, M' s w) := Finset.sum_le_sum fun w _ => hwb w
      _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_comm]
  have aux_sym_7858 : ∑ s, numberFieldDef_113 S.β x (S.β (.inl s)) =
      ∑ s, ∑ w : InfinitePlace F, (w.mult : ℝ) * M s w + ∑ s, ∑ w ∈ T, M' s w := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hB s
  rw [hH, hF, aux_sym_7858]
  linarith

private theorem log_card_le_lem_115 {a : ℕ} {G G' : ℕ → ℕ} (hS : AuxNs57 a G G')
    (σ ν : Type) [Fintype σ] [Fintype ν] :
    Fintype.card σ * Real.log (((Fintype.card σ : ℝ) + 1) * 3) ≤
      G' (Fintype.card (σ ⊕ ν)) := by
  set n := Fintype.card σ
  set m := Fintype.card (σ ⊕ ν)
  have hnm : n ≤ m := by simp [n, m, Fintype.card_sum]
  have he : 3 ≤ (a + 10) ^ 2 :=
    (by norm_num : 3 ≤ 10 ^ 2).trans (Nat.pow_le_pow_left (by omega) 2)
  have aux_sym_8526 : ∀ b, b ≤ G b := fun b =>
    ((show b ≤ a + b + 2 by omega).trans (Nat.le_self_pow (by positivity) _)).trans (hS.1.2 b)
  have hG : G m ≤ G' m := by
    have h_step_256 : G^[9] m = G^[8] (G m) := Function.iterate_succ_apply G 8 m
    exact (Function.id_le_iterate_of_id_le aux_sym_8526 8 (G m)).trans (h_step_256 ▸ hS.2 m)
  have aux_sym_5406 : n * ((n + 1) * 3) ≤ aux_sym_6031 a m := by
    have hn' : n * ((n + 1) * 3) ≤ m * ((m + 1) * 3) := Nat.mul_le_mul hnm (by omega)
    have h4 : m * ((m + 1) * 3) ≤ (m + 2) ^ 3 := by
      rw [pow_succ, pow_two]
      nlinarith
    have h5 : (m + 2) ^ 3 ≤ (a + m + 2) ^ 3 := Nat.pow_le_pow_left (by omega) 3
    have aux_sym_10106 : (a + m + 2) ^ 3 ≤ (a + m + 2) ^ (a + 10) ^ 2 := Nat.pow_le_pow_right (by omega) he
    exact hn'.trans (h4.trans (h5.trans aux_sym_10106))
  have aux_sym_5417 : Real.log (((n : ℝ) + 1) * 3) ≤ ((n : ℝ) + 1) * 3 := Real.log_le_self (by positivity)
  calc (n : ℝ) * Real.log (((n : ℝ) + 1) * 3) ≤ n * (((n : ℝ) + 1) * 3) :=
        mul_le_mul_of_nonneg_left aux_sym_5417 (Nat.cast_nonneg _)
    _ ≤ G' m := by exact_mod_cast (aux_sym_5406.trans (hS.1.2 m)).trans hG

theorem aux_lem_24110 : AuxNs3273 numberFieldPlaceFinrankDef_6 := by
  intro a G G' hS S lead hl F _ _ x v h hN
  obtain ⟨a, b, ha, hb, hle⟩ := place_finrank_ne_zero_of_number_field_lem_2 S lead hl F x v h hN
  refine ⟨a, b, ha, hb, hle.trans ?_⟩
  gcongr
  exact log_card_le_lem_115 hS S.σ S.ν

end aux_sym_5167.V.AuxNs391
