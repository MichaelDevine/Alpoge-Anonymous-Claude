module
public import Proofs.Measure.MeasureZmodFilterDefs3
public import Proofs.Measure.MeasureIntegralEventually2
public import Proofs.Measure.MeasureDistExpLe2
public import Proofs.Measure.MeasureFilterLogLe7
public import Proofs.Measure.MeasureZmodLog14

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs1162

open aux_sym_10207.Filter

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs829

theorem dist_le_of_list_lem {w : aux_sym_9833.AuxNs1686} {R δ : ℝ}
    (l : List w.A.M.F) (h : ∀ x ∈ l, ∃ u : w.A.M.F, aux_sym_740 u R ∧ dist u x ≤ δ) :
    ∃ u : w.A.M.F, aux_sym_740 u (l.length * R) ∧ dist u (l.foldr (· ⊞₂ ·) 0) ≤ l.length * δ := by
  induction l with
  | nil => exact ⟨0, by simpa using AuxNs6519.aux_lem_21286 (le_refl (0:ℝ)), by simp⟩
  | cons a t ih =>
    obtain ⟨u, hu, hd⟩ := h a (by simp)
    obtain ⟨u', hu', hd'⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨u ⊞₂ u', ?_, ?_⟩
    · have := hu.box hu'
      simp only [List.length_cons, Nat.cast_succ]
      convert this using 1; ring
    · simp only [List.foldr_cons, List.length_cons, Nat.cast_succ]
      calc dist (u ⊞₂ u') (a ⊞₂ t.foldr (· ⊞₂ ·) 0) ≤ dist u a + dist u' (t.foldr (· ⊞₂ ·) 0) := aux_sym_10020.dist_lem_19 _ _ _ _
        _ ≤ δ + t.length * δ := add_le_add hd hd'
        _ = (t.length + 1) * δ := by ring

theorem log_lem_22 {w : aux_sym_9833.AuxNs1686} {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : AuxNs269) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (c : ℝ≥0) {σ δ : ℝ} (hσ : 1 ≤ σ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1)
    (hH : ∀ X : aux_sym_1797 → Γ, AuxNs2909 X → ∀ i < m, H (fun o => auxDef_10052 v i (T (X o))) ≤ σ ^ 2) :
    AuxNs207.AuxNs5581 (AuxStruct302.smul c (auxDef_66 (w := w) m v T)) (c * (m * (20 * σ * (1 + Real.log (σ / δ))))) (c * (m * δ)) := by
  intro X hX
  have hl : ∀ x ∈ ((Finset.range m).toList.map fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X o))),
      ∃ u : w.A.M.F, aux_sym_740 u (20 * σ * (1 + Real.log (σ / δ))) ∧ dist u x ≤ δ := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have hi' : i < m := by simpa using hi
    obtain ⟨y, hy, h_step_33282, -⟩ := dist_log_le_lem_12 w.aux_sym_8186 (Z := fun o => auxDef_10052 v i (T (X o)))
      (Loc.comp hX.1 (fun x => auxDef_10052 v i (T x))) hσ hδ hδ₁ (hH X hX i hi')
    exact ⟨y, hy.range, h_step_33282⟩
  obtain ⟨u, hu, hd⟩ := dist_le_of_list_lem _ hl
  have hlen : (((Finset.range m).toList.map fun i => aux_sym_9505 w.A.toAuxStruct53 fun o => auxDef_10052 v i (T (X o))).length : ℝ) = m := by
    simp
  rw [hlen] at hu hd
  refine ⟨c • u, ?_, ?_⟩
  · simpa [mul_assoc] using hu.smul c
  · show dist (c • u) (c • finsetDef_102 v T X) ≤ _
    rw [aux_sym_10020.dist_eq_of_nnreal_lem]
    exact mul_le_mul_of_nonneg_left hd c.2

theorem log_of_nnreal_finset_lem {w : aux_sym_9833.AuxNs1686} {κ m N : ℕ} [NeZero N] {𝓔 : Finset (AuxStruct196 κ m → ℤ)}
    (hinj : Function.Injective (finsetDef_400 𝓔 N)) {aux_sym_2776 : ℝ} (h1 : 1 ≤ aux_sym_2776) (hR : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776)
    (v : AuxNs269) (c : ℝ≥0) {σ δ : ℝ} (hσ : 1 ≤ σ) (h_step_49230 : κ * (m + 1) * Real.log (3 * aux_sym_2776) ≤ σ ^ 2)
    (hδ : 0 < δ) (hδ₁ : δ ≤ 1) :
    AuxNs207.AuxNs5581 (AuxStruct302.smul c (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) (c * (m * (20 * σ * (1 + Real.log (σ / δ)))))
      (c * (m * δ)) :=
  log_lem_22 v _ c hσ hδ hδ₁ fun X hX i _ =>
    (aux_le_lem_9674 hX.1 (fun ω ω' h => by simp only [h])).trans
      ((MeasureFilterNs8.log_le_of_finset_lem_2 hinj h1 hR X hX).trans h_step_49230)

theorem of_log_nnreal_lem {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} (hc : 1 ≤ c)
    {ε Θ : ℝ} {r κ m N : ℕ} [NeZero N] {ϖ : ℝ≥0} {i₀ kl aux_sym_2565 : ℕ}
    (h_step_40194 : AuxNs6858 8 c sc g ε Θ r κ m N ϖ i₀ kl aux_sym_2565)
    {𝓔 : Finset (AuxStruct196 κ m → ℤ)} (hinj : Function.Injective (finsetDef_400 𝓔 N))
    {aux_sym_2776 : ℝ} (h_step_15686 : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ aux_sym_2776) (h_step_33487 : Real.log aux_sym_2776 ≤ Θ ^ 2)
    {R : ℕ} (hR1 : (ϖ : ℝ) * Θ ^ 8 ≤ R) (hϖ : 0 < (ϖ : ℝ))
    {sc' : AuxStruct286} (hT : sc'.T = sc.T) (v : AuxNs269) :
    AuxNs207.AuxNs5581 (AuxStruct302.smul (aux_sym_4323 v) (auxDef_66 (w := w) m v (finsetDef_400 𝓔 N))) (R / ϖ) (aux_sym_7357.aux_decl_302 sc' 2) := by
  have hΘ : (100 : ℝ) ≤ Θ := h_step_40194.aux_sym_1209
  have hm1 : 1 ≤ m := h_step_40194.fld_1701
  have h_step_16459 : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  have h_step_22233 : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast h_step_40194.fld_1062) h_step_40194.r_le
  have h_step_14765 : (κ : ℝ) ≤ Θ := h_step_40194.fld_2473
  have h_step_17854 : (100 : ℝ) ≤ sc'.T := sc'.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc'.T := by linarith
  have h_step_8625 : Real.log sc'.T ≤ Θ := by
    have hε0 : 0 < ε := h_step_40194.ε_pos
    have aux_sym_3785 : ε ≤ 1 / 10 := h_step_40194.aux_sym_4997
    have h_step_21241 : (1 : ℝ) ≤ 8 / ε := by rw [le_div_iff₀ hε0]; linarith
    have hp : (1 : ℝ) ≤ (8 / ε) ^ r := one_le_pow₀ h_step_21241
    have h_step_13241 : sc.T ≤ sc.T ^ c := le_self_pow₀ (by rw [← hT]; linarith) (by omega)
    have hN := h_step_40194.aux_sym_3267
    push_cast at hN
    have h_step_37502 : sc'.T ≤ (N : ℝ) := by
      rw [hT]
      have : sc.T ^ c ≤ (8 / ε) ^ r * sc.T ^ c := le_mul_of_one_le_left (by rw [← hT] at *; positivity) hp
      linarith
    exact (Real.log_le_log aux_sym_4786 h_step_37502).trans h_step_40194.log_fld_41
  set h_step_51032 : ℝ := max aux_sym_2776 1 with h_step_37462
  have h1 : 1 ≤ h_step_51032 := le_max_right _ _
  have hR' : ∀ x α, |(finsetDef_400 𝓔 N x α : ℝ)| ≤ h_step_51032 := fun x α => (h_step_15686 x α).trans (le_max_left _ _)
  have h_step_22923 : Real.log h_step_51032 ≤ Θ ^ 2 := by
    rcases le_total aux_sym_2776 1 with h | h
    · rw [h_step_37462, max_eq_right h, Real.log_one]; positivity
    · rw [h_step_37462, max_eq_left h]; exact h_step_33487
  set σ : ℝ := 2 * Θ ^ 2 with h_step_55035
  have hσ : 1 ≤ σ := by nlinarith
  have h_step_49230 : (κ : ℝ) * (m + 1) * Real.log (3 * h_step_51032) ≤ σ ^ 2 := by
    have h_step_27671 : Real.log (3 * h_step_51032) ≤ Θ ^ 2 + 2 := by
      rw [Real.log_mul (by norm_num) (by linarith)]
      have : Real.log 3 ≤ 3 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
      linarith
    have h_step_17229 : 0 ≤ Real.log (3 * h_step_51032) := Real.log_nonneg (by linarith)
    have e1 : (κ : ℝ) * (m + 1) ≤ Θ * (Θ + 1) := mul_le_mul h_step_14765 (by linarith) (by positivity) (by positivity)
    have e2 : (κ : ℝ) * (m + 1) * Real.log (3 * h_step_51032) ≤ Θ * (Θ + 1) * (Θ ^ 2 + 2) :=
      mul_le_mul e1 h_step_27671 h_step_17229 (by positivity)
    have f1 : Θ * (Θ + 1) ≤ 2 * Θ ^ 2 := by nlinarith
    have f2 : Θ ^ 2 + 2 ≤ 2 * Θ ^ 2 := by nlinarith
    have aux_sym_7858 : Θ * (Θ + 1) * (Θ ^ 2 + 2) ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul f1 f2 (by positivity) (by positivity)
    have aux_sym_755 : (2 * Θ ^ 2) * (2 * Θ ^ 2) = σ ^ 2 := by rw [h_step_55035]; ring
    linarith
  have he0 : 0 < aux_sym_7357.aux_decl_302 sc' 2 := by unfold aux_sym_7357.aux_decl_302; positivity
  have he1 : aux_sym_7357.aux_decl_302 sc' 2 ≤ 1 := by
    unfold aux_sym_7357.aux_decl_302
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
  have h_step_27029 : Real.log (aux_sym_7357.aux_decl_302 sc' 2) = -((1 / 3 : ℝ) ^ 2) * Real.log sc'.T := by
    unfold aux_sym_7357.aux_decl_302; rw [Real.log_rpow aux_sym_4786]
  set δ : ℝ := aux_sym_7357.aux_decl_302 sc' 2 / (4 * m) with h_step_52427
  have hδ : 0 < δ := by positivity
  have hδ₁ : δ ≤ 1 := by
    rw [h_step_52427, div_le_one (by positivity)]; nlinarith
  have h := log_of_nnreal_finset_lem (w := w) hinj h1 hR' v (aux_sym_4323 v) hσ h_step_49230 hδ hδ₁
  have h_step_19795 : ((aux_sym_4323 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [aux_sym_4323]
  have h_step_55678 : (0 : ℝ) ≤ ((aux_sym_4323 v : ℝ≥0) : ℝ) := (aux_sym_4323 v).2
  have hL : Real.log (σ / δ) = Real.log σ + Real.log (4 * m) + (1 / 9) * Real.log sc'.T := by
    have : σ / δ = σ * (4 * m) / aux_sym_7357.aux_decl_302 sc' 2 := by rw [h_step_52427]; field_simp
    rw [this, Real.log_div (by positivity) he0.ne', Real.log_mul (by positivity) (by positivity), h_step_27029]
    ring
  have h_step_20021 : Real.log σ ≤ σ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_step_2231 : Real.log (4 * m) ≤ 4 * m - 1 := Real.log_le_sub_one_of_pos (by positivity)
  have h_step_8590 : 0 ≤ Real.log σ := Real.log_nonneg hσ
  have h_step_40054 : 0 ≤ Real.log (4 * (m : ℝ)) := Real.log_nonneg (by linarith)
  have h_step_37385 : 0 ≤ Real.log sc'.T := Real.log_nonneg (by linarith)
  have h_step_37854 : 0 ≤ 1 + Real.log (σ / δ) := by rw [hL]; positivity
  have hA : 1 + Real.log (σ / δ) ≤ 3 * Θ ^ 2 := by
    rw [hL]; rw [h_step_55035] at h_step_20021; nlinarith
  have hrange : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ (R : ℝ) / ϖ := by
    have aux_sym_5336 : 20 * σ * (1 + Real.log (σ / δ)) ≤ 20 * σ * (3 * Θ ^ 2) :=
      mul_le_mul_of_nonneg_left hA (by positivity)
    have aux_sym_5555 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ))) ≤ Θ * (20 * σ * (3 * Θ ^ 2)) :=
      mul_le_mul h_step_22233 aux_sym_5336 (by positivity) (by positivity)
    have aux_sym_3657 : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * (20 * σ * (1 + Real.log (σ / δ)))) ≤ 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) :=
      mul_le_mul h_step_19795 aux_sym_5555 (by positivity) (by norm_num)
    have aux_sym_9236 : 4 * (Θ * (20 * σ * (3 * Θ ^ 2))) = 480 * Θ ^ 5 := by rw [h_step_55035]; ring
    have aux_sym_4183 : 480 * Θ ^ 5 ≤ Θ ^ 8 := by
      have : (480 : ℝ) ≤ Θ ^ 3 := by nlinarith [pow_le_pow_left₀ (by norm_num) hΘ 3]
      have h5 : (0 : ℝ) ≤ Θ ^ 5 := by positivity
      calc 480 * Θ ^ 5 ≤ Θ ^ 3 * Θ ^ 5 := mul_le_mul_of_nonneg_right this h5
        _ = Θ ^ 8 := by ring
    have aux_sym_7150 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by rw [le_div_iff₀ hϖ]; linarith
    linarith
  have h_step_1806 : ((aux_sym_4323 v : ℝ≥0) : ℝ) * (m * δ) ≤ aux_sym_7357.aux_decl_302 sc' 2 := by
    have : (m : ℝ) * δ = aux_sym_7357.aux_decl_302 sc' 2 / 4 := by rw [h_step_52427]; field_simp
    rw [this]; nlinarith
  intro X hX
  obtain ⟨u, hu, hd⟩ := h X hX
  exact ⟨u, aux_sym_740.mono hu hrange, hd.trans h_step_1806⟩

end aux_sym_10207.AuxNs1162
