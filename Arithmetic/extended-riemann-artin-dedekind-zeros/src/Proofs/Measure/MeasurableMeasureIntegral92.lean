module
public import Proofs.Topology.ZmodFilterFinset
public import Proofs.Measure.MeasureZmodPrime69
public import Proofs.Measure.MeasureZmodPrimeLe47
public import Proofs.Measure.MeasureIntegralFilter7
public import Proofs.Measure.MeasurableMeasureIntegrable121
public import Proofs.Measure.MeasurableMeasureIntegralLe47
public import Proofs.Measure.MeasurableMeasureMatrix8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.Filter

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}

def zmodNnrealFinsetDef_6 {κ : ℕ} (aux_sym_5807 : ℝ≥0) (𝒥 : Set ℝ) (Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)) : W.M.F :=
  aux_sym_312 p (zmodFinsetDef_21 p) (fun x => aux_sym_4518 Finset.univ fun k : Fin κ =>
    zmodDef_159 S n ((aux_sym_5807 * (aux_decl_274 (zmodDef_246 p x)).toNNReal) • auxDef_280 r r (𝒥.indicator fun _ => (1 : ℝ≥0)))
      (fun ω => Z ω k) (aux_sym_115 (zmodDef_246 p x))) (AuxNs269.aux_sym_205 p (some 0))

theorem finset_le_of_measurable_zmod_lem (hW : aux_sym_9833.auxDef_5356) (hp : 7 ≤ p) (hrp : r < p) (hn : 1 ≤ n) (hrn : r ≤ n)
    {κ : ℕ} {Z : aux_sym_1797 → Fin κ → Fin (r + 1) → ZMod (p ^ n)} (aux_sym_5944 : AuxNs2909 Z)
    {ε : ℝ} (hε : 0 < ε) (hε' : ε ≤ 1 / 10) (h_step_42180 : 20 / ε < p) {aux_sym_5807 : ℝ≥0} (h_step_21305 : 1 ≤ aux_sym_5807)
    {𝒥 : Set ℝ} (h_step_6528 : MeasurableSet 𝒥) (hsub : Set.Ioc (ε * aux_sym_5807) (aux_sym_5807 : ℝ) ⊆ 𝒥) (h_step_41930 : 𝒥 ⊆ aux_decl_165 p)
    {sg : aux_decl_584 r} (hsg : auxDef_3059 n sg) (aux_sym_3145 : ∀ i j μ, sg i j μ = 0 ∨ sg i j μ = 1)
    (hhi : ∀ (i : Fin (r + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc ((aux_sym_5807 : ℝ) / 2) aux_sym_5807 → (i : ℕ) + j < r →
      1 ≤ sg i j μ)
    (hlo : ∀ (i : Fin (r + 1)) (j : ℕ) (μ : ℝ), μ ∈ Set.Ioc (ε * aux_sym_5807) ((aux_sym_5807 : ℝ) / 2) → j < r →
      1 ≤ sg i j μ)
    {x' : W.M.F} (hfix : aux_sym_34 Z x')
    (hx' : ∀ t : aux_decl_584 r, auxDef_3059 n t → (∀ i j μ, t i j μ ≤ 1) → ∀ u : AuxNs269,
      aux_sym_6129 (zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z) (aux_sym_4518 Finset.univ fun k : Fin κ => zmodDef_159 S n t (fun ω => Z ω k) u) -
               aux_sym_5807 * r * κ * aux_sym_8858 p n t ≤
        aux_sym_6129 x' (aux_sym_4518 Finset.univ fun k : Fin κ => zmodDef_159 S n t (fun ω => Z ω k) u)) :
    κ * (aux_sym_7106 r : ℝ) * aux_sym_5807 * (aux_sym_9676 - ε) ≤
      aux_sym_6129 x' (aux_sym_4518 Finset.univ fun k : Fin κ => zmodDef_159 S n sg (fun ω => Z ω k) (some 0)) := by
  classical
  have h_step_52673 : (1 : ℝ) ≤ aux_sym_5807 := by exact_mod_cast h_step_21305
  have h_step_54652 : (0 : ℝ) < aux_sym_5807 := by linarith
  obtain ⟨E, hmeas, hsum⟩ := AuxNs857.aux_lem_29367 hε h_step_54652
  let one : Fin 3 → ℤ := fun _ => 1
  let T : (Fin 3 → ℤ) → aux_decl_584 r := fun e =>
    if e = one then AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e) else AuxNs857.auxDef_8358 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e)
  have hH : ∀ U : Set ℝ, MeasurableSet U → auxDef_3059 n (AuxNs857.auxDef_13024 r U) := fun U hU i =>
    AuxNs857.aux_lem_710 (by omega) hU
  have hL : ∀ U : Set ℝ, MeasurableSet U → auxDef_3059 n (AuxNs857.auxDef_8358 r U) := fun U hU _ =>
    AuxNs857.aux_lem_710 hrn hU
  have h_step_43431 : ∀ e, auxDef_3059 n (T e) := by
    intro e
    by_cases he : e = one
    · have hT : T e = AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e) := if_pos he
      rw [hT]; exact hH _ (hmeas e)
    · have hT : T e = AuxNs857.auxDef_8358 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e) := if_neg he
      rw [hT]; exact hL _ (hmeas e)
  have h_step_44527 : ∀ e, (κ : ℝ) * (aux_sym_7106 r : ℝ) * aux_sym_5807 * (∫ μ in AuxNs857.aux_sym_2265 ε aux_sym_5807 e, aux_sym_235 (μ / aux_sym_5807) / μ) ≤
      aux_sym_6129 x' (AuxNs857.zmodFinsetDef_9 S n (T e) Z (some 0)) := by
    intro e
    have h_step_22516 : ∀ i j μ, AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e) i j μ ≤ 1 := fun i j μ =>
      AuxNs857.aux_le_lem_7582 _ _ j μ
    by_cases he : e = one
    · have hT : T e = AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e) := if_pos he
      rw [hT]
      have h_step_14298 : AuxNs857.aux_sym_2265 ε aux_sym_5807 e ⊆ Set.Ioc ((aux_sym_5807 : ℝ) / 2) aux_sym_5807 := by
        rw [he]; exact AuxNs857.aux_subset_lem_51 h_step_54652
      have h1 : (aux_sym_5807 : ℝ) * r * κ * aux_sym_8858 p n (AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e)) +
          κ * (aux_sym_7106 r : ℝ) * aux_sym_5807 * (∫ μ in AuxNs857.aux_sym_2265 ε aux_sym_5807 e, aux_sym_235 (μ / aux_sym_5807) / μ) ≤
          aux_sym_6129 (zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z) (AuxNs857.zmodFinsetDef_9 S n (AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e)) Z (some 0)) :=
        AuxNs857.integral_nnreal_le_of_measurable_lem_3 S hW hp hrp hn hrn aux_sym_5944 hε hε' h_step_42180 h_step_21305 h_step_6528 hsub h_step_41930 (hmeas e) h_step_14298
          (fun μ hμ => hμ.2.2)
      have h2 : aux_sym_6129 (zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z) (AuxNs857.zmodFinsetDef_9 S n (AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e)) Z (some 0)) -
          (aux_sym_5807 : ℝ) * r * κ * aux_sym_8858 p n (AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e)) ≤
          aux_sym_6129 x' (AuxNs857.zmodFinsetDef_9 S n (AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e)) Z (some 0)) :=
        hx' _ (hH _ (hmeas e)) h_step_22516 (some 0)
      linarith
    · have hT : T e = AuxNs857.auxDef_8358 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e) := if_neg he
      rw [hT]
      have h_step_5599 : AuxNs857.aux_sym_2265 ε aux_sym_5807 e ⊆ Set.Ioc (ε * aux_sym_5807) (2 / 5 * aux_sym_5807) := AuxNs857.aux_subset_lem_9 h_step_54652 he
      obtain ⟨t, ht⟩ := AuxNs857.integral_nnreal_le_of_measurable_lem S hW hp hrp hn hrn aux_sym_5944 hε hε' h_step_42180 h_step_21305 h_step_6528 hsub h_step_41930
        (hmeas e) h_step_5599 (fun μ hμ => hμ.2.1) (fun μ hμ => hμ.2.2)
      have h1 : (aux_sym_5807 : ℝ) * r * κ * aux_sym_8858 p n (AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e)) +
          κ * (aux_sym_7106 r : ℝ) * aux_sym_5807 * (∫ μ in AuxNs857.aux_sym_2265 ε aux_sym_5807 e, aux_sym_235 (μ / aux_sym_5807) / μ) ≤
          aux_sym_6129 (zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z) (AuxNs857.zmodFinsetDef_9 S n (AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e)) Z t) := ht
      have h2 : aux_sym_6129 (zmodNnrealFinsetDef_6 S aux_sym_5807 𝒥 Z) (AuxNs857.zmodFinsetDef_9 S n (AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e)) Z t) -
          (aux_sym_5807 : ℝ) * r * κ * aux_sym_8858 p n (AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e)) ≤
          aux_sym_6129 x' (AuxNs857.zmodFinsetDef_9 S n (AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e)) Z t) :=
        hx' _ (hH _ (hmeas e)) h_step_22516 t
      have hle : ∀ i j μ, AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e) i j μ ≤ aux_sym_9833.aux_sym_55 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e) j μ := by
        intro i j μ
        by_cases h1 : j < r - (i : ℕ)
        · have h2 : j < r := lt_of_lt_of_le h1 (Nat.sub_le _ _)
          simp [AuxNs857.auxDef_13024, aux_sym_9833.aux_sym_55, ite_apply, h1, h2]
        · simp [AuxNs857.auxDef_13024, aux_sym_9833.aux_sym_55, ite_apply, h1]
      have h3 : aux_sym_6129 x' (AuxNs857.zmodFinsetDef_9 S n (AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e)) Z t) ≤
          aux_sym_6129 x' (AuxNs857.zmodFinsetDef_9 S n (AuxNs857.auxDef_8358 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 e)) Z (some 0)) :=
        AuxNs857.le_of_zmod_nnreal_lem_3 S aux_sym_5944 (hH _ (hmeas e)) (AuxNs857.aux_lem_710 hrn (hmeas e)) hle t aux_sym_5944.1 hfix
      linarith
  have hab : ∀ i j, ∀ μ ∈ aux_decl_165 p, (∑ e ∈ E, T e) i j μ ≤ sg i j μ := by
    intro i j μ _
    simp only [Finset.sum_apply]
    have aux_sym_6647 : ∀ e, e ≠ ev (μ / aux_sym_5807) → T e i j μ = 0 := by
      intro e he
      have hm : μ ∉ AuxNs857.aux_sym_2265 ε aux_sym_5807 e := fun h => he h.2.1.symm
      dsimp only [T]
      split_ifs <;> simp [AuxNs857.auxDef_13024, AuxNs857.auxDef_8358, aux_sym_9833.aux_sym_55, ite_apply, Pi.zero_apply, Set.indicator_of_notMem hm]
    have h_step_12170 : T (ev (μ / aux_sym_5807)) i j μ ≤ sg i j μ := by
      by_cases hm : μ ∈ AuxNs857.aux_sym_2265 ε aux_sym_5807 (ev (μ / aux_sym_5807))
      · by_cases he : ev (μ / aux_sym_5807) = one
        · have hT : T (ev (μ / aux_sym_5807)) = AuxNs857.auxDef_13024 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 (ev (μ / aux_sym_5807))) := if_pos he
          rw [hT]
          have hs : AuxNs857.aux_sym_2265 ε aux_sym_5807 (ev (μ / aux_sym_5807)) ⊆ Set.Ioc ((aux_sym_5807 : ℝ) / 2) aux_sym_5807 := by
            rw [he]; exact AuxNs857.aux_subset_lem_51 h_step_54652
          have hμ := hs hm
          simp only [AuxNs857.auxDef_13024, aux_sym_9833.aux_sym_55, ite_apply, Pi.zero_apply]
          split_ifs with hj
          · simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact hhi i j μ hμ (by omega)
          · exact zero_le
        · have hT : T (ev (μ / aux_sym_5807)) = AuxNs857.auxDef_8358 r (AuxNs857.aux_sym_2265 ε aux_sym_5807 (ev (μ / aux_sym_5807))) := if_neg he
          rw [hT]
          have hs := AuxNs857.aux_subset_lem_9 (ε := ε) h_step_54652 he hm
          have hμ : μ ∈ Set.Ioc (ε * aux_sym_5807) ((aux_sym_5807 : ℝ) / 2) := ⟨hs.1, by linarith [hs.2]⟩
          simp only [AuxNs857.auxDef_8358, aux_sym_9833.aux_sym_55, ite_apply, Pi.zero_apply]
          split_ifs with hj
          · simp only [Set.indicator_of_mem hm, Pi.one_apply]
            exact hlo i j μ hμ hj
          · exact zero_le
      · dsimp only [T]
        split_ifs <;> simp [AuxNs857.auxDef_13024, AuxNs857.auxDef_8358, aux_sym_9833.aux_sym_55, ite_apply, Pi.zero_apply, Set.indicator_of_notMem hm]
    calc ∑ e ∈ E, T e i j μ ≤ ∑ e ∈ insert (ev (μ / aux_sym_5807)) E, T e i j μ :=
          Finset.sum_le_sum_of_subset (Finset.subset_insert _ _)
      _ = T (ev (μ / aux_sym_5807)) i j μ :=
          Finset.sum_eq_single_of_mem _ (Finset.mem_insert_self _ _) (fun e _ he => aux_sym_6647 e he)
      _ ≤ sg i j μ := h_step_12170
  have hsup := AuxNs857.sum_le_of_zmod_finset_lem_14 S aux_sym_5944 E (t := T) (fun e _ => h_step_43431 e) (some 0) x'
  have hmono := AuxNs857.le_of_zmod_lem_25 S aux_sym_5944 (AuxNs857.sum_mem_of_finset_lem_50 E (fun e _ => h_step_43431 e)) hsg hab aux_sym_5944.1 hfix
  have hI := integral_le_lem_46 hε
  have hc : (0 : ℝ) ≤ κ * (aux_sym_7106 r : ℝ) * aux_sym_5807 := by positivity
  have h_step_7784 : ∑ e ∈ E, (κ : ℝ) * (aux_sym_7106 r : ℝ) * aux_sym_5807 * (∫ μ in AuxNs857.aux_sym_2265 ε aux_sym_5807 e, aux_sym_235 (μ / aux_sym_5807) / μ) ≤
      ∑ e ∈ E, aux_sym_6129 x' (AuxNs857.zmodFinsetDef_9 S n (T e) Z (some 0)) := Finset.sum_le_sum fun e _ => h_step_44527 e
  rw [← Finset.mul_sum, hsum] at h_step_7784
  show _ ≤ aux_sym_6129 x' (AuxNs857.zmodFinsetDef_9 S n sg Z (some 0))
  calc (κ : ℝ) * (aux_sym_7106 r : ℝ) * aux_sym_5807 * (aux_sym_9676 - ε) ≤ κ * (aux_sym_7106 r : ℝ) * aux_sym_5807 * ∫ x in Set.Ioc ε 1, aux_sym_235 x / x :=
        mul_le_mul_of_nonneg_left hI hc
    _ ≤ _ := h_step_7784
    _ ≤ _ := hsup
    _ ≤ _ := hmono

end aux_sym_10207.Filter
