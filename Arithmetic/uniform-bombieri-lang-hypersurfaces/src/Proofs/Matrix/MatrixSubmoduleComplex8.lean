import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open Filter Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22)

private lemma aux_lem_23556 {X : Type} [TopologicalSpace X] {n : ℕ} {U : aux_sym_2191 X n} {φ : X → ℝ}
    (h : U.AuxNs179 φ) : U.AuxNs627 φ := by
  obtain ⟨B, B', hB, hB', rfl⟩ := h
  exact Submodule.sub_mem _ (Submodule.subset_span hB) (Submodule.subset_span hB')

private lemma aux_le_lem_4046 (n μ : ℕ) (hμ : 0 < μ) :
    1 ≤ ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ∧
      ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) ≤ (1 + n / μ) ^ (n + 1) := by
  have hd : ((n + 1).factorial : ℝ) * ((μ + n).choose (n + 1) : ℝ) = ((μ + n).descFactorial (n + 1) : ℝ) := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose _ _).symm
  have aux_sym_8976 : (μ : ℝ) ^ (n + 1) ≤ ((μ + n).descFactorial (n + 1) : ℝ) := by
    have h := Nat.pow_sub_le_descFactorial (μ + n) (n + 1)
    rw [show μ + n + 1 - (n + 1) = μ by omega] at h
    exact_mod_cast h
  have h_step_30432 : ((μ + n).descFactorial (n + 1) : ℝ) ≤ ((μ : ℝ) + n) ^ (n + 1) := by
    exact_mod_cast Nat.descFactorial_le_pow _ _
  have hμ' : (0 : ℝ) < μ := by exact_mod_cast hμ
  have hpos : (0 : ℝ) < (μ : ℝ) ^ (n + 1) := by positivity
  rw [← mul_div_assoc, hd]
  constructor
  · rw [le_div_iff₀ hpos]
    linarith
  · rw [div_le_iff₀ hpos, ← mul_pow]
    convert h_step_30432 using 2
    field_simp

private lemma tendsto_nhds_lem_66 (n : ℕ) :
    Tendsto (fun μ : ℕ => ((n + 1).factorial : ℝ) * (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1))) atTop
      (𝓝 1) := by
  have aux_sym_10764 : Tendsto (fun μ : ℕ => (1 + (n : ℝ) / μ) ^ (n + 1)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_div_atTop_nhds_zero_nat (n : ℝ)).const_add 1).pow (n + 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds aux_sym_10764 ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (aux_le_lem_4046 n μ hμ).1
  · filter_upwards [eventually_gt_atTop 0] with μ hμ
    exact (aux_le_lem_4046 n μ hμ).2

private lemma tendsto_nhds_lem_48 (h_step_14588 : sumDef_152) (h_step_36678 : continuousDef_21) {X : Type} [TopologicalSpace X]
    {n d : ℕ} (U : aux_sym_2191 X (n + 1)) (y : X → AuxStruct22 (d + 2)) (L : X → ℝ) (hU : U.auxDef_10289) (hy : U.continuousDef_25 y)
    (hL : U.AuxNs179 L) :
    Tendsto (fun t : ℝ => U.aux_sym_10069 (L - (1 / 2 - t) • aux_sym_18 y)) (𝓝 0) (𝓝 (U.aux_sym_10069 (L - (1 / 2 : ℝ) • aux_sym_18 y))) := by
  have hψ : U.AuxNs627 (aux_sym_18 y) := Submodule.subset_span (h_step_36678 (n + 1) d X U y hU.1 hy).1
  have h_step_44441 : U.AuxNs627 L := aux_lem_23556 hL
  have hB : ∀ k, U.AuxNs627 ((![L, aux_sym_18 y] : Fin 2 → X → ℝ) k) := by
    intro k
    fin_cases k
    exacts [h_step_44441, hψ]
  have hlip := (h_step_14588 n X (Fin 2) U ![L, aux_sym_18 y] hU hB).1
  have h_step_36023 : Continuous fun t : ℝ => (![1, t - 1 / 2] : Fin 2 → ℝ) := by
    refine continuous_pi fun k => ?_
    fin_cases k <;> simp <;> fun_prop
  have key : (fun t : ℝ => U.aux_sym_10069 (L - (1 / 2 - t) • aux_sym_18 y)) =
      (fun x : Fin 2 → ℝ => U.aux_sym_10069 (∑ k, x k • (![L, aux_sym_18 y] : Fin 2 → X → ℝ) k)) ∘ fun t => ![1, t - 1 / 2] := by
    funext t
    simp only [Function.comp, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul]
    congr 1
    funext x
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have h := (hlip.continuous.comp h_step_36023).tendsto 0
  rw [← key] at h
  simpa using h

private lemma aux_sym_2191.Indep.pull {X X' ι : Type} [TopologicalSpace X] [TopologicalSpace X'] {n e : ℕ}
    {U : aux_sym_2191 X n} {π : X' → X} (hπ : U.AuxNs151 π e) (he : 0 < e) {f : ι → X → ℂ} {h : X → ℂ}
    (hf : U.Indep f h) : (U.pull π).Indep (fun i z => f i (π z)) (fun z => h (π z)) := by
  intro Q hQ
  obtain ⟨x, hx, hhx, hQx⟩ := hf Q hQ
  have aux_sym_8036 : (π ⁻¹' {x}).Nonempty := by
    by_contra hcon
    have hcard := hπ.2 x hx
    rw [Set.not_nonempty_iff_eq_empty.1 hcon, Set.encard_empty] at hcard
    exact he.ne' (by exact_mod_cast hcard.symm)
  obtain ⟨z, hz⟩ := aux_sym_8036
  rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
  refine ⟨z, ?_, ?_, ?_⟩
  · show π z ∈ U.Ω
    rw [hz]
    exact hx
  · show h (π z) ≠ 0
    rw [hz]
    exact hhx
  · simpa only [hz] using hQx

private lemma AuxNs1525.pull (hcover : AuxNs6112) {X X' : Type} [TopologicalSpace X] [TopologicalSpace X']
    {n d e m : ℕ} {U : aux_sym_2191 X n} {π : X' → X} (hU : U.mvpolyEvalDef_9) (hπ : U.AuxNs151 π e) {y : X → AuxStruct22 d}
    (hy : AuxNs1525 U y m) : AuxNs1525 (U.pull π) (y ∘ π) m := by
  intro i j hij
  obtain ⟨r, hr, hrx⟩ := hy i j hij
  exact ⟨r ∘ π, (hcover n X X' U π e hU hπ).2.2.2.1 r hr, fun z hz => hrx (π z) hz⟩

theorem aux_lem_10715 : auxDef_12851 := by
  intro aux_sym_8186 aux_sym_8097 _ aux_sym_9720 aux_sym_4093 aux_sym_1577 aux_sym_3993 aux_sym_2378 n d m₀ X ι _ _ U y b L h_step_18435 hopen h_step_36678 hind hint η hη
  obtain ⟨E, hE⟩ := aux_sym_8097 d
  have h_step_25382 : ∀ᶠ μ : ℕ in atTop, 0 < μ ∧ ∀ i, ((n + 1).factorial : ℝ) *
      (((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)) * U.aux_sym_10069 (L i - (1 / 2 : ℝ) • aux_sym_18 y) <
        U.aux_sym_10069 (L i - (1 / 2 : ℝ) • aux_sym_18 y) + η / 3 := by
    refine (eventually_gt_atTop 0).and (eventually_all.2 fun i => ?_)
    have h := (tendsto_nhds_lem_66 n).mul_const (U.aux_sym_10069 (L i - (1 / 2 : ℝ) • aux_sym_18 y))
    rw [one_mul] at h
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨μ, hμ, h_step_48129⟩ := h_step_25382.exists
  set K : ℝ := ((μ + n).choose (n + 1) : ℝ) / (μ : ℝ) ^ (n + 1)
  have hK1 : 1 ≤ ((n + 1).factorial : ℝ) * K := (aux_le_lem_4046 n μ hμ).1
  have hK0 : K ≠ 0 := by
    rintro h0
    rw [h0, mul_zero] at hK1
    linarith
  obtain ⟨δ, hδ, h_step_42362⟩ : ∃ δ > (0 : ℝ), ((n + 1).factorial : ℝ) * K * δ = η / 3 :=
    ⟨η / (3 * (((n + 1).factorial : ℝ) * K)), div_pos hη (by linarith), by field_simp⟩
  have h_step_51600 : ∀ᶠ m : ℕ in atTop, m₀ < m ∧ ∀ i, U.aux_sym_10069 (L i - (1 / 2 - ((μ : ℝ) + 1) / m) • aux_sym_18 y) <
      U.aux_sym_10069 (L i - (1 / 2 : ℝ) • aux_sym_18 y) + δ := by
    refine (eventually_gt_atTop m₀).and (eventually_all.2 fun i => ?_)
    have h := (tendsto_nhds_lem_48 aux_sym_4093 aux_sym_1577 U y (L i) h_step_18435 h_step_36678 (hint i)).comp
      (tendsto_const_div_atTop_nhds_zero_nat ((μ : ℝ) + 1))
    exact h.eventually (gt_mem_nhds (by linarith))
  obtain ⟨m, hm₀, h_step_25696⟩ := h_step_51600.exists
  have hm : 0 < m := by omega
  obtain ⟨X₁, inst₁, π₁, e₁, he₁, h_step_19431, h_step_55751, h_step_33447, h_step_16390, h_step_3495⟩ := aux_sym_3993 (n + 1) d m X U y h_step_18435 hopen h_step_36678 hm
  obtain ⟨hψ, -, -, -, -, aux_sym_3375⟩ := aux_sym_1577 (n + 1) d X U y h_step_18435.1 h_step_36678
  obtain ⟨h_step_44348, h_step_14217⟩ := aux_sym_3375 X₁ π₁ e₁ h_step_19431 h_step_55751
  obtain ⟨-, -, -, -, h_step_12698, -, -, -, -, hcomp⟩ := aux_sym_8186.cover (n + 1) X X₁ U π₁ e₁ h_step_18435.1 h_step_19431
  have h_step_33606 : (U.pull π₁).Indep (fun k x => (y ∘ π₁) x (b k)) 1 := aux_sym_2191.Indep.pull h_step_19431 he₁ hind
  have h_step_18085 : ∀ i, (U.pull π₁).AuxNs179 (L i ∘ π₁) := by
    intro i
    obtain ⟨B, B', hB, hB', h⟩ := hint i
    exact ⟨B ∘ π₁, B' ∘ π₁, h_step_12698 B hB, h_step_12698 B' hB', by rw [h]; rfl⟩
  set η' : ℝ := η / (3 * (n + 1).factorial) with h_step_30430
  have aux_sym_600 : 0 < η' := by positivity
  obtain ⟨j, hj⟩ := (eventually_all.2 fun i => aux_sym_2378 n d μ m E X₁ (U.pull π₁) (y ∘ π₁) b (L i ∘ π₁) hE h_step_33447
    h_step_44348 h_step_33606 (h_step_18085 i) hμ hm h_step_3495 η' aux_sym_600).exists
  obtain ⟨-, -, -, -, h_step_48404, -⟩ := aux_sym_1577 (n + 1) d X₁ (U.pull π₁) (y ∘ π₁) h_step_33447.1 h_step_44348
  have h_step_37205 := (h_step_48404 (E j)).2
  refine ⟨(E j).Over (y ∘ π₁), inferInstance, π₁ ∘ (E j).proj (y ∘ π₁), (E j).deg * e₁, m,
    Nat.mul_pos (E j).deg_pos he₁, hm₀, hcomp _ _ _ h_step_37205, h_step_14217 (E j) h_step_16390,
    AuxNs1525.pull aux_sym_8186.cover h_step_33447.1 h_step_37205 h_step_3495, fun i => ?_⟩
  set c : ℝ := 1 / 2 - ((μ : ℝ) + 1) / m
  have h_step_6903 : U.AuxNs627 (L i - c • aux_sym_18 y) :=
    Submodule.sub_mem _ (aux_lem_23556 (hint i)) (Submodule.smul_mem _ c (Submodule.subset_span hψ))
  have hcover : (U.pull π₁).aux_sym_10069 (L i ∘ π₁ - c • aux_sym_18 (y ∘ π₁)) ≤ e₁ * U.aux_sym_10069 (L i - c • aux_sym_18 y) :=
    aux_sym_9720 n X X₁ U π₁ e₁ (L i - c • aux_sym_18 y) h_step_18435 h_step_19431 h_step_6903
  have h1 : (dim ((U.pull (π₁ ∘ (E j).proj (y ∘ π₁))).aux_decl_379 (L i ∘ (π₁ ∘ (E j).proj (y ∘ π₁)))) : ℝ) ≤
      (E j).deg * (K * (U.pull π₁).aux_sym_10069 (L i ∘ π₁ - c • aux_sym_18 (y ∘ π₁)) + η') := hj i
  have hF : (0 : ℝ) < (n + 1).factorial := by positivity
  have hD : (0 : ℝ) ≤ (E j).deg := by positivity
  have he : (1 : ℝ) ≤ e₁ := by exact_mod_cast he₁
  have h_step_14223 : ((n + 1).factorial : ℝ) * η' = η / 3 := by
    rw [h_step_30430]
    field_simp
  have hW : ((n + 1).factorial : ℝ) * K * (U.pull π₁).aux_sym_10069 (L i ∘ π₁ - c • aux_sym_18 (y ∘ π₁)) ≤
      e₁ * (U.aux_sym_10069 (L i - (1 / 2 : ℝ) • aux_sym_18 y) + 2 * η / 3) :=
    calc ((n + 1).factorial : ℝ) * K * (U.pull π₁).aux_sym_10069 (L i ∘ π₁ - c • aux_sym_18 (y ∘ π₁))
        ≤ ((n + 1).factorial : ℝ) * K * (e₁ * U.aux_sym_10069 (L i - c • aux_sym_18 y)) :=
          mul_le_mul_of_nonneg_left hcover (by linarith)
      _ = e₁ * (((n + 1).factorial : ℝ) * K * U.aux_sym_10069 (L i - c • aux_sym_18 y)) := by ring
      _ ≤ e₁ * (((n + 1).factorial : ℝ) * K * (U.aux_sym_10069 (L i - (1 / 2 : ℝ) • aux_sym_18 y) + δ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h_step_25696 i).le (by linarith)) (by linarith)
      _ = e₁ * (((n + 1).factorial : ℝ) * K * U.aux_sym_10069 (L i - (1 / 2 : ℝ) • aux_sym_18 y) + η / 3) := by
          rw [mul_add, h_step_42362]
      _ ≤ e₁ * (U.aux_sym_10069 (L i - (1 / 2 : ℝ) • aux_sym_18 y) + 2 * η / 3) :=
          mul_le_mul_of_nonneg_left (by linarith [h_step_48129 i]) (by linarith)
  calc ((n + 1).factorial : ℝ) * (dim ((U.pull (π₁ ∘ (E j).proj (y ∘ π₁))).aux_decl_379 (L i ∘ (π₁ ∘ (E j).proj (y ∘ π₁)))) : ℝ)
      ≤ ((n + 1).factorial : ℝ) * ((E j).deg * (K * (U.pull π₁).aux_sym_10069 (L i ∘ π₁ - c • aux_sym_18 (y ∘ π₁)) + η')) :=
        mul_le_mul_of_nonneg_left h1 hF.le
    _ = (E j).deg * (((n + 1).factorial : ℝ) * K * (U.pull π₁).aux_sym_10069 (L i ∘ π₁ - c • aux_sym_18 (y ∘ π₁)) +
        ((n + 1).factorial : ℝ) * η') := by ring
    _ ≤ (E j).deg * (e₁ * (U.aux_sym_10069 (L i - (1 / 2 : ℝ) • aux_sym_18 y) + 2 * η / 3) + e₁ * (η / 3)) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hW ?_) hD
        rw [h_step_14223]
        exact le_mul_of_one_le_left (by linarith) he
    _ = (((E j).deg * e₁ : ℕ) : ℝ) * (U.aux_sym_10069 (L i - (1 / 2 : ℝ) • aux_sym_18 y) + η) := by
        push_cast
        ring

end aux_sym_5167.aux_sym_7962.aux_sym_116
