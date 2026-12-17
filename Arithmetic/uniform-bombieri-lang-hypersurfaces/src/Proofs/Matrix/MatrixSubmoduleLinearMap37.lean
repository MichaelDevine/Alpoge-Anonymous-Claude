import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open Set Filter Topology

namespace aux_sym_5167.aux_sym_7962.aux_sym_116

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma of_complex_lem_265 {U V : aux_sym_2191 X n} {J : X → ℂ} (hV : U.auxDef_8378 V J) {B : X → ℝ}
    (hB : U.AuxNs670 B) : V.AuxNs670 B := by
  obtain ⟨r, W, hW, hpos⟩ := hB
  obtain ⟨h, -, h_step_54887, -⟩ := hV.2.2.1
  refine ⟨r, W, fun i => hV.2.2.2.1 _ (hW i), fun x hx => hpos x ?_⟩
  rw [h_step_54887] at hx
  exact hx.1

private lemma sum_eq_lem_271 {U : aux_sym_2191 X n} (hα : U.AuxNs670 U.α) {ι : Type} [Fintype ι]
    (Φ : ι → X → ℝ) (hΦ : ∀ i, U.AuxNs627 (Φ i)) :
    ∃ (κ : Type) (_ : Fintype κ) (_ : DecidableEq κ) (k₀ : κ) (F : κ → X → ℝ) (c : ι → κ → ℝ),
      (∀ k, U.AuxNs670 (F k)) ∧ F k₀ = U.α ∧ ∀ i, Φ i = ∑ k, c i k • F k := by
  classical
  choose l hl using fun i => (Finsupp.mem_span_iff_linearCombination ℝ _ _).1 (hΦ i)
  let T := Finset.univ.biUnion fun i => (l i).support
  refine ⟨Option T, inferInstance, inferInstance, none, fun k => k.elim U.α fun g => g.1.1,
    fun i k => k.elim 0 fun g => l i g.1, ?_, rfl, fun i => ?_⟩
  · rintro (_ | g)
    · exact hα
    · exact g.1.2
  · rw [Fintype.sum_option]
    simp only [Option.elim, zero_smul, zero_add]
    rw [Finset.sum_coe_sort T (fun g => l i g • g.1), ← hl i, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset (l i) (Finset.subset_biUnion_of_mem (fun i => (l i).support)
        (Finset.mem_univ i)) (fun g a => a • (g : X → ℝ)) (fun _ _ => zero_smul _ _)]

private lemma sum_eq_lem_31 (h_step_53497 : auxDef_10079) {V : aux_sym_2191 X (n + 1)} (hV : V.mvpolyEvalDef_9) {κ : Type} [Fintype κ]
    (F : κ → X → ℝ) (hF : ∀ k, V.AuxNs627 (F k)) (a : κ → ℝ) :
    V.aux_sym_8850 (∑ k, a k • F k) = ∑ k, a k * V.aux_sym_8850 (F k) := by
  classical
  have hL := (h_step_53497 n X V hV).1
  have h_step_6903 : ∀ s : Finset κ, V.AuxNs627 (∑ k ∈ s, a k • F k) := fun s =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hF k)
  suffices h : ∀ s : Finset κ, V.aux_sym_8850 (∑ k ∈ s, a k • F k) = ∑ k ∈ s, a k * V.aux_sym_8850 (F k) from h _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (hL 0 (Submodule.zero_mem _)).2.1 0
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      (hL _ (Submodule.smul_mem _ _ (hF k))).2.2 _ (h_step_6903 s), (hL _ (hF k)).2.1, ih]

omit [TopologicalSpace X] in
private lemma sum_eq_lem_697 {κ : Type} [Fintype κ] [DecidableEq κ] (F : κ → X → ℝ) (y : κ → ℝ) (k : κ)
    (t : ℝ) : ∑ j, (y + Pi.single k t : κ → ℝ) j • F j = ∑ j, y j • F j + t • F k := by
  simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k (fun j _ hj => by simp [hj]) (by simp)]
  simp

private lemma complex_deriv_lt_lem_18 (h_step_22745 : tendstoNhdsDef) (hSB : auxDef_4676) (h_step_33499 : auxDef_5919) (h_step_16026 : AuxNs3913)
    {U : aux_sym_2191 X (n + 1)} (hU : U.auxDef_10289) {κ : Type} [Fintype κ] [DecidableEq κ] (k₀ : κ)
    (F : κ → X → ℝ) (hF : ∀ k, U.AuxNs670 (F k)) (hk₀ : F k₀ = U.α) :
    LocallyLipschitz (fun y : κ → ℝ => U.aux_sym_10069 (∑ k, y k • F k)) ∧
      ∀ y, 0 < U.aux_sym_10069 (∑ k, y k • F k) → DifferentiableAt ℝ (fun y : κ → ℝ => U.aux_sym_10069 (∑ k, y k • F k)) y →
        (fun k => fderiv ℝ (fun y : κ → ℝ => U.aux_sym_10069 (∑ k, y k • F k)) y (Pi.single k 1)) ∈
          closure {b | ∃ (V : aux_sym_2191 X (n + 1)) (J : X → ℂ) (c : ℝ), 0 < c ∧ U.auxDef_8378 V J ∧
            b = fun k => c * V.aux_sym_8850 (F k)} := by
  have h_step_6903 : ∀ y : κ → ℝ, U.AuxNs627 (∑ k, y k • F k) := fun y =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hF k))
  have aux_sym_5024 : ∀ (y : κ → ℝ) (k : κ) (t : ℝ), 0 ≤ t →
      U.aux_sym_10069 (∑ j, y j • F j) ≤ U.aux_sym_10069 (∑ j, (y + Pi.single k t : κ → ℝ) j • F j) := by
    intro y k t ht
    have hL := h_step_22745 n X U _ hU (h_step_6903 y)
    rw [sum_eq_lem_697]
    exact hL.2.2.2.1 (F k) (Submodule.subset_span (hF k)) (hL.2.2.2.2.1 (F k) (hF k)) t ht
  have hmono : Monotone fun y : κ → ℝ => U.aux_sym_10069 (∑ k, y k • F k) := by
    intro y y' hyy'
    have h : ∀ s : Finset κ, U.aux_sym_10069 (∑ j, y j • F j) ≤
        U.aux_sym_10069 (∑ j, (y + ∑ k ∈ s, Pi.single k ((y' - y) k)) j • F j) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, show y + (Pi.single a ((y' - y) a) + ∑ k ∈ s, Pi.single k ((y' - y) k)) =
          (y + ∑ k ∈ s, Pi.single k ((y' - y) k)) + Pi.single a ((y' - y) a) by abel]
        exact ih.trans (aux_sym_5024 _ a _ (sub_nonneg.2 (hyy' a)))
    simpa [Finset.univ_sum_single] using h Finset.univ
  refine h_step_16026 κ k₀ _ _ (fun y => (h_step_22745 n X U _ hU (h_step_6903 y)).1) hmono (fun y => ?_) (fun y hy ε hε => ?_)
  · simpa only [sum_eq_lem_697, hk₀] using (h_step_22745 n X U _ hU (h_step_6903 y)).2.2.1
  · obtain ⟨V, l, hl, h_step_26655, hvol⟩ := h_step_33499 n X U _ hU (h_step_6903 y) hy ε hε
    have hl' : (0 : ℝ) < l := by exact_mod_cast hl
    refine ⟨fun i => (n + 1) * V.aux_sym_8850 (F i) / (l : ℝ) ^ n,
      ⟨V, h_step_26655.1.choose, (n + 1) / (l : ℝ) ^ n, by positivity, h_step_26655.1.choose_spec, by
        funext i; ring⟩, fun i t => ?_⟩
    have hs := hSB n X U V (∑ k, y k • F k + ε • U.α) (F i) l t hU
      (Submodule.add_mem _ (h_step_6903 y) (Submodule.smul_mem _ _ (hk₀ ▸ Submodule.subset_span (hF k₀)))) (hF i) hl'
      h_step_26655
    have aux_sym_6589 : U.aux_sym_10069 (∑ k, y k • F k) ≤ V.aux_sym_377 / (l : ℝ) ^ (n + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    rw [sum_eq_lem_697, sum_eq_lem_697, hk₀]
    linarith

theorem aux_lem_26536 : auxDef_5599 := by
  intro h_step_4500 h_step_22745 h_step_53497 hSB h_step_33499 h_step_16026 h_step_49318 n X ι _ _ U B hU hB
  have hα : U.AuxNs670 U.α := (h_step_4500.aux_sym_11016 (n + 1) X U hU.1).2.2.2.2.2.2.1
  constructor
  · classical
    obtain ⟨κ, _, _, k₀, F, c, hF, hk₀, hc⟩ := sum_eq_lem_271 hα B hB
    let A : (ι → ℝ) →L[ℝ] (κ → ℝ) := LinearMap.toContinuousLinearMap (Matrix.toLin' (Matrix.of fun k i => c i k))
    have hA : (fun x : ι → ℝ => U.aux_sym_10069 (∑ i, x i • B i)) = (fun y : κ → ℝ => U.aux_sym_10069 (∑ k, y k • F k)) ∘ A := by
      funext x
      simp only [Function.comp_apply, A, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        Matrix.mulVec, dotProduct, Matrix.of_apply]
      congr 1
      simp only [hc, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by rw [mul_comm]
    rw [hA]
    exact (complex_deriv_lt_lem_18 h_step_22745 hSB h_step_33499 h_step_16026 hU k₀ F hF hk₀).1.comp A.lipschitzWith.locallyLipschitz
  · intro φ β hφ hβ aux_sym_8921
    obtain ⟨κ, _, _, k₀, F, c, hF, hk₀, hc⟩ :=
      sum_eq_lem_271 hα ![φ, β] (fun i => by fin_cases i <;> assumption)
    obtain ⟨h_step_40271, aux_sym_2511⟩ := complex_deriv_lt_lem_18 h_step_22745 hSB h_step_33499 h_step_16026 hU k₀ F hF hk₀
    have hφ' : φ = ∑ k, c 0 k • F k := by simpa using hc 0
    have hβ' : β = ∑ k, c 1 k • F k := by simpa using hc 1
    have h_step_6903 : ∀ y : κ → ℝ, U.AuxNs627 (∑ k, y k • F k) := fun y =>
      Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span (hF k))
    have key := h_step_49318 κ (fun y : κ → ℝ => U.aux_sym_10069 (∑ k, y k • F k)) (c 1) h_step_40271
      (fun y => (h_step_22745 n X U _ hU (h_step_6903 y)).1) (fun y hy hd => ?_) (c 0) 1 zero_le_one
    · simpa [hφ', hβ', add_smul, Finset.sum_add_distrib] using key
    have hD := aux_sym_2511 y hy hd
    set D := {b | ∃ (V : aux_sym_2191 X (n + 1)) (J : X → ℂ) (a : ℝ), 0 < a ∧ U.auxDef_8378 V J ∧
      b = fun k => a * V.aux_sym_8850 (F k)}
    have hH : IsClosed {b : κ → ℝ | 0 ≤ ∑ k, c 1 k * b k} :=
      isClosed_le continuous_const (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_apply k))
    have h_step_44809 : D ⊆ {b : κ → ℝ | 0 ≤ ∑ k, c 1 k * b k} := by
      rintro b ⟨V, J, a, ha, hch, rfl⟩
      show 0 ≤ ∑ k, c 1 k * (a * V.aux_sym_8850 (F k))
      rw [show ∑ k, c 1 k * (a * V.aux_sym_8850 (F k)) = a * ∑ k, c 1 k * V.aux_sym_8850 (F k) by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring,
        ← sum_eq_lem_31 h_step_53497 hch.1 F (fun k => Submodule.subset_span (of_complex_lem_265 hch (hF k))) (c 1), ← hβ']
      exact mul_nonneg ha.le (aux_sym_8921 V J hch)
    have h1 := closure_minimal h_step_44809 hH hD
    have hc1 : c 1 = ∑ k, c 1 k • Pi.single k (1 : ℝ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hc1, map_sum]
    simpa [mul_comm] using h1

end aux_sym_5167.aux_sym_7962.aux_sym_116
