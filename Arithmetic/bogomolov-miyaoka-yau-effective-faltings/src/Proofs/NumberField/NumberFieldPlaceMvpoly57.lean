import Proofs.Integration.IntegralIntermediateFieldNumberField
import Proofs.NumberField.NumberFieldPlaceValuationLe6

noncomputable section

namespace aux_sym_5167.aux_sym_7037

open AuxNs6225 AuxNs6225.AuxNs9 Module NumberField AuxNs5946 MvPolynomial
open scoped Classical

theorem aux_sym_10640 : auxDef_9948 := by
  rintro aux_sym_5374 ⟨c₀, aux_sym_6077, hSp⟩
  refine ⟨fun p => 4 * p.1 * c₀ p * (p.2 + p.2 * p.2), by fun_prop, fun d s => ?_⟩
  obtain ⟨D, h_step_3241, hD⟩ := hSp d s
  refine ⟨4 * d * D * (s + s * s), by rw [h_step_3241], by positivity, ?_⟩
  intro F _ _ _ hF b hb
  obtain ⟨E, _, _, _, h_step_10826, hFE, h_step_36039, -⟩ := hD F hF b hb
  obtain ⟨P⟩ := aux_sym_5374.aux_sym_5528 F
  choose aux_sym_3044 hcb using h_step_36039
  have hf : ∀ a : F, ∃ c : E, up c = up a := fun a => hFE (up a) ⟨a, rfl⟩
  choose f hf using hf
  have hinj : Function.Injective (up : E → aux_sym_7787) := (algebraMap E aux_sym_7787).injective
  have hfp : ∀ n : ℕ, f (n : F) = (n : E) := fun n => hinj (by rw [hf]; simp)
  set X : Finset E := Finset.univ.image aux_sym_3044 ∪
    (Finset.univ.filter (fun aux_sym_9412 : Fin s × Fin s => aux_sym_9412.1 ≠ aux_sym_9412.2)).image (fun aux_sym_9412 => aux_sym_3044 aux_sym_9412.1 - aux_sym_3044 aux_sym_9412.2)
    with h_step_47152
  have h_step_54353 : ∀ c ∈ X, c ≠ 0 := by
    intro c hc
    simp only [h_step_47152, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · intro h0
      apply hb.ne i
      rw [← hcb i, h0]
      exact map_zero _
    · intro h0
      apply hij
      apply hb.inj
      rw [← hcb i, ← hcb j]
      exact congrArg up (sub_eq_zero.mp h0)
  have h_step_40359 : (X.card : ℝ) ≤ s + s * s := by
    have h1 := Finset.card_union_le (Finset.univ.image aux_sym_3044)
      ((Finset.univ.filter (fun aux_sym_9412 : Fin s × Fin s => aux_sym_9412.1 ≠ aux_sym_9412.2)).image
        (fun aux_sym_9412 => aux_sym_3044 aux_sym_9412.1 - aux_sym_3044 aux_sym_9412.2))
    have h2 := (Finset.card_image_le (s := Finset.univ) (f := aux_sym_3044))
    have h3 := (Finset.card_image_le
      (s := Finset.univ.filter (fun aux_sym_9412 : Fin s × Fin s => aux_sym_9412.1 ≠ aux_sym_9412.2))
      (f := fun aux_sym_9412 => aux_sym_3044 aux_sym_9412.1 - aux_sym_3044 aux_sym_9412.2))
    have h4 := Finset.card_filter_le (Finset.univ : Finset (Fin s × Fin s))
      (fun aux_sym_9412 : Fin s × Fin s => aux_sym_9412.1 ≠ aux_sym_9412.2)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h2 h4
    have : X.card ≤ s + s * s := by rw [h_step_47152]; omega
    exact_mod_cast this
  have aux_sym_11019 := aux_sym_5374.part
  have h_step_40671 : 0 ≤ ht b := (aux_sym_11019.1 (Fin s) (Fin s) b b (fun j => Or.inr (Or.inr ⟨j, rfl⟩))).1
  have h_step_53181 : ∀ i, Height.logHeight₁ (aux_sym_3044 i) ≤ finrank ℚ E * ht b := by
    intro i
    have h1 := aux_sym_11019.2 E (Fin 1) (fun _ => aux_sym_3044 i) 0
    have h2 := (aux_sym_11019.1 (Fin s) (Fin 1) b (fun _ => b i) (fun _ => Or.inr (Or.inr ⟨i, rfl⟩))).2
    simp only [hcb] at h1
    calc Height.logHeight₁ (aux_sym_3044 i) ≤ finrank ℚ E * ht (fun _ : Fin 1 => b i) := h1
      _ ≤ finrank ℚ E * ht b := by gcongr
  have h_step_36788 : ∀ c ∈ X, Height.logHeight₁ c ≤ finrank ℚ E * (1 + 2 * ht b) := by
    have aux_sym_7560 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h_step_4308 : (0 : ℝ) ≤ finrank ℚ E := by positivity
    intro c hc
    simp only [h_step_47152, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_filter] at hc
    rcases hc with ⟨i, rfl⟩ | ⟨⟨i, j⟩, hij, rfl⟩
    · have := h_step_53181 i
      nlinarith
    · have h1 := Height.logHeight₁_sub_le (aux_sym_3044 i) (aux_sym_3044 j)
      rw [NumberField.totalWeight_eq_finrank] at h1
      have := h_step_53181 i
      have := h_step_53181 j
      nlinarith
  set W : Set (FinitePlace E) := {w | ∃ c ∈ X, w c ≠ 1} with h_step_33335
  have hW : W.Finite := by
    have : W = ⋃ c ∈ X, Function.mulSupport (fun w : FinitePlace E => w c) := by
      ext w
      simp [h_step_33335, Function.mem_mulSupport]
    rw [this]
    exact Set.Finite.biUnion X.finite_toSet
      (fun c hc => FinitePlace.hasFiniteMulSupport (h_step_54353 c hc))
  set R : FinitePlace F → FinitePlace E → Prop :=
    fun l w => ∀ x : 𝓞 F, l (x : F) < 1 ↔ w (f x) < 1 with h_step_40938
  have h_step_30064 : ∀ w l₁ l₂, R l₁ w → R l₂ w → l₁ = l₂ := fun w l₁ l₂ h₁ h₂ =>
    AuxNs5412.aux_sym_5763 l₁ l₂ (fun x => (h₁ x).trans (h₂ x).symm)
  have h_step_39743 : {l : FinitePlace F | ∃ w ∈ W, R l w}.Finite := by
    have : {l : FinitePlace F | ∃ w ∈ W, R l w} = ⋃ w ∈ W, {l | R l w} := by
      ext
      simp
    rw [this]
    exact Set.Finite.biUnion hW
      (fun w _ => Set.Subsingleton.finite (fun l₁ h₁ l₂ h₂ => h_step_30064 w l₁ l₂ h₁ h₂))
  refine ⟨h_step_39743.toFinset, ?_, ?_⟩
  · have hS' : ∀ l ∈ h_step_39743.toFinset, ∃ w ∈ W, R l w := fun l hl => by simpa using hl
    choose g h_step_11129 h_step_52882 using hS'
    set G : h_step_39743.toFinset → FinitePlace E := fun x => g x.1 x.2 with h_step_15761
    have hginj : Set.InjOn G (h_step_39743.toFinset.attach : Set h_step_39743.toFinset) := by
      intro x₁ _ x₂ _ he
      apply Subtype.ext
      have h₂ := h_step_52882 x₂.1 x₂.2
      have aux_sym_7719 : g x₁.1 x₁.2 = g x₂.1 x₂.2 := he
      rw [← aux_sym_7719] at h₂
      exact h_step_30064 _ _ _ (h_step_52882 x₁.1 x₁.2) h₂
    have h_step_32729 : ∀ w : FinitePlace E, 0 ≤ aux_sym_225 w := fun w => Real.log_nonneg
      (by exact_mod_cast (HeightOneSpectrum.one_lt_absNorm w.maximalIdeal).le)
    have h_step_31760 : ∀ x ∈ h_step_39743.toFinset.attach, aux_sym_225 x.1 ≤ d * aux_sym_225 (G x) := by
      intro ⟨l, hl⟩ _
      have hR := h_step_52882 l hl
      show aux_sym_225 l ≤ d * aux_sym_225 (g l hl)
      have hp := P.prime l
      have hl' : ((P.p l : ℕ) : 𝓞 F) ∈ l.maximalIdeal.asIdeal := by
        rw [← AuxNs5412.aux_sym_59]
        simpa using P.lt l
      have hw' : ((P.p l : ℕ) : 𝓞 E) ∈ (g l hl).maximalIdeal.asIdeal := by
        rw [← AuxNs5412.aux_sym_59]
        have := (hR (P.p l : 𝓞 F)).mp (by simpa using P.lt l)
        simpa [hfp] using this
      calc aux_sym_225 l ≤ finrank ℚ F * aux_sym_225 (g l hl) := AuxNs5412.finrank_le_of_number_field_place_lem_6 l (g l hl) _ hp hl' hw'
        _ ≤ d * aux_sym_225 (g l hl) := by
          have := h_step_32729 (g l hl)
          gcongr
    have h_step_48856 : ∑ w ∈ hW.toFinset, aux_sym_225 w ≤ ∑ c ∈ X, 2 * Height.logHeight₁ c := by
      calc ∑ w ∈ hW.toFinset, aux_sym_225 w
          ≤ ∑ w ∈ hW.toFinset, ∑ c ∈ X, (Real.posLog (w c) + Real.posLog (w c⁻¹)) := by
            apply Finset.sum_le_sum
            intro w hw
            obtain ⟨c, hc, hwc⟩ : ∃ c ∈ X, w c ≠ 1 := by simpa [h_step_33335] using hw
            calc aux_sym_225 w ≤ Real.posLog (w c) + Real.posLog (w c⁻¹) := AuxNs5412.aux_lem_18451 w (h_step_54353 c hc) hwc
              _ ≤ _ := Finset.single_le_sum
                  (f := fun c => Real.posLog (w c) + Real.posLog (w c⁻¹))
                  (fun c _ => add_nonneg Real.posLog_nonneg Real.posLog_nonneg) hc
        _ = ∑ c ∈ X, ∑ w ∈ hW.toFinset, (Real.posLog (w c) + Real.posLog (w c⁻¹)) :=
            Finset.sum_comm
        _ ≤ _ := by
            apply Finset.sum_le_sum
            intro c hc
            rw [Finset.sum_add_distrib]
            have h1 := AuxNs5412.sum_le_lem_182 hW.toFinset (h_step_54353 c hc)
            have h2 := AuxNs5412.sum_le_lem_182 hW.toFinset (inv_ne_zero (h_step_54353 c hc))
            rw [Height.logHeight₁_inv] at h2
            linarith
    have h_step_23650 : 0 ≤ 1 + 2 * ht b := by linarith
    calc ∑ l ∈ h_step_39743.toFinset, aux_sym_225 l = ∑ x ∈ h_step_39743.toFinset.attach, aux_sym_225 x.1 :=
          (Finset.sum_attach _ _).symm
      _ ≤ ∑ x ∈ h_step_39743.toFinset.attach, d * aux_sym_225 (G x) := Finset.sum_le_sum h_step_31760
      _ = ∑ w ∈ h_step_39743.toFinset.attach.image G, d * aux_sym_225 w :=
          (Finset.sum_image (f := fun w => (d : ℝ) * aux_sym_225 w) hginj).symm
      _ ≤ ∑ w ∈ hW.toFinset, d * aux_sym_225 w := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro w hw
            simp only [Finset.mem_image] at hw
            obtain ⟨⟨l, hl⟩, -, rfl⟩ := hw
            simpa using h_step_11129 l hl
          · intro w _ _
            exact mul_nonneg (by positivity) (h_step_32729 w)
      _ = d * ∑ w ∈ hW.toFinset, aux_sym_225 w := (Finset.mul_sum ..).symm
      _ ≤ d * ∑ c ∈ X, 2 * Height.logHeight₁ c := by gcongr
      _ ≤ d * ∑ c ∈ X, 2 * (D * (1 + 2 * ht b)) := by
          gcongr with c hc
          calc Height.logHeight₁ c ≤ finrank ℚ E * (1 + 2 * ht b) := h_step_36788 c hc
            _ ≤ D * (1 + 2 * ht b) := by
              gcongr
      _ = d * (X.card * (2 * (D * (1 + 2 * ht b)))) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ d * ((s + s * s) * (2 * (D * (1 + 2 * ht b)))) := by gcongr
      _ ≤ 4 * d * D * (s + s * s) * (ht b + 1) := by
          have : (0 : ℝ) ≤ d * D * (s + s * s) := by positivity
          nlinarith
  · intro l hl v aux_sym_6589
    obtain ⟨h_step_29438, t, ht, hvt⟩ := aux_sym_6589
    have hp := P.prime l
    have hvp : v (P.p l : aux_sym_7787) < 1 := by
      have h1 := hvt (P.p l : F)
      have e : up ((P.p l : ℕ) : F) = (P.p l : aux_sym_7787) := map_natCast _ _
      rw [e] at h1
      rw [h1]
      exact Real.rpow_lt_one (AuxNs5412.le_of_place_lem_73 _ _) (P.lt l) ht
    obtain ⟨w, -, t', ht', hwt⟩ := aux_sym_5374.restrict E v h_step_29438 ⟨P.p l, hp.ne_zero, hvp⟩
    have hR : R l w := by
      intro x
      have e1 := AuxNs5412.aux_iff_lem_13 (AuxNs5412.le_of_place_lem_73 l (x : F)) ht
      have e2 := AuxNs5412.aux_iff_lem_13 (AuxNs5412.le_of_place_lem_73 w (f x)) ht'
      rw [← e1, ← e2, ← hvt, ← hwt, hf]
    have h_step_16462 : w ∉ W := fun hw => hl (by
      simp only [Set.Finite.mem_toFinset]
      exact ⟨w, hw, hR⟩)
    have aux_sym_3753 : ∀ c ∈ X, v (up c) = 1 := by
      intro c hc
      have : w c = 1 := by
        by_contra h
        exact h_step_16462 ⟨c, hc, h⟩
      rw [hwt, this, Real.one_rpow]
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · rw [← hcb i]
      exact aux_sym_3753 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem aux_sym_3044 (Finset.mem_univ i)))
    · have h := aux_sym_3753 (aux_sym_3044 i - aux_sym_3044 j) (Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, rfl⟩))
      rwa [show up (aux_sym_3044 i - aux_sym_3044 j) = up (aux_sym_3044 i) - up (aux_sym_3044 j) from map_sub _ _ _, hcb, hcb] at h

end aux_sym_5167.aux_sym_7037
