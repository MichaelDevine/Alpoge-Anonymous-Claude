import Proofs.IntermediateField.IntermediateFieldValuationNnreal
import Proofs.IntermediateField.IntermediateFieldValuationMatrix21

noncomputable section

namespace aux_sym_5167.AuxNs6225.AuxNs36

open Module AuxNs6291 IntermediateField
open scoped NNReal Classical Matrix

namespace aux_sym_1478

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

theorem ne_of_valuation_submodule_lem (b : Valuation Ω ℝ≥0) (w : Valuation F ℝ≥0) (x : F)
    (hx : ∀ c : Ω, x ≠ algebraMap Ω F c) (aux_sym_9549 : ∀ c, w (algebraMap Ω F c) = b c)
    (h_step_6662 : AuxNs420 b w (Submodule.span Ω ({1, x} : Set F))) :
    ∃ a a' : Ω, a ≠ a' ∧ AuxNs4021 b w (aux_sym_8326 x a a') := by
  obtain ⟨r, e, h_step_26873, hon⟩ := h_step_6662
  have h1 : (1 : F) ∈ Submodule.span Ω (Set.range e) := h_step_26873 ▸ Submodule.subset_span (by simp)
  have hx' : x ∈ Submodule.span Ω (Set.range e) := h_step_26873 ▸ Submodule.subset_span (by simp)
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 h1
  obtain ⟨γ, hγ⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hx'
  have hsup : Finset.univ.sup (fun i => b (α i)) = 1 := by
    rw [← hon α, hα, map_one]
  have aux_sym_8036 : (Finset.univ : Finset (Fin r)).Nonempty := by
    rcases (Finset.univ : Finset (Fin r)).eq_empty_or_nonempty with h | h
    · rw [h, Finset.sup_empty] at hsup
      exact absurd hsup (by simp)
    · exact h
  obtain ⟨i0, -, aux_sym_8999⟩ := Finset.exists_mem_eq_sup _ aux_sym_8036 fun i => b (α i)
  have hα0 : b (α i0) = 1 := aux_sym_8999 ▸ hsup
  have h_step_56037 : α i0 ≠ 0 := by
    intro h
    rw [h, map_zero] at hα0
    exact zero_ne_one hα0
  set a := γ i0 / α i0 with ha
  have hsub : ∀ e' : Ω, x - algebraMap Ω F e' = ∑ i, (γ i - e' * α i) • e i := by
    intro e'
    have : ∑ i, (γ i - e' * α i) • e i = ∑ i, γ i • e i - e' • ∑ i, α i • e i := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [sub_smul, mul_smul]
    rw [this, hα, hγ, Algebra.smul_def, mul_one]
  have aux_sym_8976 : ∀ e' : Ω, b (a - e') ≤ w (x - algebraMap Ω F e') := by
    intro e'
    rw [hsub, hon]
    have : γ i0 - e' * α i0 = α i0 * (a - e') := by
      rw [ha]
      field_simp
    calc b (a - e') = b (γ i0 - e' * α i0) := by rw [this, map_mul, hα0, one_mul]
      _ ≤ _ := Finset.le_sup (f := fun i => b (γ i - e' * α i)) (Finset.mem_univ i0)
  have hmax : ∀ e' : Ω,
      w (x - algebraMap Ω F e') = max (b (a - e')) (w (x - algebraMap Ω F a)) := by
    intro e'
    apply le_antisymm
    · have : x - algebraMap Ω F e' = (x - algebraMap Ω F a) + algebraMap Ω F (a - e') := by
        rw [map_sub]
        ring
      rw [this]
      refine (Valuation.map_add w _ _).trans ?_
      rw [aux_sym_9549, max_comm]
    · refine max_le (aux_sym_8976 e') ?_
      have : x - algebraMap Ω F a = (x - algebraMap Ω F e') - algebraMap Ω F (a - e') := by
        rw [map_sub]
        ring
      rw [this]
      refine (Valuation.map_sub w _ _).trans (max_le le_rfl ?_)
      rw [aux_sym_9549]
      exact aux_sym_8976 e'
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup _ aux_sym_8036 fun i => b (γ i - a * α i)
  set d := γ j - a * α j with h_step_12493
  have hd : w (x - algebraMap Ω F a) = b d := by
    rw [hsub, hon, hj]
  have aux_sym_6653 : d ≠ 0 := by
    intro h0
    rw [h0, map_zero, Valuation.zero_iff, sub_eq_zero] at hd
    exact hx a hd
  have aux_sym_7917 : b d ≠ 0 := (Valuation.ne_zero_iff b).2 aux_sym_6653
  refine ⟨a, a + d, ?_, fun c => ⟨aux_sym_9549 c, ?_⟩⟩
  · intro h
    apply aux_sym_6653
    linear_combination -h
  · have hF : algebraMap Ω F d ≠ 0 := (map_ne_zero _).2 aux_sym_6653
    have : aux_sym_8326 x a (a + d) - algebraMap Ω F c =
        (x - algebraMap Ω F (a + d * c)) / algebraMap Ω F d := by
      simp only [aux_sym_8326, add_sub_cancel_left, map_add, map_mul]
      field_simp
      ring
    rw [this, map_div₀, hmax, hd, aux_sym_9549]
    rw [show a - (a + d * c) = -(d * c) by ring, Valuation.map_neg, map_mul]
    rw [show max (b d * b c) (b d) = b d * max (b c) 1 by
      rw [mul_max_of_nonneg _ _ zero_le, mul_one]]
    rw [mul_div_cancel_left₀ _ aux_sym_7917, max_comm]

variable {b : Valuation Ω ℝ≥0}

theorem finset_mem_of_alg_hom_lem (k : AuxStruct41) [AuxNs699 Ω F] (aux_sym_6589 : AuxNs2722 L b) (x : F)
    (hx : ∀ c : Ω, x ≠ algebraMap Ω F c) (u : F) :
    ∃ B : Finset Ω, ∀ w, AuxNs4021 b w u → ∃ π ∈ B.offDiag, AuxNs4021 b w (aux_sym_8326 x π.1 π.2) := by
  by_cases hu : ∀ c : Ω, u ≠ algebraMap Ω F c
  · have hT := AuxNs6813.of_alg_hom_lem_203 hu
    have hfd := (k.aux_sym_5632.aux_sym_5160 Ω F u hu).1
    obtain ⟨n, v, -, hl⟩ := k.fld_369 L Ω F b aux_sym_6589 u hT hfd
    have hdisc : ∀ i, ∃ a a' : Ω, a ≠ a' ∧ AuxNs4021 b (v i) (aux_sym_8326 x a a') := fun i => by
      have hg : AuxNs4021 b (v i) u := (hl (v i)).2 ⟨i, rfl⟩
      exact ne_of_valuation_submodule_lem b (v i) x hx (fun c => (hg c).1)
        (k.fld_169 L Ω F b aux_sym_6589 (v i) u hg _ (Module.Finite.span_of_finite Ω (Set.toFinite _)))
    choose a a' aux_sym_9233 hg using hdisc
    refine ⟨Finset.univ.biUnion fun i => {a i, a' i}, fun w hw => ?_⟩
    obtain ⟨i, rfl⟩ := (hl w).1 hw
    exact ⟨(a i, a' i), Finset.mem_offDiag.2 ⟨Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩,
      Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, by simp⟩, aux_sym_9233 i⟩, hg i⟩
  · push Not at hu
    obtain ⟨c, rfl⟩ := hu
    exact ⟨∅, fun w hw => (((k.fld_1090 L Ω F b aux_sym_6589 w _).2 hw).2.2.1 c rfl).elim⟩

end aux_sym_1478

theorem aux_sym_1478 : auxDef_2669 := by
  intro k h_step_34073 L Ω F _ _ _ _ _ _ t ht X b Φ
  have aux_sym_6589 : AuxNs2722 L b.1 := k.aux_lem_516 ht b
  have hx : ∀ c : Ω, X.x ≠ algebraMap Ω F c := fun c h => by
    have := X.hD
    rw [h, Derivation.map_algebraMap] at this
    exact zero_ne_one this
  choose aux_sym_5171 hBf using fun u => aux_sym_1478.finset_mem_of_alg_hom_lem k aux_sym_6589 X.x hx u
  set B : Finset Ω := Φ.biUnion aux_sym_5171 ∪ X.K.support.image (fun y => y.val X.x) ∪ {0, 1} with h_step_18648
  have hB : B.offDiag.Nonempty :=
    ⟨(0, 1), Finset.mem_offDiag.2 ⟨by simp [B], by simp [B], zero_ne_one⟩⟩
  have h_step_42392 : ∀ y : aux_sym_9762 Ω F, y.aux_decl_218 0 X.x → X.K y ≠ 0 → y.val X.x ∈ B := fun y _ hy => by
    simp only [B, Finset.mem_union]
    exact Or.inl (Or.inr (Finset.mem_image.2 ⟨y, Finsupp.mem_support_iff.2 hy, rfl⟩))
  obtain ⟨S, M, hM, h_step_16348, -⟩ := k.tree L Ω F b.1 aux_sym_6589 X B hB h_step_42392
  have hg : ∀ u ∈ Φ, ∀ w, AuxNs4021 b.1 w u → ∃ i, M.v i = w := fun u hu w hw => by
    obtain ⟨π, hπ, h_step_28543⟩ := hBf u w hw
    refine (h_step_16348 w).2 ⟨π, ?_, h_step_28543⟩
    have hsub : aux_sym_5171 u ⊆ B := fun a ha => by
      simp only [B, Finset.mem_union]
      exact Or.inl (Or.inl (Finset.mem_biUnion.2 ⟨u, hu, ha⟩))
    obtain ⟨h1, h2, h3⟩ := Finset.mem_offDiag.1 hπ
    exact Finset.mem_offDiag.2 ⟨hsub h1, hsub h2, h3⟩
  exact ⟨S, M, hM, fun u hu β => h_step_34073 L Ω F t ht X b S M hM.pre u (hg u hu) β, hg⟩

end aux_sym_5167.AuxNs6225.AuxNs36
