module
public import Proofs.Measure.MeasureGaloisNumberField363
import Proofs.Galois.GaloisNumberFieldMatrix42
import Proofs.Measure.MeasurableMeasureIntegrableEq42
import Proofs.Measure.MeasurableMeasureIntegrableLe44
import Proofs.Measure.MeasureIntegrableIntegralLe42
import Proofs.Measure.MeasurableMeasureIntegrableEq43
import Proofs.Measure.MeasureFilterDistEqZero4
import Proofs.Measure.MeasureIntegralFilterMem
import Proofs.Measure.MeasurableMeasureIntegrableEq50
import Proofs.Measure.MeasurableMeasureIntegralEq48
import Proofs.Measure.MeasureIntegrableIntegral102
import Proofs.Finset.FinsetMod34
import Proofs.Measure.MeasurableMeasureIntegralIff3

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_9833.Field.MeasureIntegrableNs25
open aux_sym_4249 aux_sym_10020 AuxNs355 aux_sym_1256

section Basic
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L) {y z : h.W.M.F}

theorem aux_sym_1852 : aux_sym_127 (h.W.M.Sub Unit) = 1 := by
  rw [aux_sym_3844.aux_sym_10508]; exact h.W.mass

theorem aux_lem_10377 : h.W.AuxNs457 (⊤ : h.W.M.Sub Unit) := AuxStruct26.AuxNs457.gen h.W.aux_mem_lem_1565

theorem aux_lem_15408 : h.W.AuxNs457 (⊥ : h.W.M.Sub Unit) := AuxStruct26.AuxNs457.bot Unit

theorem aux_lem_31637 (hy : h.AuxNs1526 y) {w : h.W.M.F}
    (hw : ∀ a, w.step a = ⊤ ∨ w.step a = ⊥ ∨ ∃ b, y.step b = w.step a) : h.AuxNs1526 w := by
  refine ⟨((hy.1.insert ⊥).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rcases hw a with e | e | ⟨b, e⟩
    · rw [e]; exact Set.mem_insert _ _
    · rw [e]; exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · rw [← e]; exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨b, rfl⟩)
  · rcases hw a with e | e | ⟨b, e⟩
    · rw [e]; exact aux_lem_10377 h
    · rw [e]; exact aux_lem_15408 h
    · rw [← e]; exact hy.2 b

theorem aux_lem_18671 : h.AuxNs1526 (0 : h.W.M.F) := by
  refine ⟨((Set.finite_singleton (⊥ : h.W.M.Sub Unit)).insert ⊤).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩
    rw [aux_sym_6440.aux_sym_8603]; split_ifs
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ rfl
  · rw [aux_sym_6440.aux_sym_8603]; split_ifs
    · exact aux_lem_10377 h
    · exact aux_lem_15408 h

theorem integrable_lem_16 (hy : h.AuxNs1526 y) : Integrable fun a => h.auxDef_6549 (y.step a) := by
  exact aux_sym_6440.integrable_lem_55 hy.1 (fun S => h.auxDef_6549 S) h.aux_eq_zero_lem_1971 h.aux_eq_zero_lem_958

theorem aux_sym_5700 (hy : h.AuxNs1526 y) : 0 ≤ h.aux_decl_136 y := by
  unfold Ext.aux_decl_136
  rw [neg_nonneg]
  exact integral_nonpos fun a => h.aux_le_lem_6387 _ (hy.2 a)

theorem aux_eq_zero_lem_2119 : h.aux_decl_136 0 = 0 := by
  have e : ∀ a, h.auxDef_6549 ((0 : h.W.M.F).step a) = 0 := fun a => by
    rw [aux_sym_6440.aux_sym_8603]; split_ifs
    · exact h.aux_eq_zero_lem_958
    · exact h.aux_eq_zero_lem_1971
  simp [Ext.aux_decl_136, e]

theorem aux_eq_lem_13898 (g : aux_sym_4202 aux_sym_247) (hy : h.AuxNs1526 y) : h.aux_decl_136 (h.W.aux_sym_192 g y) = h.aux_decl_136 y := by
  unfold Ext.aux_decl_136
  congr 2
  funext a
  rw [h.W.aux_sym_4406]
  exact h.aux_eq_lem_13309 g _ (hy.2 a)

theorem eq_of_nnreal_lem_178 (ξ : ℝ≥0) (c : ℝ) (y : h.W.M.F) : h.aux_decl_136 ((ξ • y).aux_sym_366 c) = ξ * h.aux_decl_136 y := by
  unfold Ext.aux_decl_136
  by_cases hξ : ξ = 0
  · subst hξ
    have e : ∀ a, h.auxDef_6549 ((((0 : ℝ≥0) • y).aux_sym_366 c).step a) = 0 := fun a => by
      rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_eq_lem_4879, ← aux_sym_6440.aux_eq_lem_274, aux_sym_6440.aux_sym_8603]; split_ifs
      · exact h.aux_eq_zero_lem_958
      · exact h.aux_eq_zero_lem_1971
    simp only [e, integral_zero, neg_zero, NNReal.coe_zero, zero_mul]
  · have e : ∀ a, h.auxDef_6549 (((ξ • y).aux_sym_366 c).step a) = h.auxDef_6549 (y.step ((a - c) / ξ)) := fun a => by
      rw [aux_sym_6440.aux_sym_3903, aux_sym_6440.aux_sym_10291 hξ]
    simp only [e]
    rw [integral_sub_right_eq_self (fun b => h.auxDef_6549 (y.step (b / ξ))) c, Measure.integral_comp_div
      (fun b => h.auxDef_6549 (y.step b)) (ξ : ℝ)]
    simp only [NNReal.abs_eq, smul_eq_mul, mul_neg]

theorem aux_lem_31271 (g : aux_sym_4202 aux_sym_247) (hy : h.AuxNs1526 y) : h.AuxNs1526 (h.W.aux_sym_192 g y) := by
  refine ⟨(hy.1.image ((h.W.act.hom g).app Unit)).subset ?_, fun a => ?_⟩
  · rintro _ ⟨a, rfl⟩; exact ⟨y.step a, ⟨a, rfl⟩, (h.W.aux_sym_4406 g y a).symm⟩
  · rw [h.W.aux_sym_4406]; exact (hy.2 a).aux_sym_47 g

theorem aux_lem_6378 (ξ : ℝ≥0) (c : ℝ) (hy : h.AuxNs1526 y) : h.AuxNs1526 ((ξ • y).aux_sym_366 c) := by
  refine aux_lem_31637 h hy fun a => ?_
  rw [aux_sym_6440.aux_sym_3903]
  by_cases hξ : ξ = 0
  · subst hξ
    rw [aux_sym_6440.aux_eq_lem_22, aux_sym_6440.aux_eq_lem_4879, ← aux_sym_6440.aux_eq_lem_274, aux_sym_6440.aux_sym_8603]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · rw [aux_sym_6440.aux_sym_10291 hξ]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem aux_lem_24330 {δ θ : ℝ} (hδ : 0 < δ) (hy : h.AuxNs1526 y) : h.AuxNs1526 (y.aux_decl_82 δ θ hδ) := by
  refine aux_lem_31637 h hy fun a => ?_
  rw [aux_sym_6440.aux_eq_lem_12189]; exact Or.inr (Or.inr ⟨_, rfl⟩)

theorem of_nnreal_lem_326 (a : ℝ≥0) (hy : h.AuxNs1526 y) : h.AuxNs1526 (y.aux_decl_133 a) := by
  refine aux_lem_31637 h hy fun b => ?_
  rw [aux_sym_6440.aux_sym_7525]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨b, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem aux_lem_31526 (hy : h.AuxNs1526 y) (hz : h.AuxNs1526 z) : h.AuxNs1526 (y ⊞₂ z) := by
  exact ⟨aux_sym_6440.aux_lem_12887 hy.1 hz.1, aux_sym_6440.aux_mem_lem_1495 (𝒟 := {U | h.W.AuxNs457 U})
    (fun s hs hsub => aux_sym_3844.aux_lem_2566 hs hsub) (fun s hs hsub => aux_sym_3844.aux_lem_10398 hs hsub) hy.1 hz.1 hy.2 hz.2⟩

theorem le_of_nnreal_lem_106 (hy : h.AuxNs1526 y) (a : ℝ≥0) : h.aux_decl_136 (y.aux_decl_133 a) ≤ h.aux_decl_136 y := by
  unfold Ext.aux_decl_136
  rw [neg_le_neg_iff]
  refine integral_mono (integrable_lem_16 h hy) (integrable_lem_16 h (of_nnreal_lem_326 h a hy)) fun b => ?_
  simp only [aux_sym_6440.aux_sym_7525]
  split_ifs
  · rw [h.aux_eq_zero_lem_958]; exact h.aux_le_lem_6387 _ (hy.2 b)
  · exact le_rfl
  · rw [h.aux_eq_zero_lem_1971]; exact h.aux_le_lem_6387 _ (hy.2 b)

theorem aux_lem_9704 (hy : h.AuxNs1526 y) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ ∈ Set.Ico 0 δ, h.aux_decl_136 (y.aux_decl_82 δ θ hδ) ≤ h.aux_decl_136 y := by
  obtain ⟨θ, hθ, hle⟩ := aux_sym_6440.integral_le_lem_40 hy.1 hδ (fun S => -h.auxDef_6549 S) (by simp [h.aux_eq_zero_lem_1971])
    (by simp [h.aux_eq_zero_lem_958]) (fun a => neg_nonneg.2 (h.aux_le_lem_6387 _ (hy.2 a)))
  refine ⟨θ, hθ, ?_⟩
  simpa only [Ext.aux_decl_136, integral_neg, neg_le_neg_iff] using hle

theorem aux_eq_lem_14499 (c : ℝ) (y : h.W.M.F) : h.aux_decl_136 (y.aux_sym_366 c) = h.aux_decl_136 y := by
  simpa using eq_of_nnreal_lem_178 h 1 c y

theorem aux_lem_8872 (c : ℝ) (hy : h.AuxNs1526 y) : h.AuxNs1526 (y.aux_sym_366 c) := by
  simpa using aux_lem_6378 h 1 c hy

theorem aux_lem_24246 (g : aux_sym_4202 aux_sym_247) {R : ℝ} (hy : aux_sym_740 y R) : aux_sym_740 (h.W.aux_sym_192 g y) R := by
  refine ⟨by rw [h.W.aux_sym_4406, hy.1]; simp, fun a ha => by rw [h.W.aux_sym_4406, hy.2 a ha]; simp⟩

end Basic

section Rat
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {h : Ext L} {y z : h.W.M.F} {R B : ℝ}

theorem mono (hr : h.IsRat y R B) {R' B' : ℝ} (hR : R ≤ R') (hB : B ≤ B') : h.IsRat y R' B' := by
  exact ⟨hr.fin, hr.mean, hr.range.mono hR, hr.ht.trans hB⟩

theorem aux_sym_256 : h.IsRat 0 0 0 := by
  refine ⟨aux_lem_18671 h, aux_sym_6440.aux_sym_8397, ⟨by simp [aux_sym_6440.aux_sym_8603], fun a ha => ?_⟩, (aux_eq_zero_lem_2119 h).le⟩
  rw [aux_sym_6440.aux_sym_8603, if_neg (not_le.2 ha)]

theorem aux_sym_192 (hr : h.IsRat y R B) (g : aux_sym_4202 aux_sym_247) : h.IsRat (h.W.aux_sym_192 g y) R B := by
  refine ⟨aux_lem_31271 h g hr.fin, ?_, aux_lem_24246 h g hr.range, ?_⟩
  · rw [h.W.aux_eq_lem_14757]; exact hr.mean
  · rw [aux_eq_lem_13898 h g hr.fin]; exact hr.ht

theorem smul (hr : h.IsRat y R B) (c : ℝ≥0) : h.IsRat (c • y) (c * R) (c * B) := by
  refine ⟨by simpa using aux_lem_6378 h c 0 hr.fin, ?_, hr.range.smul c, ?_⟩
  · rw [aux_sym_6440.aux_sym_1080, hr.mean, mul_zero]
  · have e := eq_of_nnreal_lem_178 h c 0 y
    rw [aux_sym_6440.aux_eq_lem_6083] at e
    rw [e]
    exact mul_le_mul_of_nonneg_left hr.ht c.2

theorem aux_sym_2728 (hy : h.AuxNs1526 y) (hR : aux_sym_740 y R) : h.IsRat y.aux_sym_2728 (R + |y.aux_sym_181|) (h.aux_decl_136 y) := by
  have hr := hR.aux_sym_366 (-y.aux_sym_181)
  rw [abs_neg] at hr
  exact ⟨aux_lem_8872 h _ hy, aux_sym_6440.aux_eq_zero_lem_991 (aux_sym_1852 h) y, hr, (aux_eq_lem_14499 h _ y).le⟩

theorem aux_decl_133 (hr : h.IsRat y R B) (a : ℝ≥0) : h.IsRat (y.aux_decl_133 a).aux_sym_2728 (a + |(y.aux_decl_133 a).aux_sym_181|) B := by
  exact mono (aux_sym_2728 (of_nnreal_lem_326 h a hr.fin) (of_nnreal_lem_88 a y)) le_rfl ((le_of_nnreal_lem_106 h hr.fin a).trans hr.ht)

theorem aux_decl_82 (hr : h.IsRat y R B) {δ R' : ℝ} (hδ : 0 < δ) (hR : R + 2 * δ ≤ R') :
    ∃ w, h.AuxNs1526 w ∧ auxDef_4865 w δ R' ∧ h.aux_decl_136 w ≤ B ∧ dist w y ≤ 2 * δ ∧ |w.aux_sym_181| ≤ 2 * δ := by
  obtain ⟨θ, hθ, hle⟩ := aux_lem_9704 h hr.fin hδ
  have hm := aux_sym_1852 h
  have hW : y.AuxNs381 R := ⟨fun a ha => by
    have e := y.anti ha
    rw [hr.range.1] at e
    exact top_unique e, hr.range.2⟩
  have hM := aux_sym_6440.aux_lem_19094 hδ hW hθ
  set r := y.aux_decl_82 δ θ hδ
  refine ⟨r.aux_sym_366 (-θ), aux_lem_8872 h _ (aux_lem_24330 h hδ hr.fin), ⟨hM.1, ?_⟩, ?_, ?_, ?_⟩
  · exact aux_sym_740.mono ⟨hM.2.1, hM.2.2⟩ hR
  · rw [aux_eq_lem_14499]; exact hle.trans hr.ht
  · have d1 := AuxNs6010.dist_le_lem_103 r (-θ) 0
    have d2 := aux_sym_6440.dist_le_lem_299 hδ y (θ := θ)
    rw [aux_sym_6440.aux_eq_lem_6083, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle (r.aux_sym_366 (-θ)) r y
    rw [dist_comm r y] at this
    have h_step_23956 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    linarith
  · have d1 := AuxNs6010.dist_le_lem_103 r (-θ) 0
    have d2 := aux_sym_6440.dist_le_lem_299 hδ y (θ := θ)
    rw [aux_sym_6440.aux_eq_lem_6083, hm, Real.sqrt_one, mul_one] at d1
    rw [hm, Real.sqrt_one, mul_one] at d2
    have := dist_triangle (r.aux_sym_366 (-θ)) r y
    rw [dist_comm r y] at this
    have h_step_23956 : |-θ - 0| ≤ δ := by rw [sub_zero, abs_neg, abs_of_nonneg hθ.1]; exact hθ.2.le
    have e := aux_sym_6440.dist_le_lem_339 hm (r.aux_sym_366 (-θ)) y
    rw [hr.mean, sub_zero] at e
    linarith

end Rat

end aux_sym_9833.Field.MeasureIntegrableNs25
