module
public import Proofs.Measure.MeasurableMeasureIntegrableLe80
public import Proofs.Polynomial.PolyZmodPrime9
public import Proofs.Measure.MeasurableMeasureIntegrable176
public import Proofs.Measure.MeasurableMeasureLinIndep2
public import Proofs.Measure.MeasureFilterDistEq13

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_9833.AuxNs5807
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs5099

variable {p : ℕ} [Fact p.Prime]

def nnrealIndicatorDef_9 (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (f μ : ℝ)}.indicator f

def nnrealIndicatorDef (k : ℕ) (f : ℝ → ℝ≥0) : ℝ → ℝ≥0 := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ.indicator f

theorem measurable_le_of_nnreal_lem_3 (k : ℕ) {f : ℝ → ℝ≥0} (hf : Measurable f) :
    MeasurableSet {μ : ℝ | 2 * μ ≤ k * (f μ : ℝ)} :=
  measurableSet_le (measurable_const.mul measurable_id) (measurable_const.mul hf.coe_nnreal_real)

theorem of_nnreal_lem_352 (k : ℕ) {f : ℝ → ℝ≥0} (hf : aux_sym_5666 p f) : aux_sym_5666 p (nnrealIndicatorDef_9 k f) :=
  hf.aux_decl_155 (measurable_le_of_nnreal_lem_3 k hf.1)

theorem of_nnreal_lem_479 (k : ℕ) {f : ℝ → ℝ≥0} (hf : aux_sym_5666 p f) : aux_sym_5666 p (nnrealIndicatorDef k f) :=
  hf.aux_decl_155 (measurable_le_of_nnreal_lem_3 k hf.1).compl

theorem eq_of_nnreal_lem_121 (k : ℕ) (f : ℝ → ℝ≥0) : nnrealIndicatorDef_9 k f + nnrealIndicatorDef k f = f := by
  funext μ
  simp only [Pi.add_apply, nnrealIndicatorDef_9, nnrealIndicatorDef]
  exact Set.indicator_self_add_compl_apply _ _ _

theorem eq_zero_of_nnreal_lem_50 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) : nnrealIndicatorDef_9 k f μ * nnrealIndicatorDef k f μ = 0 := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [nnrealIndicatorDef_9, nnrealIndicatorDef, h]

theorem eq_of_nnreal_lem_89 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    nnreal_aux_2 k f μ = nnreal_aux_2 k (nnrealIndicatorDef_9 k f) μ + nnreal_aux_2 k (nnrealIndicatorDef k f) μ := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [nnrealIndicatorDef_9, nnrealIndicatorDef, h, nnreal_aux_2]

theorem eq_of_nnreal_lem_32 (k : ℕ) (f : ℝ → ℝ≥0) (μ : ℝ) :
    (f - nnreal_aux_2 k f) μ = (nnrealIndicatorDef_9 k f - nnreal_aux_2 k (nnrealIndicatorDef_9 k f)) μ + (nnrealIndicatorDef k f - nnreal_aux_2 k (nnrealIndicatorDef k f)) μ := by
  by_cases h : 2 * μ ≤ k * (f μ : ℝ) <;> simp [nnrealIndicatorDef_9, nnrealIndicatorDef, h, nnreal_aux_2]


theorem integral_le_lem_22 {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) {g : ℝ → ℝ} {C : ℝ} (h0 : ∀ μ, 0 ≤ g μ)
    (h : ∀ μ ∈ Set.Ico (1 : ℝ) p, g μ ≤ C) : ∫ μ, g μ ∂B.m ≤ C * B.m.real Set.univ := by
  have hle := integral_mono_of_nonneg (Filter.Eventually.of_forall h0) (integrable_const C)
    ((aux_mem_lem_1392 (AuxNs857.aux_eq_zero_lem_292 B)).mono fun μ hμ => h μ hμ)
  simpa [integral_const, mul_comm] using hle

theorem dist_le_lem_77 {X' : Type*} [MetricSpace X'] [Zero X'] {x : X'} {X L : ℝ} (hX : 0 ≤ X)
    (h : dist x 0 ^ 2 ≤ X ^ 2 * L) : dist x 0 ≤ X * √L := by
  calc dist x 0 = √(dist x 0 ^ 2) := (Real.sqrt_sq dist_nonneg).symm
    _ ≤ √(X ^ 2 * L) := Real.sqrt_le_sqrt h
    _ = X * √L := by rw [Real.sqrt_mul (sq_nonneg X), Real.sqrt_sq hX]

section AuxNs857
variable {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M)

theorem aux_eq_lem_10162 : zmodDef_303 p (e p 0) (e p 1) = zmodDef_275 := by
  funext v
  cases v <;> rfl

theorem lin_indep_zmod_lem : LinearIndependent (ZMod p) ![e p 0, e p 1] := by
  have h := lin_indep_zmod_lem_14 (p := p) (s := ((0 : ZMod p) : OnePoint (ZMod p))) (t := OnePoint.infty)
    (OnePoint.coe_ne_infty 0)
  simpa [zmodDef_275] using h

theorem nnreal_card_eq_of_zmod_lem_2 (N : Finset (OnePoint (ZMod p))) (hk : N.card ≠ 0) (s : ZMod p) {f : ℝ → ℝ≥0}
    (hf : aux_sym_5666 p f) (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) :
    aux_sym_312 p N (aux_sym_378 B (nnrealIndicatorDef_9 N.card f)) s = (N.card : ℝ≥0) • (aux_sym_378 B (nnreal_aux_2 N.card (nnrealIndicatorDef_9 N.card f)) s ⊞₂
      aux_sym_378 B (nnrealIndicatorDef_9 N.card f - nnreal_aux_2 N.card (nnrealIndicatorDef_9 N.card f)) OnePoint.infty) := by
  set k := N.card with h_step_4589
  have aux_sym_6142 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  have h_step_17142 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero hk)
  have hd := lin_indep_zmod_lem (p := p)
  have h1 := of_nnreal_lem_352 k hf
  have he1 := of_nnreal_lem_131 k h1
  have hr1 := of_nnreal_lem_144 k h1
  have h_step_28198 : ∀ μ ∈ Set.Ico (1 : ℝ) p, nnrealIndicatorDef_9 k f μ = 0 ∨
      2 * μ ≤ k * (nnrealIndicatorDef_9 k f μ : ℝ) ∧ (nnrealIndicatorDef_9 k f μ : ℝ) ≤ μ := by
    intro μ hμ
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · right
      have hb : nnrealIndicatorDef_9 k f μ = f μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
      rw [hb]
      exact ⟨h, hfμ μ hμ⟩
    · left
      exact Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
  have hc := AuxNs857.card_indicator_ne_zero_of_zmod_lem B hd h1 N h_step_28198 (s := (s : OnePoint (ZMod p)))
    (t := OnePoint.infty) (OnePoint.coe_ne_infty s)
  rw [aux_eq_lem_10162] at hc
  refine hc.trans ?_
  rw [aux_sym_7451, ← AuxNs857.aux_sym_3689 B he1 _ (ne_zero_of_zmod_lem_21 _), ← AuxNs857.aux_sym_3689 B hr1 _ (ne_zero_of_zmod_lem_21 _)]
  have h_step_34892 : ∀ μ, 0 < μ → 2 * μ ≤ k * (f μ : ℝ) →
      nnrealIndicatorDef_9 k f μ = f μ ∧ (nnreal_aux_2 k (nnrealIndicatorDef_9 k f) μ : ℝ) = f μ - μ / k ∧ (μ : ℝ) ≤ k * (f μ : ℝ) := by
    intro μ hμ h
    have hb : nnrealIndicatorDef_9 k f μ = f μ := Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
    refine ⟨hb, ?_, by linarith⟩
    have h2 : μ / k ≤ (f μ : ℝ) / 2 := by
      rw [div_le_div_iff₀ h_step_17142 two_pos]
      linarith
    have hle : Real.toNNReal μ / k ≤ f μ := by
      rw [← NNReal.coe_le_coe]
      push_cast [Real.coe_toNNReal _ hμ.le]
      linarith [(f μ).2]
    simp only [nnreal_aux_2, hb]
    rw [NNReal.coe_max, NNReal.coe_sub hle]
    push_cast [Real.coe_toNNReal _ hμ.le]
    exact max_eq_left (by linarith)
  have h_step_41736 : ∀ μ, ¬ 2 * μ ≤ k * (f μ : ℝ) → nnrealIndicatorDef_9 k f μ = 0 :=
    fun μ h => Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}) h f
  congr 1
  · refine aux_eq_lem_8159 B (h1.smul _ |>.aux_sym_60 measurable_real_toNNReal) (he1.smul _) (ne_zero_of_zmod_lem_21 _) fun μ hμ => ?_
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · obtain ⟨hb, he, hl⟩ := h_step_34892 μ hμ0 h
      apply NNReal.eq
      have hle : Real.toNNReal μ ≤ (k : ℝ≥0) * nnrealIndicatorDef_9 k f μ := by
        rw [← NNReal.coe_le_coe, hb]
        push_cast [Real.coe_toNNReal _ hμ0.le]
        exact hl
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      rw [NNReal.coe_sub hle]
      push_cast [Real.coe_toNNReal _ hμ0.le]
      rw [he, hb]
      field_simp
    · have hb := h_step_41736 μ h
      simp [hb, nnreal_aux_2]
  · refine aux_eq_lem_8159 B ((aux_sym_5666.aux_decl_6).aux_decl_155 ?_) (hr1.smul _) (ne_zero_of_zmod_lem_21 _) fun μ hμ => ?_
    · exact (h1.1 (measurableSet_singleton 0)).compl
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · obtain ⟨hb, he, hl⟩ := h_step_34892 μ hμ0 h
      have aux_sym_706 : nnrealIndicatorDef_9 k f μ ≠ 0 := by
        rw [hb]
        intro h0
        rw [h0] at h
        simp at h
        linarith
      apply NNReal.eq
      have hle : nnreal_aux_2 k (nnrealIndicatorDef_9 k f) μ ≤ nnrealIndicatorDef_9 k f μ := aux_sym_9584 k _ μ
      rw [Set.indicator_of_mem (show μ ∈ {μ | nnrealIndicatorDef_9 k f μ ≠ 0} from aux_sym_706)]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      push_cast [NNReal.coe_sub hle, Real.coe_toNNReal _ hμ0.le]
      rw [he, hb]
      field_simp
      ring
    · have hb := h_step_41736 μ h
      simp [hb, nnreal_aux_2]

theorem dist_log_le_of_zmod_lem_16 (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : aux_sym_5666 p f) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_step_28272 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (aux_sym_312 p N (aux_sym_378 B (nnrealIndicatorDef N.card f)) s) ((N.card : ℝ≥0) • (aux_sym_378 B (nnreal_aux_2 N.card (nnrealIndicatorDef N.card f)) s ⊞₂
      aux_sym_378 B (nnrealIndicatorDef N.card f - nnreal_aux_2 N.card (nnrealIndicatorDef N.card f)) OnePoint.infty)) ≤
      2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card with h_step_4589
  have aux_sym_6142 : k ≠ 0 := by omega
  have h_step_17142 : (0 : ℝ) < k := Nat.cast_pos.2 (Nat.pos_of_ne_zero aux_sym_6142)
  have h2 : aux_sym_5666 p (nnrealIndicatorDef k f) := of_nnreal_lem_479 k hf
  set f₂ := nnrealIndicatorDef k f with h_step_5633
  have h_step_17833 := aux_sym_1605 N (s : OnePoint (ZMod p)) h2
  set σ := aux_decl_308 N (s : OnePoint (ZMod p)) f₂
  set a := hom (aux_sym_363 N) f₂ with h_step_39045
  set b : OnePoint (ZMod p) → ℝ → ℝ≥0 := fun t => hom (aux_sym_10411 N (s : OnePoint (ZMod p)) t) f₂ with h_step_48490
  set h₂ : ℝ → ℝ≥0 := (1 / 2 : ℝ≥0) • f₂ with h_step_39016
  have hh₂ : aux_sym_5666 p h₂ := h2.smul _
  set g₂ : ℝ → ℝ≥0 := (k : ℝ≥0) • h₂ with h_step_9245
  have hg₂ : aux_sym_5666 p g₂ := hh₂.smul _
  set D : ℝ → ℝ≥0 := fun μ => aux_sym_10664 N (f₂ μ / Real.toNNReal μ) with h_step_7547
  set X : ℝ := hi * k / p with h_step_47152
  have hp0 : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hX : 0 ≤ X := by positivity
  have aux_sym_8036 : (s : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty s
  have aux_sym_4595 : ∀ μ, f₂ μ = 0 ∨ (f₂ μ = f μ ∧ (k : ℝ) * f μ < 2 * μ) := by
    intro μ
    by_cases h : 2 * μ ≤ k * (f μ : ℝ)
    · left
      exact Set.indicator_of_notMem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ) (by simpa using h) f
    · right
      exact ⟨Set.indicator_of_mem (s := {μ | 2 * μ ≤ k * (f μ : ℝ)}ᶜ) h f, by linarith [not_le.1 h]⟩
  have h_step_19628 : ∀ μ ∈ Set.Ico (1 : ℝ) p, μ * (D μ : ℝ) ≤ X := by
    intro μ hμ
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    by_cases hz : f₂ μ = 0
    · simp [h_step_7547, hz, aux_eq_zero_lem_1140, hX]
    obtain ⟨hfe, hlt⟩ := (aux_sym_4595 μ).resolve_left hz
    have h_step_23156 : μ ≤ hi := by
      by_contra hc
      exact hz (hfe.trans (h_step_28272 μ hμ (lt_of_not_ge hc)))
    have h_step_3982 : (N.card : ℝ) * ((f₂ μ / Real.toNNReal μ : ℝ≥0) : ℝ) ≤ 2 := by
      rw [nnreal_eq_lem_20 hμ0.le, hfe, ← mul_div_assoc, div_le_iff₀ hμ0]
      linarith
    have hD := aux_sym_9833.AuxNs257.card_le_of_nnreal_lem_15 N hk h_step_3982
    calc μ * (D μ : ℝ) ≤ hi * ((N.card : ℝ) / p) :=
          mul_le_mul h_step_23156 hD (D μ).2 hhi
      _ = X := by rw [h_step_47152]; ring
  have h_step_46850 : ∀ μ ∈ Set.Ico (1 : ℝ) p, 0 ≤ μ * (D μ : ℝ) := fun μ hμ =>
    mul_nonneg (zero_le_one.trans hμ.1) (D μ).2
  have hale : ∀ μ, a μ ≤ g₂ μ := by
    intro μ
    rcases le_or_gt μ 0 with hμ | hμ
    · simp [h_step_39045, hom, Real.toNNReal_of_nonpos hμ]
    rw [← NNReal.coe_le_coe, h_step_39045, aux_eq_lem_5208 hμ.le, card_eq_of_nnreal_lem_3, nnreal_eq_lem_20 hμ.le]
    simp only [h_step_9245, h_step_39016, Pi.smul_apply, smul_eq_mul]
    push_cast
    have hD0 : (0 : ℝ) ≤ aux_sym_10664 N (f₂ μ / Real.toNNReal μ) := (aux_sym_10664 N _).2
    have : μ * (((k : ℝ) * (f₂ μ / μ) - aux_sym_10664 N (f₂ μ / Real.toNNReal μ)) / 2) =
        (k * f₂ μ - μ * aux_sym_10664 N (f₂ μ / Real.toNNReal μ)) / 2 := by field_simp
    rw [this]
    nlinarith [hμ]
  set c : ℝ → ℝ≥0 := g₂ - a with h_step_47321
  have hc : aux_sym_5666 p c := hg₂.aux_sym_60 h_step_17833.base.1
  have hac : a + c = g₂ := funext fun μ => add_tsub_cancel_of_le (hale μ)
  have h_step_35003 : ∀ μ ∈ Set.Ico (1 : ℝ) p, (c μ : ℝ) = μ * D μ / 2 := by
    intro μ hμ
    have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
    simp only [h_step_47321, Pi.sub_apply]
    rw [NNReal.coe_sub (hale μ), h_step_39045, aux_eq_lem_5208 hμ0.le, card_eq_of_nnreal_lem_3, nnreal_eq_lem_20 hμ0.le]
    simp only [h_step_9245, h_step_39016, h_step_7547, Pi.smul_apply, smul_eq_mul]
    push_cast
    field_simp
    ring
  have h_step_28468 : AuxNs1035 σ a (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) :=
    ⟨h_step_17833.base, fun _ => aux_sym_5666.const 0, fun t μ h => (h rfl).elim⟩
  have h_step_22453 : AuxNs1035 σ (0 : ℝ → ℝ≥0) b := ⟨aux_sym_5666.const 0, h_step_17833.aux_sym_10411, h_step_17833.supp⟩
  have h_step_20893 : AuxNs1035 σ c (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) :=
    ⟨hc, fun _ => aux_sym_5666.const 0, fun t μ h => (h rfl).elim⟩
  have h_step_38772 : field B a b = field B a 0 ⊞₂ field B 0 b := by
    have h := AuxNs1035.aux_eq_lem_14424 B h_step_28468 h_step_22453
    simpa using h
  have h_step_55597 : field B g₂ 0 = field B a 0 ⊞₂ field B c 0 := by
    have h := AuxNs1035.aux_eq_lem_14424 B h_step_28468 h_step_20893
    rwa [hac, add_zero] at h
  have hV : field B g₂ 0 = V B g₂ := by
    unfold field
    have hz : (aux_sym_4518 Finset.univ fun t => aux_sym_378 B ((0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t) t) = 0 :=
      AuxNs2796.eq_zero_of_finset_lem_6 fun t _ => aux_eq_zero_lem_1164 B (aux_sym_5666.const 0) (ne_zero_of_zmod_lem_21 t) (fun _ _ => rfl)
    rw [hz, aux_sym_4274]
  have hT : (k : ℝ≥0) • (aux_sym_378 B (nnreal_aux_2 k f₂) s ⊞₂ aux_sym_378 B (f₂ - nnreal_aux_2 k f₂) OnePoint.infty) = V B g₂ := by
    have aux_sym_1515 : ∀ μ, nnreal_aux_2 k f₂ μ = h₂ μ ∧ (f₂ - nnreal_aux_2 k f₂) μ = h₂ μ := by
      intro μ
      rcases aux_sym_4595 μ with h0 | ⟨hfe, hlt⟩
      · simp [nnreal_aux_2, h0, h_step_39016]
      have hμ0 : 0 ≤ μ := by
        by_contra hn
        push_neg at hn
        nlinarith [mul_nonneg h_step_17142.le (f μ).2]
      have hle : f₂ μ - Real.toNNReal μ / k ≤ f₂ μ / 2 := by
        rw [tsub_le_iff_right, ← NNReal.coe_le_coe]
        push_cast [Real.coe_toNNReal _ hμ0]
        rw [hfe]
        have : (f μ : ℝ) / 2 ≤ μ / k := by
          rw [div_le_div_iff₀ two_pos h_step_17142]
          linarith
        linarith
      have he : nnreal_aux_2 k f₂ μ = f₂ μ / 2 := by
        simp only [nnreal_aux_2]
        exact max_eq_right hle
      refine ⟨by rw [he]; simp [h_step_39016, div_eq_inv_mul], ?_⟩
      rw [Pi.sub_apply, he]
      apply NNReal.eq
      rw [NNReal.coe_sub (half_le_self (f₂ μ).2)]
      simp [h_step_39016]
      ring
    have e1 : aux_sym_378 B (nnreal_aux_2 k f₂) s = aux_sym_378 B h₂ s :=
      aux_eq_lem_8159 B (of_nnreal_lem_131 k h2) hh₂ (ne_zero_of_zmod_lem_21 _) fun μ _ => (aux_sym_1515 μ).1
    have e2 : aux_sym_378 B (f₂ - nnreal_aux_2 k f₂) OnePoint.infty = aux_sym_378 B h₂ OnePoint.infty :=
      aux_eq_lem_8159 B (of_nnreal_lem_144 k h2) hh₂ (ne_zero_of_zmod_lem_21 _) fun μ _ => (aux_sym_1515 μ).2
    rw [e1, e2, aux_sym_7451, ← AuxNs857.aux_sym_3689 B hh₂ _ (ne_zero_of_zmod_lem_21 _),
      ← AuxNs857.aux_sym_3689 B hh₂ _ (ne_zero_of_zmod_lem_21 _)]
    exact ((aux_eq_lem_14929 B hg₂ aux_sym_8036).1).symm
  have hL : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  have hn1 : dist (field B 0 b) 0 ≤ X * √(Real.log p) := by
    apply dist_le_lem_77 hX
    have hsq := AuxNs1035.integral_eq_lem_52 B h_step_22453
    unfold aux_sym_2804 at hsq
    rw [hsq, ← hm]
    refine integral_le_lem_22 B (fun μ => ?_) (fun μ hμ => ?_)
    · simp only [zmodNnrealSumDef]
      positivity
    · classical
      have hμ0 : 0 < μ := zero_lt_one.trans_le hμ.1
      have hsum : zmodNnrealSumDef ((0 : ℝ → ℝ≥0) μ) (fun t => b t μ) = (μ * D μ) ^ 2 := by
        have ht : ∀ t, ((b t μ : ℝ≥0) : ℝ) * b t μ =
            if aux_decl_26 N (f₂ μ / Real.toNNReal μ) (s : OnePoint (ZMod p)) = t then (μ * D μ) ^ 2 else 0 := by
          intro t
          simp only [h_step_48490, hom, aux_sym_10411, h_step_7547]
          split_ifs <;> push_cast [Real.coe_toNNReal _ hμ0.le] <;> ring
        simp only [zmodNnrealSumDef, Pi.zero_apply, NNReal.coe_zero, mul_zero, zero_mul, add_zero, zero_add]
        simp only [ht, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [hsum]
      exact pow_le_pow_left₀ (h_step_46850 μ hμ) (h_step_19628 μ hμ) 2
  have hn2 : dist (field B c 0) 0 ≤ X * √(Real.log p) := by
    apply dist_le_lem_77 hX
    have hsq := AuxNs1035.integral_eq_lem_52 B h_step_20893
    unfold aux_sym_2804 at hsq
    rw [hsq, ← hm]
    refine integral_le_lem_22 B (fun μ => ?_) (fun μ hμ => ?_)
    · simp only [zmodNnrealSumDef]
      positivity
    · have hden : zmodNnrealSumDef (c μ) (fun t => (0 : OnePoint (ZMod p) → ℝ → ℝ≥0) t μ) = 2 * (c μ : ℝ) ^ 2 := by
        simp [zmodNnrealSumDef, sq]
      rw [hden, h_step_35003 μ hμ]
      have h1 := h_step_46850 μ hμ
      have h2' := h_step_19628 μ hμ
      nlinarith
  rw [aux_eq_lem_11902 B N _ h2, hT]
  show dist (field B a b) (V B g₂) ≤ _
  rw [h_step_38772, ← hV, h_step_55597]
  calc dist (field B a 0 ⊞₂ field B 0 b) (field B a 0 ⊞₂ field B c 0)
      ≤ dist (field B a 0) (field B a 0) + dist (field B 0 b) (field B c 0) := dist_lem_19 _ _ _ _
    _ = dist (field B 0 b) (field B c 0) := by rw [dist_self, zero_add]
    _ ≤ dist (field B 0 b) 0 + dist (field B c 0) 0 := dist_triangle_right _ _ 0
    _ ≤ X * √(Real.log p) + X * √(Real.log p) := add_le_add hn1 hn2
    _ = 2 * N.card * hi * √(Real.log p) / p := by rw [h_step_47152]; ring

theorem dist_log_le_of_zmod_lem_6 (N : Finset (OnePoint (ZMod p))) (hk : 3 ≤ N.card) (s : ZMod p)
    (hm : B.m.real Set.univ = Real.log p) {f : ℝ → ℝ≥0} (hf : aux_sym_5666 p f)
    (hfμ : ∀ μ ∈ Set.Ico (1 : ℝ) p, (f μ : ℝ) ≤ μ) {hi : ℝ} (hhi : 0 ≤ hi)
    (h_step_28272 : ∀ μ ∈ Set.Ico (1 : ℝ) p, hi < μ → f μ = 0) :
    dist (aux_sym_312 p N (aux_sym_378 B f) s) ((N.card : ℝ≥0) • (aux_sym_378 B (nnreal_aux_2 N.card f) s ⊞₂
      aux_sym_378 B (f - nnreal_aux_2 N.card f) OnePoint.infty)) ≤ 2 * N.card * hi * √(Real.log p) / p := by
  set k := N.card with h_step_4589
  have hd := lin_indep_zmod_lem (p := p)
  have h1 := of_nnreal_lem_352 k hf
  have h2 := of_nnreal_lem_479 k hf
  have hsplit : aux_sym_312 p N (aux_sym_378 B f) s = aux_sym_312 p N (aux_sym_378 B (nnrealIndicatorDef_9 k f)) s ⊞₂ aux_sym_312 p N (aux_sym_378 B (nnrealIndicatorDef k f)) s := by
    have h := AuxNs857.of_zmod_nnreal_lem_56 B hd h1 h2 (eq_zero_of_nnreal_lem_50 k f) N s
    rw [eq_of_nnreal_lem_121, aux_eq_lem_10162] at h
    exact h
  have he1 := of_nnreal_lem_131 k h1
  have aux_sym_5187 := of_nnreal_lem_131 k h2
  have hr1 := of_nnreal_lem_144 k h1
  have aux_sym_4352 := of_nnreal_lem_144 k h2
  have aux_sym_8036 : (s : OnePoint (ZMod p)) ≠ OnePoint.infty := OnePoint.coe_ne_infty s
  have htarget : aux_sym_378 B (nnreal_aux_2 k f) s ⊞₂ aux_sym_378 B (f - nnreal_aux_2 k f) OnePoint.infty =
      (aux_sym_378 B (nnreal_aux_2 k (nnrealIndicatorDef_9 k f)) s ⊞₂ aux_sym_378 B (nnrealIndicatorDef_9 k f - nnreal_aux_2 k (nnrealIndicatorDef_9 k f)) OnePoint.infty) ⊞₂
        (aux_sym_378 B (nnreal_aux_2 k (nnrealIndicatorDef k f)) s ⊞₂ aux_sym_378 B (nnrealIndicatorDef k f - nnreal_aux_2 k (nnrealIndicatorDef k f)) OnePoint.infty) := by
    rw [aux_lem_28830 B he1 hr1 aux_sym_5187 aux_sym_4352 aux_sym_8036]
    congr 1
    · exact aux_eq_lem_8159 B (of_nnreal_lem_131 k hf) (he1.add aux_sym_5187) (ne_zero_of_zmod_lem_21 _)
        fun μ _ => eq_of_nnreal_lem_89 k f μ
    · exact aux_eq_lem_8159 B (of_nnreal_lem_144 k hf) (hr1.add aux_sym_4352) (ne_zero_of_zmod_lem_21 _)
        fun μ _ => eq_of_nnreal_lem_32 k f μ
  rw [hsplit, htarget, aux_sym_7451, nnreal_card_eq_of_zmod_lem_2 B N (by omega) s hf hfμ]
  calc _ ≤ dist ((k : ℝ≥0) • (aux_sym_378 B (nnreal_aux_2 k (nnrealIndicatorDef_9 k f)) s ⊞₂
          aux_sym_378 B (nnrealIndicatorDef_9 k f - nnreal_aux_2 k (nnrealIndicatorDef_9 k f)) OnePoint.infty))
        ((k : ℝ≥0) • (aux_sym_378 B (nnreal_aux_2 k (nnrealIndicatorDef_9 k f)) s ⊞₂
          aux_sym_378 B (nnrealIndicatorDef_9 k f - nnreal_aux_2 k (nnrealIndicatorDef_9 k f)) OnePoint.infty)) +
        dist (aux_sym_312 p N (aux_sym_378 B (nnrealIndicatorDef k f)) s) ((k : ℝ≥0) • (aux_sym_378 B (nnreal_aux_2 k (nnrealIndicatorDef k f)) s ⊞₂
          aux_sym_378 B (nnrealIndicatorDef k f - nnreal_aux_2 k (nnrealIndicatorDef k f)) OnePoint.infty)) := dist_lem_19 _ _ _ _
    _ ≤ _ := by
      rw [dist_self, zero_add]
      exact dist_log_le_of_zmod_lem_16 B N hk s hm hf hhi h_step_28272

end AuxNs857

end aux_sym_9833.AuxNs5807
