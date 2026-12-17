module

public import Proofs.Measure.MeasurableMeasureZmod41
public import Proofs.Measure.MeasurableMeasurePrime9
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureZmod36
public import Proofs.Measure.MeasurableMeasureNnreal3
public import Proofs.Measure.MeasurableMeasureZmod39
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Measure.MeasureFilterDistLe15
public import Proofs.Measure.MeasureLinIndepZmodEq2
public import Proofs.Measure.MeasureFinsetCard2
public import Proofs.Measure.MeasureZmodPrimeEq51

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs4689.AuxNs5876

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs214 aux_sym_10207.AuxNs4689

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r n : ℕ}
  {Z : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)}

private theorem of_nnreal_lem_121 {a b : ℕ → ℝ → ℝ≥0} (ha : aux_sym_9833.AuxNs5949 n a) (hb : aux_sym_9833.AuxNs5949 n b) :
    aux_sym_9833.AuxNs5949 n (a + b) := by
  obtain ⟨ham, ⟨aux_sym_7615, h_step_37978⟩, aux_sym_10627, hza⟩ := ha
  obtain ⟨aux_sym_4348, ⟨aux_sym_9057, h_step_16121⟩, hmb, hzb⟩ := hb
  refine ⟨fun m => (ham m).add (aux_sym_4348 m), ⟨aux_sym_7615 + aux_sym_9057, fun m μ => add_le_add (h_step_37978 m μ) (h_step_16121 m μ)⟩,
    fun m μ => add_le_add (aux_sym_10627 m μ) (hmb m μ), fun m hm => ?_⟩
  rw [Pi.add_apply, hza m hm, hzb m hm, add_zero]

private theorem aux_lem_28691 : auxDef_3059 n (0 : aux_decl_584 r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

private theorem sum_of_list_lem_3 {κ : Type} (l : List κ) (m : κ → aux_decl_584 r) (hm : ∀ k, auxDef_3059 n (m k)) :
    auxDef_3059 n (l.map m).sum := by
  induction l with
  | nil => exact aux_lem_28691
  | cons k l ih => exact fun i => of_nnreal_lem_121 (hm k i) (ih i)

private theorem eq_zero_of_zmod_lem_14 {Z' : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hZ' : AuxNs2909 Z') (v : AuxNs269) :
    zmodDef_159 S n (0 : aux_decl_584 r) Z' v = 0 := by
  have h0 : (0 : aux_decl_584 r) = (0 : ℝ≥0) • (0 : aux_decl_584 r) := (_root_.zero_smul ℝ≥0 (0 : aux_decl_584 r)).symm
  rw [h0, eq_of_nnreal_lem_439 S aux_lem_28691 0 hZ' v, aux_sym_10020.nnreal_eq_zero_lem_2]

private theorem sum_eq_of_zmod_list_lem {Z' : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hZ' : AuxNs2909 Z') {κ : Type}
    (l : List κ) (m : κ → aux_decl_584 r) (hm : ∀ k, auxDef_3059 n (m k)) (hc : ∀ k i, m k i = m k 0) (v : AuxNs269)
    (u : κ → AuxNs269) :
    zmodDef_159 S n (l.map m).sum Z' v = (l.map fun k => zmodDef_159 S n (m k) Z' (u k)).foldr (· ⊞₂ ·) 0 := by
  induction l with
  | nil => simpa using eq_zero_of_zmod_lem_14 S hZ' v
  | cons k l ih =>
    simp only [List.map_cons, List.sum_cons, List.foldr_cons]
    rw [aux_eq_lem_12746 S (hm k) (sum_of_list_lem_3 l m hm) hZ' v, ih, aux_eq_lem_16253 S (hm k) (hc k) hZ' v,
      aux_eq_lem_16253 S (hm k) (hc k) hZ' (u k)]

private theorem of_zmod_lem_40 {Z' : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} {I J : Set ℝ} (hIJ : I ⊆ J)
    {x : W.M.F} (hx : AuxInd (zmodDef_283 S n Z' I) x) : AuxInd (zmodDef_283 S n Z' J) x := by
  induction hx with
  | pt h =>
    obtain ⟨t, v, ht, hI, rfl⟩ := h
    exact AuxInd.pt ⟨t, v, ht, fun i j μ hμ => hI i j μ fun h => hμ (hIJ h), rfl⟩
  | box _ _ ihx ihy => exact AuxInd.box ihx ihy

private theorem of_zmod_list_lem {Z' : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (hZ' : AuxNs2909 Z') {I : Set ℝ}
    (l : List W.M.F) (hl : ∀ x ∈ l, AuxInd (zmodDef_283 S n Z' I) x) :
    AuxInd (zmodDef_283 S n Z' I) (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact AuxInd.pt ⟨0, none, aux_lem_28691, fun _ _ _ _ => rfl, (eq_zero_of_zmod_lem_14 S hZ' none).symm⟩
  | cons x l ih =>
    exact AuxInd.box (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem of_list_lem_9 {Γ : Type} {Z' : aux_sym_1797 → Γ} (l : List W.M.F) (hl : ∀ x ∈ l, aux_sym_34 Z' x) :
    aux_sym_34 Z' (l.foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact AuxNs423.aux_sym_10174 Z'
  | cons x l ih =>
    exact AuxNs5947.aux_sym_459 (hl x List.mem_cons_self) (ih fun y hy => hl y (List.mem_cons_of_mem x hy))

private theorem aux_lem_23597 (a : ℝ) (B : Set ℝ) {e e' : ℕ} (aux_sym_8036 : e ≠ e') :
    Disjoint (auxDef_12375 a B e) (auxDef_12375 a B e') := by
  rw [Set.disjoint_left]
  intro μ h h'
  have h1 : |a - e * μ| < μ / 3 := h.2
  have h2 : |a - e' * μ| < μ / 3 := h'.2
  obtain ⟨h1l, h1r⟩ := abs_lt.mp h1
  obtain ⟨h_step_7046, h_step_27763⟩ := abs_lt.mp h2
  have hμ : 0 < μ := by linarith
  rcases Nat.lt_or_gt_of_ne aux_sym_8036 with hl | hl
  · have hc : (e : ℝ) + 1 ≤ e' := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right hc hμ.le
    linarith
  · have hc : (e' : ℝ) + 1 ≤ e := by exact_mod_cast hl
    have := mul_le_mul_of_nonneg_right hc hμ.le
    linarith

theorem of_zmod_lem_98 (hW : aux_sym_9833.auxDef_5356) (hn : 1 ≤ n) (L : NnrealStruct2 p n) {B : Set ℝ} (hB : measurableDef L B)
    {aux_sym_5046 : aux_decl_584 r} (h_step_13727 : auxDef_3059 n aux_sym_5046) (h_step_22929 : ∀ i j μ, μ ∉ auxDef_1974 L.a → aux_sym_5046 i j μ = aux_sym_5046 0 j μ)
    {Z₁ : aux_sym_1797 → Fin (r + 1) → ZMod (p ^ n)} (h_step_50207 : AuxNs2909 fun ω => (Z ω, Z₁ ω)) (s : AuxNs269) (u : ℕ → AuxNs269) :
    zmodDef_156 S L B Z s u ⊞₂ zmodDef_159 S n aux_sym_5046 Z₁ s =
      ((zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s ⊞₂ zmodDef_159 S n (indicatorDef_2 (auxDef_1974 L.a) aux_sym_5046) Z₁ s) ⊞₂
          aux_sym_4518 (finsetDef_406 L.a L.lo) (fun e => zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e) ⊞₂
            zmodDef_159 S n (indicatorDef_2 (auxDef_12375 L.a B e) aux_sym_5046) Z₁ (u e))) ⊞₂
        (zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s ⊞₂ zmodDef_159 S n (indicatorDef_2 (iUnionDef_2 L.a L.lo B) aux_sym_5046) Z₁ s) := by
  classical
  have aux_sym_6184 : MeasurableSet B := hB.1
  have h_step_36164 : AuxNs2909 Z₁ := h_step_50207.snd
  have aux_sym_5944 : AuxNs2909 Z := h_step_50207.aux_decl_90
  have hI : Indep Z₁ Z := (AuxNs2909.aux_lem_150 h_step_50207).symm
  set E := finsetDef_406 L.a L.lo with hE
  have h_step_14736 : MeasurableSet (⋃ e ∈ E, auxDef_12375 L.a B e) :=
    Finset.measurableSet_biUnion _ fun e _ => measurable_lem_78 aux_sym_6184 e
  have h_step_22721 : MeasurableSet (auxDef_1974 L.a) := measurable_lem_5 _
  have h_step_51115 : MeasurableSet (iUnionDef_2 L.a L.lo B) := measurable_lem_48 aux_sym_6184
  have h_step_5967 : Disjoint (auxDef_1974 L.a) (⋃ e ∈ E, auxDef_12375 L.a B e) := by
    rw [Set.disjoint_left]
    intro μ h1 h2
    simp only [Set.mem_iUnion] at h2
    obtain ⟨e, _, he⟩ := h2
    exact he.1.2 h1
  have h_step_29749 : auxDef_3059 n (indicatorDef_2 (auxDef_1974 L.a) aux_sym_5046) := of_measurable_lem_37 h_step_22721 h_step_13727
  have hMU : auxDef_3059 n (indicatorDef_2 (⋃ e ∈ E, auxDef_12375 L.a B e) aux_sym_5046) := of_measurable_lem_37 h_step_14736 h_step_13727
  have h_step_14710 : ∀ e, auxDef_3059 n (indicatorDef_2 (auxDef_12375 L.a B e) aux_sym_5046) := fun e => of_measurable_lem_37 (measurable_lem_78 aux_sym_6184 e) h_step_13727
  have hMr : auxDef_3059 n (indicatorDef_2 (iUnionDef_2 L.a L.lo B) aux_sym_5046) := of_measurable_lem_37 h_step_51115 h_step_13727
  have h_step_25167 : auxDef_3059 n (indicatorDef_2 (auxDef_1974 L.a) aux_sym_5046 + indicatorDef_2 (⋃ e ∈ E, auxDef_12375 L.a B e) aux_sym_5046) :=
    fun i => of_nnreal_lem_121 (h_step_29749 i) (hMU i)
  have h_step_18263 : ∀ e (i : Fin (r + 1)), indicatorDef_2 (auxDef_12375 L.a B e) aux_sym_5046 i = indicatorDef_2 (auxDef_12375 L.a B e) aux_sym_5046 0 := by
    intro e i
    funext j μ
    simp only [indicatorDef_2]
    by_cases h : μ ∈ auxDef_12375 L.a B e
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      exact h_step_22929 i j μ h.1.2
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
  have aux_sym_11019 : aux_sym_5046 = indicatorDef_2 (auxDef_1974 L.a) aux_sym_5046 + indicatorDef_2 (⋃ e ∈ E, auxDef_12375 L.a B e) aux_sym_5046 + indicatorDef_2 (iUnionDef_2 L.a L.lo B) aux_sym_5046 := by
    funext i j μ
    simp only [Pi.add_apply, indicatorDef_2]
    show aux_sym_5046 i j μ = (auxDef_1974 L.a).indicator (aux_sym_5046 i j) μ + (⋃ e ∈ E, auxDef_12375 L.a B e).indicator (aux_sym_5046 i j) μ +
      (auxDef_1974 L.a ∪ ⋃ e ∈ E, auxDef_12375 L.a B e)ᶜ.indicator (aux_sym_5046 i j) μ
    by_cases h1 : μ ∈ auxDef_1974 L.a
    · have h2 : μ ∉ ⋃ e ∈ E, auxDef_12375 L.a B e := fun h => Set.disjoint_left.mp h_step_5967 h1 h
      rw [Set.indicator_of_mem h1, Set.indicator_of_notMem h2,
        Set.indicator_of_notMem (show μ ∉ (auxDef_1974 L.a ∪ ⋃ e ∈ E, auxDef_12375 L.a B e)ᶜ from fun h => h (Or.inl h1)),
        add_zero, add_zero]
    · by_cases h2 : μ ∈ ⋃ e ∈ E, auxDef_12375 L.a B e
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          Set.indicator_of_notMem (show μ ∉ (auxDef_1974 L.a ∪ ⋃ e ∈ E, auxDef_12375 L.a B e)ᶜ from fun h => h (Or.inr h2)),
          zero_add, add_zero]
      · rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2,
          Set.indicator_of_mem (show μ ∈ (auxDef_1974 L.a ∪ ⋃ e ∈ E, auxDef_12375 L.a B e)ᶜ from fun h => h.elim h1 h2),
          zero_add, zero_add]
  have h_step_20638 : indicatorDef_2 (⋃ e ∈ E, auxDef_12375 L.a B e) aux_sym_5046 = (E.toList.map fun e => indicatorDef_2 (auxDef_12375 L.a B e) aux_sym_5046).sum := by
    funext i j μ
    rw [Finset.sum_map_toList]
    simp only [Finset.sum_apply, indicatorDef_2]
    exact Finset.indicator_biUnion_apply E (fun e => auxDef_12375 L.a B e)
      (fun e _ e' _ aux_sym_8036 => aux_lem_23597 L.a B aux_sym_8036) μ
  have hM : zmodDef_159 S n aux_sym_5046 Z₁ s = (zmodDef_159 S n (indicatorDef_2 (auxDef_1974 L.a) aux_sym_5046) Z₁ s ⊞₂
      zmodDef_159 S n (indicatorDef_2 (⋃ e ∈ E, auxDef_12375 L.a B e) aux_sym_5046) Z₁ s) ⊞₂ zmodDef_159 S n (indicatorDef_2 (iUnionDef_2 L.a L.lo B) aux_sym_5046) Z₁ s := by
    calc zmodDef_159 S n aux_sym_5046 Z₁ s
        = zmodDef_159 S n (indicatorDef_2 (auxDef_1974 L.a) aux_sym_5046 + indicatorDef_2 (⋃ e ∈ E, auxDef_12375 L.a B e) aux_sym_5046 + indicatorDef_2 (iUnionDef_2 L.a L.lo B) aux_sym_5046) Z₁ s :=
          congrArg (fun t : aux_decl_584 r => zmodDef_159 S n t Z₁ s) aux_sym_11019
      _ = _ := by rw [aux_eq_lem_12746 S h_step_25167 hMr h_step_36164 s, aux_eq_lem_12746 S h_step_29749 hMU h_step_36164 s]
  have h_step_45017 : zmodDef_159 S n (indicatorDef_2 (auxDef_1974 L.a) aux_sym_5046) Z₁ s ⊞₂ zmodDef_159 S n (indicatorDef_2 (⋃ e ∈ E, auxDef_12375 L.a B e) aux_sym_5046) Z₁ s =
      zmodDef_159 S n (indicatorDef_2 (auxDef_1974 L.a) aux_sym_5046 + indicatorDef_2 (⋃ e ∈ E, auxDef_12375 L.a B e) aux_sym_5046) Z₁ s :=
    (aux_eq_lem_12746 S h_step_29749 hMU h_step_36164 s).symm
  have h_step_1791 : zmodDef_159 S n (indicatorDef_2 (⋃ e ∈ E, auxDef_12375 L.a B e) aux_sym_5046) Z₁ s =
      aux_sym_4518 E (fun e => zmodDef_159 S n (indicatorDef_2 (auxDef_12375 L.a B e) aux_sym_5046) Z₁ (u e)) := by
    rw [h_step_20638, sum_eq_of_zmod_list_lem S h_step_36164 _ _ h_step_14710 h_step_18263 s u]
    rfl
  have h_step_1316 : aux_sym_34 Z (zmodDef_159 S n (nnrealIndicatorDef_4 r L.a L.b L.c) Z s) := aux_lem_4526 S (AuxNs4331.aux_lem_10648 L) aux_sym_5944 s
  have hFc : aux_sym_34 Z (zmodDef_159 S n (nnrealIndicatorDef_8 r L.a L.lo L.b L.c B) Z s) := aux_lem_4526 S (AuxNs4331.of_measurable_lem_18 L aux_sym_6184) aux_sym_5944 s
  have hFE : aux_sym_34 Z (aux_sym_4518 E fun e => zmodDef_159 S n (nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e) Z (u e)) := by
    refine of_list_lem_9 _ fun x hx => ?_
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hx
    exact aux_lem_4526 S (AuxNs4331.of_measurable_lem_25 L aux_sym_6184 e) aux_sym_5944 (u e)
  have h_step_45501 := aux_lem_11483 S h_step_29749 h_step_36164 s
  have h_step_38269 := aux_lem_11483 S hMU h_step_36164 s
  have aux_sym_3331 := aux_lem_11483 S hMr h_step_36164 s
  have h_step_42670 : AuxNs3846 (zmodDef_159 S n (indicatorDef_2 (auxDef_1974 L.a) aux_sym_5046) Z₁ s ⊞₂ zmodDef_159 S n (indicatorDef_2 (⋃ e ∈ E, auxDef_12375 L.a B e) aux_sym_5046) Z₁ s) := by
    rw [h_step_45017]; exact aux_lem_11483 S h_step_25167 h_step_36164 s
  have h_step_53346 : AuxNs3846 ((zmodDef_159 S n (indicatorDef_2 (auxDef_1974 L.a) aux_sym_5046) Z₁ s ⊞₂ zmodDef_159 S n (indicatorDef_2 (⋃ e ∈ E, auxDef_12375 L.a B e) aux_sym_5046) Z₁ s) ⊞₂
      zmodDef_159 S n (indicatorDef_2 (iUnionDef_2 L.a L.lo B) aux_sym_5046) Z₁ s) := by
    rw [← hM]; exact aux_lem_11483 S h_step_13727 h_step_36164 s
  have h_step_22194 := aux_lem_4526 S h_step_29749 h_step_36164 s
  have h_step_36681 := aux_lem_4526 S hMU h_step_36164 s
  have h_step_55049 := aux_lem_4526 S hMr h_step_36164 s
  have h_step_31760 := (dist_eq_lem_155 hI h_step_42670 aux_sym_3331 h_step_53346 (AuxNs5947.aux_sym_459 h_step_22194 h_step_36681) h_step_55049 (AuxNs5947.aux_sym_459 h_step_1316 hFE) hFc).2.2
  have h_step_48856 := (dist_eq_lem_155 hI h_step_45501 h_step_38269 h_step_42670 h_step_22194 h_step_36681 h_step_1316 hFE).2.2
  have h_step_40778 := of_measurable_zmod_lem_5 S hW hn h_step_50207 E (fun e => auxDef_12375 L.a B e) (fun e => measurable_lem_78 aux_sym_6184 e)
    (fun e _ e' _ aux_sym_8036 => aux_lem_23597 L.a B aux_sym_8036) (fun e => nnrealIndicatorDef_2 r L.a L.c L.aux_sym_7644 B e)
    (fun e => indicatorDef_2 (auxDef_12375 L.a B e) aux_sym_5046) (fun e => AuxNs4331.of_measurable_lem_25 L aux_sym_6184 e) h_step_14710
    (fun e i j μ h => Set.indicator_of_notMem h _) (fun e i j μ h => Set.indicator_of_notMem h _) u
  simp only [zmodDef_156]
  rw [hM, aux_sym_7494 _ (_ ⊞₂ zmodDef_159 S n (indicatorDef_2 (iUnionDef_2 L.a L.lo B) aux_sym_5046) Z₁ s), ← h_step_31760, ← h_step_48856,
    aux_sym_7494 (zmodDef_159 S n (indicatorDef_2 (auxDef_1974 L.a) aux_sym_5046) Z₁ s), aux_sym_7494 (zmodDef_159 S n (indicatorDef_2 (iUnionDef_2 L.a L.lo B) aux_sym_5046) Z₁ s),
    aux_sym_7494 (zmodDef_159 S n (indicatorDef_2 (⋃ e ∈ E, auxDef_12375 L.a B e) aux_sym_5046) Z₁ s), h_step_1791, h_step_40778]

end aux_sym_10207.AuxNs4689.AuxNs5876
