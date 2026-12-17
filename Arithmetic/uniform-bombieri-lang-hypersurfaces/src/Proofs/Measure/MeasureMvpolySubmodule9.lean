import Proofs.Measure.MeasureMvpolyLinIndep

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace aux_sym_5167.aux_sym_7962.aux_sym_116
open AuxNs5459 (AuxStruct22 aux_sym_1914)

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private def aux_sym_10202 (U : aux_sym_2191 X (n + 1)) (φ : X → ℝ) (ε : ℝ) : ℝ :=
  limsup (fun s : ℝ => ((n + 1).factorial * dim (U.aux_decl_76 (s • (φ + ε • U.α))) : ℝ) / s ^ (n + 1)) atTop

private lemma i_inf_lem_6 (U : aux_sym_2191 X (n + 1)) (φ : X → ℝ) : U.aux_sym_10069 φ = ⨅ ε : Ioi (0 : ℝ), aux_sym_10202 U φ ε := rfl

omit [TopologicalSpace X] in
private lemma aux_le_lem_10145 {m : ℕ} (U : aux_sym_2191 X m) (x : X) : 0 ≤ U.α x :=
  Real.log_nonneg (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity))

private lemma aux_subset_lem_103 {m : ℕ} (U : aux_sym_2191 X m) {φ ψ : X → ℝ} (h : ∀ x, φ x ≤ ψ x) : U.aux_decl_76 φ ⊆ U.aux_decl_76 ψ := by
  rintro f ⟨hf, hz, hm⟩
  refine ⟨hf, hz, lt_of_le_of_lt (lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_) hm⟩
  dsimp only
  gcongr
  exact h _

private lemma aux_lem_22683 (l : AuxNs263) {m : ℕ} (U : aux_sym_2191 X m) (hU : U.mvpolyEvalDef_9) {φ : X → ℝ}
    (hφ : U.AuxNs627 φ) (c : ℝ) : U.AuxNs627 (φ + c • U.α) :=
  Submodule.add_mem _ hφ (Submodule.smul_mem _ _ (Submodule.subset_span (l.aux_sym_11016 m X U hU).2.2.2.2.2.2.1))

private lemma aux_le_lem_4084 (l : AuxNs263) {m : ℕ} (U : aux_sym_2191 X m) (hU : U.mvpolyEvalDef_9) {φ ψ : X → ℝ} (hψ : U.AuxNs627 ψ)
    (h : ∀ x, φ x ≤ ψ x) : dim (U.aux_decl_76 φ) ≤ dim (U.aux_decl_76 ψ) := by
  have := ((l.fld_1041 m X U hU).2 ψ hψ).1
  exact Submodule.finrank_mono (Submodule.span_mono (aux_subset_lem_103 U h))

private lemma aux_sym_9895 (U : aux_sym_2191 X (n + 1)) (φ : X → ℝ) (ε : ℝ) : 0 ≤ aux_sym_10202 U φ ε := by
  by_cases hb : IsBoundedUnder (· ≤ ·) atTop
      (fun s : ℝ => ((n + 1).factorial * dim (U.aux_decl_76 (s • (φ + ε • U.α))) : ℝ) / s ^ (n + 1))
  · refine le_limsup_of_frequently_le ?_ hb
    exact ((eventually_gt_atTop 0).mono fun s hs => by positivity).frequently
  · exact (Real.limsup_of_not_isBoundedUnder hb).ge

private lemma le_of_eventually_filter_lem_10 (l : AuxNs263) (U : aux_sym_2191 X (n + 1)) (hU : U.mvpolyEvalDef_9) {φ ψ : X → ℝ} (hψ : U.AuxNs627 ψ)
    (ε ε' : ℝ) (h : ∀ᶠ s : ℝ in atTop, dim (U.aux_decl_76 (s • (φ + ε • U.α))) ≤ dim (U.aux_decl_76 (s • (ψ + ε' • U.α)))) :
    aux_sym_10202 U φ ε ≤ aux_sym_10202 U ψ ε' := by
  obtain ⟨C, hC⟩ := ((l.fld_1041 _ X U hU).2 _ (aux_lem_22683 l U hU hψ ε')).2.2.2.2
  refine limsup_le_limsup ?_ ?_ ⟨(n + 1).factorial * C, ?_⟩
  · filter_upwards [h, eventually_gt_atTop 0] with s hs hs0
    gcongr
  · exact isCoboundedUnder_le_of_eventually_le atTop (x := 0)
      ((eventually_gt_atTop 0).mono fun s hs => by positivity)
  · rw [eventually_map]
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs0 : (0 : ℝ) < s ^ (n + 1) := by positivity
    rw [div_le_iff₀ hs0, mul_assoc]
    gcongr
    exact hC s hs

private lemma aux_lem_8992 (U : aux_sym_2191 X (n + 1)) (φ : X → ℝ) :
    BddBelow (range fun ε : Ioi (0 : ℝ) => aux_sym_10202 U φ ε) :=
  ⟨0, by rintro _ ⟨ε, rfl⟩; exact aux_sym_9895 U φ ε⟩

private lemma aux_le_lem_8196 (U : aux_sym_2191 X (n + 1)) (φ : X → ℝ) {ε : ℝ} (hε : 0 < ε) : U.aux_sym_10069 φ ≤ aux_sym_10202 U φ ε :=
  ciInf_le (aux_lem_8992 U φ) ⟨ε, hε⟩

private lemma aux_le_lem_4776 (U : aux_sym_2191 X (n + 1)) (φ : X → ℝ) {a : ℝ} (h : ∀ ε > (0 : ℝ), a ≤ aux_sym_10202 U φ ε) :
    a ≤ U.aux_sym_10069 φ :=
  le_ciInf fun ε => h ε ε.2

private lemma eventually_filter_le_lem_118 (l : AuxNs263) (U : aux_sym_2191 X (n + 1)) (hU : U.mvpolyEvalDef_9) {ψ : X → ℝ}
    (hψ : U.AuxNs627 ψ) : ∃ B : ℝ, ∀ᶠ s : ℝ in atTop,
      0 ≤ ((n + 1).factorial * dim (U.aux_decl_76 (s • ψ)) : ℝ) / s ^ (n + 1) ∧
      ((n + 1).factorial * dim (U.aux_decl_76 (s • ψ)) : ℝ) / s ^ (n + 1) ≤ B := by
  obtain ⟨C, hC⟩ := ((l.fld_1041 _ X U hU).2 ψ hψ).2.2.2.2
  refine ⟨(n + 1).factorial * C, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with s hs
  have hs0 : 0 < s ^ (n + 1) := by positivity
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ hs0, mul_assoc]
  gcongr
  exact hC s hs

private lemma aux_eq_lem_8216 (l : AuxNs263) (U : aux_sym_2191 X (n + 1)) (hU : U.mvpolyEvalDef_9) {φ : X → ℝ} (hφ : U.AuxNs627 φ) {c : ℝ}
    (hc : 0 < c) (ε : ℝ) : aux_sym_10202 U (c • φ) ε = c ^ (n + 1) * aux_sym_10202 U φ (ε / c) := by
  set f : ℝ → ℝ := fun s => ((n + 1).factorial * dim (U.aux_decl_76 (s • (φ + (ε / c) • U.α))) : ℝ) / s ^ (n + 1) with hf
  obtain ⟨B, hB⟩ := eventually_filter_le_lem_118 l U hU (aux_lem_22683 l U hU hφ (ε / c))
  have hB' : ∀ᶠ s : ℝ in atTop, 0 ≤ f (c * s) ∧ f (c * s) ≤ B :=
    (tendsto_id.const_mul_atTop hc).eventually hB
  have h_step_7475 : (0 : ℝ) < c ^ (n + 1) := by positivity
  have hcomp : aux_sym_10202 U φ (ε / c) = limsup (fun s => f (c * s)) atTop := by
    change limsup f atTop = limsup (f ∘ (OrderIso.mulLeft₀ c hc)) atTop
    rw [Filter.limsup_comp, OrderIso.map_atTop]
  have hg : c ^ (n + 1) * limsup (fun s => f (c * s)) atTop =
      OrderIso.mulLeft₀ (c ^ (n + 1)) h_step_7475 (limsup (fun s => f (c * s)) atTop) := rfl
  rw [hcomp, hg, OrderIso.limsup_apply _ (isBoundedUnder_of_eventually_le (hB'.mono fun s hs => hs.2))
    (isCoboundedUnder_le_of_eventually_le atTop (hB'.mono fun s hs => hs.1))
    (isBoundedUnder_of_eventually_le (a := c ^ (n + 1) * B) (hB'.mono fun s hs => by
      change c ^ (n + 1) * f (c * s) ≤ _
      exact mul_le_mul_of_nonneg_left hs.2 h_step_7475.le))
    (isCoboundedUnder_le_of_eventually_le atTop (x := 0) (hB'.mono fun s hs => by
      change 0 ≤ c ^ (n + 1) * f (c * s)
      exact mul_nonneg h_step_7475.le hs.1))]
  unfold aux_sym_10202
  refine limsup_congr ?_
  filter_upwards [eventually_gt_atTop 0] with s hs
  change _ = c ^ (n + 1) * f (c * s)
  have h_step_55675 : s • (c • φ + ε • U.α) = (c * s) • (φ + (ε / c) • U.α) := by
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [hf, h_step_55675]
  dsimp only
  rw [mul_pow]
  field_simp

private lemma aux_eq_lem_12039 (l : AuxNs263) (U : aux_sym_2191 X (n + 1)) (hU : U.mvpolyEvalDef_9) {φ : X → ℝ} (hφ : U.AuxNs627 φ) {c : ℝ}
    (hc : 0 < c) : U.aux_sym_10069 (c • φ) = c ^ (n + 1) * U.aux_sym_10069 φ := by
  let e : Ioi (0 : ℝ) ≃ Ioi (0 : ℝ) :=
    { toFun := fun ε => ⟨ε / c, div_pos ε.2 hc⟩
      invFun := fun ε => ⟨ε * c, mul_pos ε.2 hc⟩
      left_inv := fun ε => Subtype.ext (by simp [hc.ne'])
      right_inv := fun ε => Subtype.ext (by simp [hc.ne']) }
  rw [i_inf_lem_6, i_inf_lem_6, Real.mul_iInf_of_nonneg (by positivity),
    ← e.iInf_comp (g := fun ε : Ioi (0 : ℝ) => c ^ (n + 1) * aux_sym_10202 U φ ε)]
  refine iInf_congr fun ε => ?_
  rw [aux_eq_lem_8216 l U hU hφ hc ε]
  rfl

private lemma tendsto_nhds_lem_249 (U : aux_sym_2191 X (n + 1)) (φ : X → ℝ) :
    Tendsto (fun ε : ℝ => U.aux_sym_10069 (φ + ε • U.α)) (𝓝[>] 0) (𝓝 (U.aux_sym_10069 φ)) := by
  have hshift : ∀ ε δ : ℝ, aux_sym_10202 U (φ + ε • U.α) δ = aux_sym_10202 U φ (ε + δ) := fun ε δ => by
    simp only [aux_sym_10202, add_assoc, ← add_smul]
  have hle : ∀ ε > (0 : ℝ), U.aux_sym_10069 φ ≤ U.aux_sym_10069 (φ + ε • U.α) := fun ε hε =>
    aux_le_lem_4776 U _ fun δ hδ => (aux_le_lem_8196 U φ (add_pos hε hδ)).trans_eq (hshift ε δ).symm
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  refine tendsto_order.2 ⟨fun a ha => eventually_nhdsWithin_of_forall fun ε hε => ha.trans_le (hle ε hε),
    fun b hb => ?_⟩
  rw [i_inf_lem_6] at hb
  obtain ⟨⟨η, hη⟩, h_step_20871⟩ := exists_lt_of_ciInf_lt hb
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < η from hη)] with ε hε
  calc U.aux_sym_10069 (φ + ε • U.α) ≤ aux_sym_10202 U (φ + ε • U.α) (η - ε) := aux_le_lem_8196 U _ (sub_pos.2 hε.2)
    _ = aux_sym_10202 U φ η := by rw [hshift, add_sub_cancel]
    _ < b := h_step_20871

private lemma aux_lem_19057 {m : ℕ} (U : aux_sym_2191 X m) : U.AuxNs151 id 1 := by
  refine ⟨fun x _ => ?_, fun x _ => by simp⟩
  exact IsEvenlyCovered.to_isEvenlyCovered_preimage (I := Unit) ⟨inferInstance, univ, mem_univ x, isOpen_univ,
    isOpen_univ, (Homeomorph.prodUnique _ Unit).symm, fun _ => rfl⟩

private lemma eventually_filter_le_lem_101 (l : AuxNs263) (aux_sym_2842 : auxDef_10178) (aux_sym_4992 : complexDef_50) (U : aux_sym_2191 X (n + 1))
    (hU : U.auxDef_10289) {φ β : X → ℝ} (hφ : U.AuxNs627 φ) (hβ : U.AuxNs627 β) (h_step_18296 : U.aux_sym_7037 β) {t : ℝ} (ht : 0 ≤ t)
    {ε ε' : ℝ} (h_step_25747 : ε < ε') : ∀ᶠ s : ℝ in atTop,
      dim (U.aux_decl_76 (s • (φ + ε • U.α))) ≤ dim (U.aux_decl_76 (s • ((φ + t • β) + ε' • U.α))) := by
  obtain ⟨k, hk, h, hh, aux_sym_8036⟩ := h_step_18296
  have hS := hU.1
  have h_step_55275 : U.AuxNs627 ((k : ℝ) • β) := Submodule.smul_mem _ _ hβ
  obtain ⟨c₀, hc₀⟩ := aux_sym_2842 (n + 1) X U ((k : ℝ) • β) hS h_step_55275
  have h_step_17142 : (0 : ℝ) < k := by exact_mod_cast hk
  filter_upwards [eventually_ge_atTop (c₀ / (ε' - ε)), eventually_ge_atTop 0] with s hs hs0
  have h_step_11817 : (c₀ : ℝ) ≤ s * (ε' - ε) := (div_le_iff₀ (sub_pos.2 h_step_25747)).1 hs
  set ψ : X → ℝ := s • (φ + ε • U.α)
  have hψ : U.AuxNs627 ψ := Submodule.smul_mem _ _ (aux_lem_22683 l U hS hφ ε)
  set j : ℕ := ⌊s * t / k⌋₊
  have hst : 0 ≤ s * t / k := div_nonneg (mul_nonneg hs0 ht) h_step_17142.le
  have hj1 : (j : ℝ) ≤ s * t / k := Nat.floor_le hst
  have hj2 : s * t / k < j + 1 := Nat.lt_floor_add_one _
  have h1 := (aux_sym_4992 (n + 1) X X U id 1 ψ ((k : ℝ) • β) h j hU (aux_lem_19057 U) hψ h_step_55275 hh aux_sym_8036).1
  set b : X → ℝ := ψ + (s * t) • β
  have hb : U.AuxNs627 b := Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hβ)
  have ht' : (j * k - s * t) / k ∈ Icc (-1 : ℝ) 1 := by
    rw [le_div_iff₀ h_step_17142] at hj1
    rw [div_lt_iff₀ h_step_17142] at hj2
    constructor
    · rw [le_div_iff₀ h_step_17142]; nlinarith
    · rw [div_le_iff₀ h_step_17142]; nlinarith
  have h2 := (hc₀ b hb _ ht').1
  have heq : b + ((j * k - s * t) / k) • ((k : ℝ) • β) = ψ + (j : ℝ) • ((k : ℝ) • β) := by
    ext x
    simp only [b, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  rw [heq] at h2
  have h_step_6903 : U.AuxNs627 (s • ((φ + t • β) + ε' • U.α)) :=
    Submodule.smul_mem _ _ (aux_lem_22683 l U hS (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)) ε')
  refine h1.trans (h2.trans (aux_le_lem_4084 l U hS h_step_6903 fun x => ?_))
  have hα := aux_le_lem_10145 U x
  simp only [b, ψ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  nlinarith

private lemma aux_le_lem_5536 (l : AuxNs263) (aux_sym_2842 : auxDef_10178) (aux_sym_4992 : complexDef_50) (U : aux_sym_2191 X (n + 1))
    (hU : U.auxDef_10289) {φ β : X → ℝ} (hφ : U.AuxNs627 φ) (hβ : U.AuxNs627 β) (h_step_18296 : U.aux_sym_7037 β) {t : ℝ} (ht : 0 ≤ t) :
    U.aux_sym_10069 φ ≤ U.aux_sym_10069 (φ + t • β) := by
  refine aux_le_lem_4776 U _ fun η hη => (aux_le_lem_8196 U φ (half_pos hη)).trans ?_
  exact le_of_eventually_filter_lem_10 l U hU.1 (Submodule.add_mem _ hφ (Submodule.smul_mem _ _ hβ)) _ _
    (eventually_filter_le_lem_101 l aux_sym_2842 aux_sym_4992 U hU hφ hβ h_step_18296 ht (half_lt_self hη))

private lemma indicator_of_complex_lem {m : ℕ} (U : aux_sym_2191 X m) {f : X → ℂ} (hf : U.aux_sym_8435 f) : U.aux_sym_8435 (U.Ω.indicator f) := by
  intro O σ hσ
  refine (hf O σ hσ).congr fun ξ hξ => ?_
  simp only [Function.comp_apply, Set.indicator_of_mem (hσ.2.2 ξ hξ).1]

private lemma aux_lem_6736 {m : ℕ} (U : aux_sym_2191 X m) (hU : U.auxDef_10289) {B : X → ℝ} (hB : U.AuxNs670 B) : U.aux_sym_7037 B := by
  obtain ⟨r, W, hW, hpos⟩ := hB
  obtain ⟨x, hx⟩ := hU.2.nonempty
  obtain ⟨i, hi⟩ : ∃ i, W i x ≠ 0 := by
    by_contra! h
    have := (hpos x hx).1
    simp [aux_sym_273, aux_sym_1914, h] at this
  refine ⟨1, one_pos, U.Ω.indicator (W i), ⟨indicator_of_complex_lem U (hW i).1, fun y hy => Set.indicator_of_notMem hy _,
    1, fun y hy => ?_⟩, fun h0 => hi ?_⟩
  · rw [Set.indicator_of_mem hy, Nat.cast_one, one_smul, one_mul, (hpos y hy).2, Real.exp_log (hpos y hy).1]
    exact Finset.single_le_sum (f := fun j => ‖W j y‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
  · simpa [Set.indicator_of_mem hx] using congrFun h0 x

private lemma aux_lem_13598 {m : ℕ} (U : aux_sym_2191 X m) (hU : U.auxDef_10289) {φ : X → ℝ} (h : U.Le 0 φ) : U.aux_sym_7037 φ := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨x, hx⟩ := hU.2.nonempty
  refine ⟨1, one_pos, U.Ω.indicator 1, ⟨indicator_of_complex_lem U fun O σ _ => differentiableOn_const 1,
    fun y hy => Set.indicator_of_notMem hy _, Real.exp C, fun y hy => ?_⟩, fun h0 => ?_⟩
  · rw [Set.indicator_of_mem hy, Nat.cast_one, one_smul, Pi.one_apply, norm_one, one_pow, ← Real.exp_add]
    exact Real.one_le_exp (by have := hC y hy; simp only [Pi.zero_apply] at this; linarith)
  · simpa [Set.indicator_of_mem hx] using congrFun h0 x

omit [TopologicalSpace X] in
private lemma ne_zero_of_complex_lem_31 {A : Set (X → ℂ)} (h : dim A ≠ 0) : ∃ f ∈ A, f ≠ 0 := by
  by_contra! h'
  exact h (by rw [dim, Submodule.span_eq_bot.2 h', finrank_bot])

private lemma aux_lem_13228 (aux_sym_7572 : frequentlyFilterDef) (U : aux_sym_2191 X (n + 1)) (hU : U.mvpolyEvalDef_9) {φ : X → ℝ}
    (hφ : U.AuxNs627 φ) (aux_sym_6589 : 0 < U.aux_sym_10069 φ) {ε : ℝ} (hε : 0 < ε) : U.aux_sym_7037 (φ + ε • U.α) := by
  obtain ⟨k, hk, aux_sym_6640⟩ := (((aux_sym_7572 n X U φ (U.aux_sym_10069 φ / 2) hU hφ).2 (half_lt_self aux_sym_6589) ε hε).and_eventually
    (eventually_ge_atTop 1)).exists
  obtain ⟨f, hf, aux_sym_706⟩ := ne_zero_of_complex_lem_31 fun h0 => by
    rw [h0] at hk
    have : 0 < U.aux_sym_10069 φ / 2 * (k : ℝ) ^ (n + 1) := mul_pos (half_pos aux_sym_6589) (pow_pos (by exact_mod_cast aux_sym_6640) _)
    simp at hk
    linarith
  exact ⟨k, aux_sym_6640, f, hf, aux_sym_706⟩

private lemma aux_lem_31168 (l : AuxNs263) (aux_sym_2842 : auxDef_10178) {m : ℕ} (U : aux_sym_2191 X m) (hU : U.mvpolyEvalDef_9) {φ : X → ℝ}
    (hφ : U.AuxNs627 φ) {c : ℝ} (hc : 0 < c) (he : U.aux_sym_7037 φ) {ε : ℝ} (hε : 0 < ε) : U.aux_sym_7037 (c • φ + ε • U.α) := by
  obtain ⟨k, hk, h, ⟨h_step_52819, hz, C, hC⟩, h0⟩ := he
  have hα : U.AuxNs627 U.α := Submodule.subset_span (l.aux_sym_11016 m X U hU).2.2.2.2.2.2.1
  have hχ : U.AuxNs627 ((k : ℝ) • φ) := Submodule.smul_mem _ _ hφ
  obtain ⟨c₀, hc₀⟩ := aux_sym_2842 m X U ((k : ℝ) • φ) hU hχ
  set k' : ℕ := ⌈(c₀ : ℝ) / ε⌉₊ + 1 with hk'
  set j : ℕ := ⌊(k' : ℝ) * c / k⌋₊
  have h_step_53081 : (0 : ℝ) < k := by exact_mod_cast hk
  have h_step_50813 : (c₀ : ℝ) ≤ k' * ε := by
    rw [← div_le_iff₀ hε, hk']
    push_cast
    linarith [Nat.le_ceil ((c₀ : ℝ) / ε)]
  have hj₁ : (j : ℝ) ≤ k' * c / k := Nat.floor_le (by positivity)
  have hj₂ : (k' : ℝ) * c / k < j + 1 := Nat.lt_floor_add_one _
  set t : ℝ := (j + 1) - k' * c / k
  have ht : t ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, by linarith⟩
  set ψ : X → ℝ := (k' : ℝ) • (c • φ + ε • U.α) - (c₀ : ℝ) • U.α
  have hψ : U.AuxNs627 ψ := Submodule.sub_mem _ (Submodule.smul_mem _ _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hα))) (Submodule.smul_mem _ _ hα)
  have h_step_1804 : U.AuxNs627 (ψ + t • (k : ℝ) • φ) := Submodule.add_mem _ hψ (Submodule.smul_mem _ _ hχ)
  have aux_sym_1515 : ∀ y, (ψ + t • (k : ℝ) • φ) y = ((j + 1) * k) * φ y + (k' * ε - c₀) * U.α y := fun y => by
    simp only [ψ, t, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have hg : (fun y => h y ^ (j + 1)) ∈ U.aux_decl_379 (ψ + t • (k : ℝ) • φ) := by
    refine ⟨fun O σ hσ => (h_step_52819 O σ hσ).pow (j + 1), fun y hy => by simp [hz y hy], max C 0 ^ (j + 1),
      fun y hy => ?_⟩
    have h1 : ‖h y‖ ^ 2 ≤ max C 0 * Real.exp (k * φ y) :=
      (hC y hy).trans (by simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact le_max_left _ _)
    rw [aux_sym_1515, norm_pow, ← pow_mul, mul_comm (j + 1) 2, pow_mul]
    calc (‖h y‖ ^ 2) ^ (j + 1) ≤ (max C 0 * Real.exp (k * φ y)) ^ (j + 1) := by gcongr
      _ = max C 0 ^ (j + 1) * Real.exp ((j + 1) * k * φ y) := by
        rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
      _ ≤ _ := by
        gcongr
        have := aux_le_lem_10145 U y
        nlinarith
  have hfin := ((l.fld_1041 m X U hU).2 _ h_step_1804).2.1
  have hpos : 0 < dim (U.aux_decl_379 (ψ + t • (k : ℝ) • φ)) := Module.finrank_pos_iff_exists_ne_zero.2
    ⟨⟨_, Submodule.subset_span hg⟩, fun h' => h0 (funext fun y => by
      have := congrFun (congrArg Subtype.val h') y
      simpa using this)⟩
  obtain ⟨f, hf, aux_sym_706⟩ := ne_zero_of_complex_lem_31
    (((hc₀ ψ hψ t ht).2.trans_lt' hpos).ne' : dim (U.aux_decl_379 (ψ + (c₀ : ℝ) • U.α)) ≠ 0)
  refine ⟨k', Nat.succ_pos _, f, ?_, aux_sym_706⟩
  simpa [ψ] using hf

private lemma aux_lem_22955 (l : AuxNs263) {m : ℕ} (U : aux_sym_2191 X m) (hU : U.auxDef_10289) {φ : X → ℝ} (hφ : U.AuxNs627 φ) :
    ∃ c : ℕ, U.aux_sym_7037 ((c : ℝ) • U.α - φ) := by
  have aux_sym_3024 := l.aux_sym_11016 m X U hU.1
  obtain ⟨a, C, hC⟩ := (aux_sym_3024.2.2.2.2.2.2.2.2 φ hφ).2
  obtain ⟨x, hx⟩ := hU.2.nonempty
  have hΔ : ∀ y ∈ U.Ω, 0 < ‖MvPolynomial.eval (U.p y) U.Δ‖ := fun y hy => norm_pos_iff.2 (hU.1.2.1 y hy)
  have h_step_52819 : U.aux_sym_8435 fun y => MvPolynomial.eval (U.p y) U.Δ ^ a := fun O σ hσ => ((aux_sym_3024.1 U.Δ).1 O σ hσ).pow a
  refine ⟨a * (U.Δ.totalDegree + 1), 2, two_pos, U.Ω.indicator fun y => MvPolynomial.eval (U.p y) U.Δ ^ a,
    ⟨indicator_of_complex_lem U h_step_52819, fun y hy => Set.indicator_of_notMem hy _, Real.exp (2 * C), fun y hy => ?_⟩, fun h0 => ?_⟩
  · have hle := hC y hy
    rw [Set.indicator_of_mem hy, norm_pow, ← pow_mul, ← Real.exp_add,
      ← Real.exp_log (pow_pos (hΔ y hy) (a * 2)), Real.log_pow]
    refine Real.exp_le_exp.2 ?_
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hle ⊢
    push_cast at hle ⊢
    nlinarith
  · have := congrFun h0 x
    simp only [Set.indicator_of_mem hx, Pi.zero_apply] at this
    exact hU.1.2.1 x hx (pow_eq_zero_iff'.1 this).1

theorem aux_lem_14439 : auxDef_3894 := by
  intro l aux_sym_2842 aux_sym_4992 aux_sym_7572 n X _ U φ hU hφ
  exact ⟨aux_le_lem_4776 U φ fun ε hε => aux_sym_9895 U φ ε, fun c hc => aux_eq_lem_12039 l U hU.1 hφ hc,
    tendsto_nhds_lem_249 U φ, fun β hβ h_step_18296 t ht => aux_le_lem_5536 l aux_sym_2842 aux_sym_4992 U hU hφ hβ h_step_18296 ht,
    fun B hB => aux_lem_6736 U hU hB, aux_lem_13598 U hU, fun aux_sym_6589 ε hε => aux_lem_13228 aux_sym_7572 U hU.1 hφ aux_sym_6589 hε,
    fun c hc he ε hε => aux_lem_31168 l aux_sym_2842 U hU.1 hφ hc he hε, aux_lem_22955 l U hU hφ⟩

end aux_sym_5167.aux_sym_7962.aux_sym_116
