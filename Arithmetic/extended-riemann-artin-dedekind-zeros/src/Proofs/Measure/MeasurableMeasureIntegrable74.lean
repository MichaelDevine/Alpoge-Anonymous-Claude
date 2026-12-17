module
public import Proofs.Measure.MeasureIntegralZmod5
public import Proofs.Measure.MeasureZmodPrime55

public import Proofs.Measure.MeasureIntegralZmod5
public import Proofs.Measure.MeasureZmodPrime55
public import Proofs.Measure.MeasureZmodPrime133
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurePrimeNnrealEq2
public import Proofs.Measure.MeasurePrimeNnreal3
public import Proofs.Measure.MeasureMatrixSubmoduleEq4
public import Proofs.ZMod.ZmodPrimeNnrealMem
public import Proofs.Measure.MeasureIntegrableIntegralEq40
public import Proofs.Measure.MeasureFilterDistEqZero3
public import Proofs.Submodule.SubmoduleLinIndepZmod2
public import Proofs.Measure.MeasureZmodPrime121
public import Proofs.ZMod.ZmodPrimeNnreal35
public import Proofs.Measure.MeasureFilterDistEq13
public import Proofs.Measure.MeasureFilterDistLe16
public import Proofs.Measure.MeasurableMeasureIntegrable85
public import Proofs.Measure.MeasureIntegralPrimeEqZero3
public import Proofs.Submodule.SubmoduleZmodPrime8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.MeasurableMeasureNs63
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs829.AuxNs1062

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}


theorem aux_lem_3490 {a : aux_decl_584 r} (ha : auxDef_3059 1 a) (ι : ℕ ↪ ℕ) (w : AuxNs269) :
    (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).aux_sym_7508 (zmodDef_159 S 1 a (zmodDef_278 ι r) w) := by
  have hfix := aux_lem_4526 S ha (AuxNs1876.aux_lem_29704 (p := p) (ι := ι) (r := r)) w
  have h_step_32633 : DependsOn (zmodDef_278 (p := p) ι r) ((finsetDef_233 (p ^ (0 + 1)) ι (r + 1) : Finset aux_sym_247) : Set aux_sym_247) := by
    intro x y h
    funext l
    exact of_finset_lem_47 (m := 0) (l := (l : ℕ)) (I := finsetDef_233 (p ^ (0 + 1)) ι (r + 1))
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)) h
  exact AuxNs2796.iff_of_finset_lem_6.2 (hfix.aux_sym_7447 h_step_32633)

theorem aux_sym_2044 {a b : aux_decl_584 r} (ha : auxDef_3059 1 a) (hb : auxDef_3059 1 b) (ι : ℕ ↪ ℕ) (w : AuxNs269) {y : W.M.F}
    (hy : (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).aux_sym_10349 W y) :
    zmodDef_159 S 1 (a + b) (zmodDef_278 ι r) w ⊞₂ y = zmodDef_159 S 1 a (zmodDef_278 ι r) w ⊞₂ (zmodDef_159 S 1 b (zmodDef_278 ι r) w ⊞₂ y) := by
  have aux_sym_5944 : AuxNs2909 (zmodDef_278 (p := p) ι r) := AuxNs1876.aux_lem_29704 (p := p) (ι := ι) (r := r)
  have aux_sym_4595 : ∀ (c : ℝ≥0) (t : aux_decl_584 r), auxDef_3059 1 t → auxDef_3059 1 (c • t) := by
    intro c t ht i
    obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ht i
    refine ⟨fun m => (h1 m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 m μ) zero_le
    · simp only [Pi.smul_apply, h4 m hm, _root_.smul_zero]
  let K : Set W.M.F := {z | ∃ c : aux_decl_584 r, auxDef_3059 1 c ∧ z = zmodDef_159 S 1 c (zmodDef_278 ι r) w}
  have hK : AuxNs5943 K := by
    refine ⟨⟨0 • a, aux_sym_4595 0 a ha, ?_⟩, ?_, ?_⟩
    · rw [eq_of_nnreal_lem_439 S ha 0 aux_sym_5944 w, aux_sym_10020.nnreal_eq_zero_lem_2]
    · rintro c z ⟨t, ht, rfl⟩
      exact ⟨c • t, aux_sym_4595 c t ht, (eq_of_nnreal_lem_439 S ht c aux_sym_5944 w).symm⟩
    · rintro z ⟨t, ht, rfl⟩ z' ⟨t', ht', rfl⟩
      have h_step_36891 : auxDef_3059 1 (t + t') := by
        intro i
        obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ht i
        obtain ⟨h_step_48525, ⟨B', hB'⟩, h_step_54981, h_step_6129⟩ := ht' i
        refine ⟨fun m => (h1 m).add (h_step_48525 m), ⟨B + B', fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
        · simp only [Pi.add_apply]
          exact add_le_add (hB m μ) (hB' m μ)
        · simp only [Pi.add_apply]
          exact add_le_add (h3 m μ) (h_step_54981 m μ)
        · simp only [Pi.add_apply, h4 m hm, h_step_6129 m hm, add_zero]
      exact ⟨t + t', h_step_36891, (aux_eq_lem_12746 S ht ht' aux_sym_5944 w).symm⟩
  have hN : ∀ x ∈ K, AuxNs3846 x ∧ (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).aux_sym_7508 x := by
    rintro x ⟨t, ht, rfl⟩
    exact ⟨aux_lem_11483 S ht aux_sym_5944 w, aux_lem_3490 S ht ι w⟩
  have h0 : (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).aux_sym_10349 W (0 : W.M.F) := (aux_sym_788.aux_lem_32861 _).1.zero
  have h := (dist_eq_lem_41 hK hN ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h0 hy).2.2
  rw [aux_sym_4274, aux_sym_3680] at h
  rw [aux_eq_lem_12746 S ha hb aux_sym_5944 w, h]

theorem of_nnreal_lem_321 (f f' g g' : ℝ → ℝ≥0) :
    aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 (f + f')) (aux_sym_9833.Cone.auxDef_5939 1 (g + g')) =
      aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 f) (aux_sym_9833.Cone.auxDef_5939 1 g) + aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 f') (aux_sym_9833.Cone.auxDef_5939 1 g') := by
  funext i j μ
  simp only [aux_sym_709, aux_sym_9833.Cone.auxDef_5939, Pi.add_apply]
  split_ifs <;> simp [smul_add, Pi.add_apply] <;> ring

theorem of_nnreal_lem_192 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : auxDef_3059 1 (aux_sym_709 r (aux_sym_9833.Cone.auxDef_5939 1 f) (aux_sym_9833.Cone.auxDef_5939 1 g)) := by
  obtain ⟨aux_sym_5171, hBf⟩ := hfb
  obtain ⟨aux_sym_3305, hBg⟩ := hgb
  intro i
  refine ⟨fun m => ?_, ⟨(r : ℝ≥0) * aux_sym_5171 + aux_sym_3305, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [aux_sym_709, aux_sym_9833.Cone.auxDef_5939]
    split_ifs
    · exact (hf.const_smul _).add hg
    · exact ((measurable_const).const_smul _).add measurable_const
  · simp only [aux_sym_709, aux_sym_9833.Cone.auxDef_5939]
    split_ifs
    · rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      refine add_le_add (mul_le_mul (by exact_mod_cast Nat.sub_le r i) (hBf μ) zero_le zero_le) (hBg μ)
    · simp
  · have hm' : ¬ m + 1 < 1 := by omega
    simp [aux_sym_709, aux_sym_9833.Cone.auxDef_5939, hm']
  · have hm' : ¬ m < 1 := by omega
    simp [aux_sym_709, aux_sym_9833.Cone.auxDef_5939, hm']

omit [Fact p.Prime] in
theorem of_nnreal_lem_279 (ω c : ℕ → ℝ → ℝ≥0) : AuxNs3837 p (aux_sym_709 r ω c) := by
  intro i j μ _
  simp only [aux_sym_709, Pi.add_apply, Pi.smul_apply]
  refine add_le_add (nsmul_le_nsmul_left zero_le ?_) le_rfl
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

omit [Fact p.Prime] in
theorem measurable_nnreal_le_of_finset_lem {κ : Type} (U : κ → Set ℝ) (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ aux_decl_165 p) (a : κ → ℝ≥0)
    (T : Finset κ) : Measurable (∑ k ∈ T, a k • aux_sym_9676 (U k)) ∧ ∃ B : ℝ≥0, ∀ μ, (∑ k ∈ T, a k • aux_sym_9676 (U k)) μ ≤ B := by
  have hg : ∀ k, Measurable (aux_sym_9676 (U k)) := fun k =>
    measurable_real_toNNReal.indicator (hU k).1.measurableSet
  have hb : ∀ k μ, aux_sym_9676 (U k) μ ≤ (p : ℝ≥0) := by
    intro k μ
    by_cases hμ : μ ∈ U k
    · simp only [aux_sym_9676, Set.indicator_of_mem hμ]
      have h := ((hU k).2 hμ).2
      exact Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast h.le)
    · simp [aux_sym_9676, Set.indicator_of_notMem hμ]
  have hm := Finset.measurable_sum T (fun k _ => (hg k).const_smul (a k))
  have e : (∑ k ∈ T, a k • aux_sym_9676 (U k)) = fun μ => ∑ k ∈ T, (a k • aux_sym_9676 (U k)) μ := by
    funext μ
    exact Finset.sum_apply μ T _
  refine ⟨e ▸ hm, ⟨∑ k ∈ T, a k * p, fun μ => ?_⟩⟩
  rw [Finset.sum_apply]
  exact Finset.sum_le_sum fun k _ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hb k μ) zero_le

theorem sum_eq_zero_of_nnreal_finset_lem_3 {κ : Type} (U : κ → Set ℝ) (hdisj : Pairwise (Function.onFun Disjoint U)) (a : κ → ℝ≥0)
    {T : Finset κ} {k : κ} (hk : k ∉ T) : ∀ μ ∈ U k, (∑ j ∈ T, a j • aux_sym_9676 (U j)) μ = 0 := by
  intro μ hμ
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  have h_step_14393 : μ ∉ U j := fun h' => Set.disjoint_left.1 (hdisj hjk) h' hμ
  simp [aux_sym_9676, Set.indicator_of_notMem h_step_14393]

def auxDef_11196 (r : ℕ) (U : Set ℝ) : aux_decl_584 r := fun _ => aux_sym_9833.Cone.auxDef_5939 1 (aux_sym_9676 U)

omit [W.IsDense] in
theorem aux_lem_18908 (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) :
    auxDef_3059 1 (auxDef_11196 r U) := fun _ =>
  aux_sym_9833.Cone.AuxNs6610.of_measurable_lem_11 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl

theorem eq_of_nnreal_lem_114 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ aux_decl_165 p)
    (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) (ι : ℕ ↪ ℕ) :
    aux_sym_9833.Cone.aux_decl_413 S 1 (auxDef_11196 r U) (zmodDef_278 ι r) = S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) := by
  rw [aux_sym_4249.AuxNs4096.MeasureSubmoduleNs3.aux_eq_lem_11951, S.aux_eq_lem_9565 h_step_6258.pf (fun _ => le_rfl)]
  simp only [aux_sym_9833.Cone.aux_decl_413, aux_sym_10109.aux_sym_6809]
  refine aux_eq_lem_11186 fun α _ => ?_
  have hc : aux_sym_9833.aux_sym_23 p (aux_sym_9676 U) = aux_sym_9676 U := by simpa using aux_sym_9833.Cone.AuxNs6610.eq_of_nnreal_lem_553 (p := p) hUI 1
  have hf : (fun ω => zmodDef_278 ι r ω α) = aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p 0) (α : ℕ)) := by
    funext ω
    simp only [zmodDef_278, AuxNs1518.aux_lem_32901]
  rw [hf]
  simp [aux_sym_9833.zmodPrimeNnrealDef_6, aux_sym_9833.Cone.auxDef_5939, hc, auxDef_11196]

omit [W.IsDense] [Fact p.Prime] in
theorem nnreal_eq_lem_5 (U : Set ℝ) (δ σ : ℝ≥0) :
    nnrealDef_10 r U δ σ = δ • auxDef_280 r 1 (aux_sym_9676 U) + (σ - δ * (r : ℝ≥0) / 2) • auxDef_11196 r U := by
  funext i j μ
  by_cases hj : j < 1
  · simp only [nnrealDef_10, auxDef_280, auxDef_11196, aux_sym_9833.Cone.auxDef_5939, hj, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    ring
  · simp [nnrealDef_10, auxDef_280, auxDef_11196, aux_sym_9833.Cone.auxDef_5939, hj]

theorem nnreal_lem_4 (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p)
    (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) (ι : ℕ ↪ ℕ) (δ σ : ℝ≥0) (w : AuxNs269) :
    zmodDef_159 S 1 (nnrealDef_10 r U δ σ) (zmodDef_278 ι r) w =
      δ • zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (zmodDef_278 ι r) w ⊞₂ (σ - δ * (r : ℝ≥0) / 2) • S.aux_sym_10777 (aux_sym_9676 U) ι (low p 0 (r + 1)) := by
  have hU := AuxNs1876.aux_lem_3949 (r := r) hW hUo hUI
  have hK := aux_lem_18908 (r := r) hW hUo hUI
  have aux_sym_5944 : AuxNs2909 (zmodDef_278 (p := p) ι r) := AuxNs1876.aux_lem_29704
  have h_step_51827 : auxDef_3059 1 (δ • auxDef_280 r 1 (aux_sym_9676 U)) := fun i => aux_sym_9833.AuxNs2231.of_nnreal_lem_350 _ (hU i)
  have h_step_55273 : auxDef_3059 1 ((σ - δ * (r : ℝ≥0) / 2) • auxDef_11196 r U) := fun i => aux_sym_9833.AuxNs2231.of_nnreal_lem_350 _ (hK i)
  rw [nnreal_eq_lem_5, aux_eq_lem_12746 S h_step_51827 h_step_55273 aux_sym_5944, eq_of_nnreal_lem_439 S hU _ aux_sym_5944, eq_of_nnreal_lem_439 S hK _ aux_sym_5944,
    aux_eq_lem_16253 S hK (fun _ => rfl) aux_sym_5944, eq_of_nnreal_lem_114 S hUI h_step_6258]

theorem of_nnreal_lem_340 (hW : aux_sym_9833.auxDef_5356) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (δ σ : ℝ≥0) :
    auxDef_3059 1 (nnrealDef_10 r U δ σ) := by
  rw [nnreal_eq_lem_5]
  intro i
  have hU := AuxNs1876.aux_lem_3949 (r := r) hW hUo hUI i
  have hK := aux_lem_18908 (r := r) hW hUo hUI i
  simp only [Pi.add_apply, Pi.smul_apply]
  exact aux_sym_9833.AuxNs2231.of_nnreal_lem_154 (aux_sym_9833.AuxNs2231.of_nnreal_lem_350 _ hU) (aux_sym_9833.AuxNs2231.of_nnreal_lem_350 _ hK)

omit [Fact p.Prime] in
theorem aux_le_lem_8580 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) (μ : ℝ) : (aux_sym_9676 U μ : ℝ) ≤ p := by
  unfold aux_sym_9676
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    have h2 := (hUI h).2
    simp only [Real.coe_toNNReal']
    exact max_le h2.le (Nat.cast_nonneg p)
  · rw [Set.indicator_of_notMem h]
    simp

omit [Fact p.Prime] in
theorem aux_eq_zero_lem_898 {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) {μ : ℝ} (h : μ ∉ aux_decl_165 p) : aux_sym_9676 U μ = 0 := by
  unfold aux_sym_9676
  exact Set.indicator_of_notMem (fun hm => h (hUI hm)) _

omit [Fact p.Prime] in
theorem integrable_lem_11 {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) :
    Integrable (fun μ => (aux_sym_9676 U μ : ℝ) ^ 2) (measureEnnrealDef p) := by
  have : IsFiniteMeasure (measureEnnrealDef p) := AuxNs4096.AuxStruct177.aux_lem_2555
  have hm : Measurable (fun μ => (aux_sym_9676 U μ : ℝ) ^ 2) := by
    unfold aux_sym_9676
    exact ((measurable_real_toNNReal.indicator hUo.measurableSet).coe_nnreal_real).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((p : ℝ) ^ 2) (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (aux_le_lem_8580 hUI μ) 2

theorem nnreal_eq_lem_14 {δ σ : ℝ≥0} (h : δ * (r : ℝ≥0) / 2 ≤ σ) (i : Fin (r + 1)) :
    ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2) : ℝ≥0) : ℝ) = (δ : ℝ) * AuxNs829.aux_sym_7793 r i + σ := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub h, NNReal.coe_natCast, Nat.cast_sub hi]
  simp only [AuxNs829.aux_sym_7793, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  ring

theorem integral_sum_of_nnreal_lem {U : Set ℝ} (hUI : U ⊆ aux_decl_165 p) {δ σ : ℝ≥0} (h : δ * (r : ℝ≥0) / 2 ≤ σ) :
    primeSumDef p 1 (nnrealDef_10 r U δ σ) (nnrealDef_10 r U δ σ) =
      ∑ i : Fin (r + 1), ((δ : ℝ) * AuxNs829.aux_sym_7793 r i + σ) ^ 2 * ∫ μ in aux_decl_165 p, (aux_sym_9676 U μ : ℝ) ^ 2 ∂measureEnnrealDef p := by
  unfold primeSumDef
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_step_26491 : aux_sym_9833.aux_sym_23 p (nnrealDef_10 r U δ σ i 0) =
      (δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • aux_sym_9676 U := by
    funext μ
    unfold aux_sym_9833.aux_sym_23 nnrealDef_10 aux_sym_9833.Cone.auxDef_5939
    simp only [zero_lt_one, ite_true]
    by_cases hμ : μ ∈ aux_decl_165 p
    · rw [Set.indicator_of_mem hμ]
    · rw [Set.indicator_of_notMem hμ]
      simp [aux_eq_zero_lem_898 hUI hμ]
  simp only [aux_sym_9833.Cone.aux_decl_156, Finset.sum_range_one]
  rw [h_step_26491]
  unfold integralPrimeNnrealDef
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun μ hμ => by simp [aux_eq_zero_lem_898 hUI hμ]),
    ← nnreal_eq_lem_14 h i, ← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem nnreal_sum_le_of_zmod_lem (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → ℝ≥0) :
    aux_sym_3839 N a * (r : ℝ≥0) / 2 ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := by
  have h1 := sum_le_lem_209 N a
  calc aux_sym_3839 N a * (r : ℝ≥0) / 2 ≤ (∑ v ∈ N, a v) * (r : ℝ≥0) / 2 := by gcongr
    _ = ∑ v ∈ N, (r : ℝ≥0) * a v / 2 := by rw [Finset.sum_mul, Finset.sum_div]; simp only [mul_comm]
    _ ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := Finset.sum_le_sum fun v _ => le_add_self


theorem nnreal_eq_zero_of_zmod_finset_lem_2 (N : Finset (OnePoint (ZMod p))) : aux_sym_3839 N (fun _ => (0 : ℝ≥0)) = 0 :=
  le_antisymm ((sum_le_lem_209 N _).trans (by simp)) zero_le

theorem nnreal_sum_mem_of_zmod_lem_2 {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → κ → ℝ≥0)
    {μ : ℝ} (hμ : μ ∈ aux_decl_165 p) :
    ∑ i : Fin (r + 1), ((aux_sym_9833.Cone.zmodNnrealFinsetDef_25 N (fun v => aux_sym_9833.Cone.auxDef_5939 1 (∑ k, a v k • aux_sym_9676 (U k))) 0 μ : ℝ) *
        AuxNs829.aux_sym_7793 r i + ∑ v ∈ N, (((aux_sym_9833.Cone.auxDef_5939 1 (∑ k, b v k • aux_sym_9676 (U k))) 0 μ : ℝ) +
          r * ((aux_sym_9833.Cone.auxDef_5939 1 (∑ k, a v k • aux_sym_9676 (U k))) 0 μ : ℝ) / 2)) ^ 2 =
      ∑ k, ∑ i : Fin (r + 1), ((aux_sym_3839 N (fun v => a v k) : ℝ) * AuxNs829.aux_sym_7793 r i +
        ((∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2) : ℝ≥0) : ℝ)) ^ 2 * (aux_sym_9676 (U k) μ : ℝ) ^ 2 := by
  classical
  have hm : μ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact lt_trans zero_lt_one hμ.1
  simp only [aux_sym_9833.Cone.zmodNnrealFinsetDef_25, aux_sym_9833.Cone.auxDef_5939, zero_lt_one, ite_true, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases h : ∃ k, μ ∈ U k
  · obtain ⟨aux_sym_5270, aux_sym_6142⟩ := h
    have hg : ∀ k, aux_sym_9676 (U k) μ = if k = aux_sym_5270 then μ.toNNReal else 0 := by
      intro k
      split_ifs with hk
      · subst hk
        unfold aux_sym_9676
        rw [Set.indicator_of_mem aux_sym_6142]
      · unfold aux_sym_9676
        exact Set.indicator_of_notMem (fun hk' => Set.disjoint_left.mp (hdisj hk) hk' aux_sym_6142) _
    simp only [hg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hf : (fun v => a v aux_sym_5270 * μ.toNNReal / μ.toNNReal) = fun v => a v aux_sym_5270 := by
      funext v
      exact mul_div_cancel_right₀ _ hm
    rw [hf, Finset.sum_eq_single aux_sym_5270 (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ aux_sym_5270) h)]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    have hs : ∑ v ∈ N, ((b v aux_sym_5270 : ℝ) * μ.toNNReal + r * ((a v aux_sym_5270 : ℝ) * μ.toNNReal) / 2) =
        (μ.toNNReal : ℝ) * ∑ v ∈ N, ((b v aux_sym_5270 : ℝ) + r * (a v aux_sym_5270 : ℝ) / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hs]
    ring
  · simp only [not_exists] at h
    have hg : ∀ k, aux_sym_9676 (U k) μ = 0 := fun k => by
      unfold aux_sym_9676
      exact Set.indicator_of_notMem (h k) _
    simp only [hg, mul_zero, Finset.sum_const_zero, zero_div, nnreal_eq_zero_of_zmod_finset_lem_2, NNReal.coe_zero, add_zero,
      zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]

theorem nnreal_sum_le_of_zmod_lem_2 {κ : Type} [Fintype κ] (U : κ → Set ℝ) (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ aux_decl_165 p)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → κ → ℝ≥0) :
    ∑ k, primeSumDef p 1 (nnrealDef_10 r (U k) (aux_sym_3839 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2)))
        (nnrealDef_10 r (U k) (aux_sym_3839 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2))) ≤
      bound p r N (fun v => aux_sym_9833.Cone.auxDef_5939 1 (∑ k, a v k • aux_sym_9676 (U k)))
        (fun v => aux_sym_9833.Cone.auxDef_5939 1 (∑ k, b v k • aux_sym_9676 (U k))) 0 := by
  classical
  have h_step_41930 : MeasurableSet (aux_decl_165 p) := aux_sym_9833.Cone.measurable_lem_43
  have hint : ∀ k (c : ℝ), Integrable (fun μ => c * (aux_sym_9676 (U k) μ : ℝ) ^ 2) ((measureEnnrealDef p).restrict (aux_decl_165 p)) :=
    fun k c => ((integrable_lem_11 (hU k).1 (hU k).2).integrableOn).const_mul c
  apply le_of_eq
  unfold bound
  rw [setIntegral_congr_fun h_step_41930 (fun μ hμ => nnreal_sum_mem_of_zmod_lem_2 U hdisj N a b hμ),
    integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ => hint k _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_sum_of_nnreal_lem (hU k).2 (nnreal_sum_le_of_zmod_lem N _ _), integral_finsetSum _ (fun i _ => hint k _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]

end aux_sym_10207.MeasurableMeasureNs63
