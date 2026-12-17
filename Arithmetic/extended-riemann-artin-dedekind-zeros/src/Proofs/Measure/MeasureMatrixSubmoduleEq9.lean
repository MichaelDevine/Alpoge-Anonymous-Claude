module
public import Proofs.Measure.MeasureZmodPrime76
public import Proofs.Measure.MeasurePrimeNnreal5
public import Proofs.Measure.MeasureMatrixDetEq8
public import Proofs.Measure.MeasurableMeasureIntegrable85
public import Proofs.Measure.MeasureSubmoduleZmodEq8

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.AuxNs829.AuxNs1876.MeasureMatrixNs8
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs829.AuxNs1876

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {r : ℕ}
  {U : Set ℝ} {lam : ℝ≥0} {ι : ℕ ↪ ℕ}

variable {γ : ℝ → ℝ≥0}

omit [W.IsDense] in
private theorem zmod_eq_of_lin_indep_lem {c c' : aux_sym_7019 p 0} (hc : auxDef_11798 c) (hc' : auxDef_11798 c')
    (h : ¬ LinearIndependent (ZMod p) ![zmodDef_53 c, zmodDef_53 c']) :
    ∃ β : (ZMod (p ^ (0 + 1)))ˣ, c' = (β : ZMod (p ^ (0 + 1))) • c := by
  have hx := aux_iff_lem_491.1 hc
  have hy := aux_iff_lem_491.1 hc'
  rw [LinearIndependent.pair_iff] at h
  push Not at h
  obtain ⟨s, t, hst, aux_sym_8036⟩ := h
  have ht : t ≠ 0 := by
    intro ht
    subst ht
    have hs : s ≠ 0 := fun h => aux_sym_8036 h rfl
    simp only [_root_.zero_smul, add_zero] at hst
    exact hx ((smul_eq_zero.1 hst).resolve_left hs)
  set b : ZMod p := -s / t with hb
  have hyb : zmodDef_53 c' = b • zmodDef_53 c := by
    have : t • zmodDef_53 c' = -(s • zmodDef_53 c) := eq_neg_of_add_eq_zero_right hst
    rw [hb, div_eq_mul_inv, mul_comm, mul_smul, neg_smul, ← this, smul_smul, inv_mul_cancel₀ ht, one_smul]
  have aux_sym_989 : b ≠ 0 := by
    intro h0
    rw [h0, _root_.zero_smul] at hyb
    exact hy hyb
  have hbij := zmod_bijective_lem_5 (p := p) (0 + 1)
  obtain ⟨h_step_31829, h_step_45916⟩ := hbij.2 fun _ => b
  have hd : aux_sym_1611 p 0 h_step_31829 = b := congrFun h_step_45916 0
  have hinj : ∀ x y : ZMod (p ^ (0 + 1)), aux_sym_1611 p 0 x = aux_sym_1611 p 0 y → x = y := by
    intro x y hxy
    refine hbij.1 (funext fun i => ?_)
    have : i = 0 := Fin.ext (by omega)
    subst this
    exact hxy
  have hu : IsUnit h_step_31829 := (aux_sym_8872 (p := p) (n := 0) h_step_31829).2 (by rw [hd]; exact aux_sym_989)
  refine ⟨hu.unit, ?_⟩
  ext l
  apply hinj
  have e1 := congrArg (fun v => v l) hyb
  simp only [zmodDef_53, Finsupp.mapRange_apply, Finsupp.smul_apply, smul_eq_mul] at e1
  rw [e1, IsUnit.unit_spec, Finsupp.smul_apply, smul_eq_mul, aux_sym_2518, hd]

omit [W.IsDense] in
private theorem of_lin_indep_zmod_lem_3 {c c' : aux_sym_7019 p 0} (h : LinearIndependent (ZMod p) ![zmodDef_53 c, zmodDef_53 c']) :
    Indep (aux_sym_4243 ι c) (aux_sym_4243 ι c') := by
  have hu := of_lin_indep_zmod_lem_4 (p := p) (n := 0) (ι := ι) ![c, c'] (by
    convert h using 1
    funext i
    fin_cases i <;> rfl)
  have hu2 := aux_sym_1069.aux_lem_17925 hu (piFinTwoEquiv fun _ => ZMod (p ^ (0 + 1)))
  exact (aux_sym_3104.1 hu2).2.2

omit [W.IsDense] in
private theorem eq_of_nnreal_lem_28 {f : ℝ → ℝ≥0} (hf : aux_sym_8188 p f) : integralPrimeNnrealDef p f (nnrealIndicatorDef_3 p) = integralPrimeNnrealDef_3 p f := by
  unfold integralPrimeNnrealDef integralPrimeNnrealDef_3
  refine integral_congr_ae (Filter.Eventually.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp [nnrealIndicatorDef_3, Set.indicator_of_mem hμ]
  · simp [nnrealIndicatorDef_3, Set.indicator_of_notMem hμ, hf.2 μ hμ]

private theorem eq_zero_of_nnreal_lem_15 {c c' : aux_sym_7019 p 0} (hc : auxDef_11798 c) (hc' : auxDef_11798 c') {f f' : ℝ → ℝ≥0} (hf : aux_sym_8188 p f)
    (hf' : aux_sym_8188 p f') (hff : integralPrimeNnrealDef p f f' = 0) :
    aux_sym_6129 (S.G f 1 1 (aux_sym_4243 ι c)) (S.G f' 1 1 (aux_sym_4243 ι c')) = 0 := by
  have hE : AuxNs2909 (aux_sym_4243 ι c) := aux_lem_10788 hc
  have h_step_42058 : AuxNs2909 (aux_sym_4243 ι c') := aux_lem_10788 hc'
  by_cases hli : LinearIndependent (ZMod p) ![zmodDef_53 c, zmodDef_53 c']
  · have hi := of_lin_indep_zmod_lem_3 (ι := ι) hli
    have hx := (S.aux_lem_5543 (n := 1) hE).2 _ (Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩))
    have hy := (S.aux_lem_5543 (n := 1) h_step_42058).2 _ (Cone.gen (Or.inl ⟨f', 1, hf', le_rfl, rfl⟩))
    exact aux_eq_zero_lem_338 hi hx.1 hx.2 hy.2
  · obtain ⟨β, rfl⟩ := zmod_eq_of_lin_indep_lem hc hc' hli
    have e : aux_sym_4243 ι ((β : ZMod (p ^ (0 + 1))) • c) = fun ω => (β : ZMod (p ^ 1)) * aux_sym_4243 ι c ω := aux_eq_lem_4425 ι _ _
    rw [e, S.aux_sym_2542 hf' le_rfl β hE, S.gram f f' 1 1 1 _ hf hf' le_rfl le_rfl hE, hff, mul_zero]

private theorem le_of_nnreal_lem_85 {c c' : aux_sym_7019 p 0} (hc : auxDef_11798 c) (hc' : auxDef_11798 c') {f : ℝ → ℝ≥0} (hf : aux_sym_8188 p f) :
    0 ≤ aux_sym_6129 (S.G f 1 1 (aux_sym_4243 ι c)) (aux_sym_5108 D 1 (aux_sym_4243 ι c')) := by
  have hE : AuxNs2909 (aux_sym_4243 ι c) := aux_lem_10788 hc
  have h_step_42058 : AuxNs2909 (aux_sym_4243 ι c') := aux_lem_10788 hc'
  by_cases hli : LinearIndependent (ZMod p) ![zmodDef_53 c, zmodDef_53 c']
  · have hi := of_lin_indep_zmod_lem_3 (ι := ι) hli
    have hx := (S.aux_lem_5543 (n := 1) hE).2 _ (Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩))
    have hy := (S.aux_lem_5543 (n := 1) h_step_42058).2 _ (Cone.gen (Or.inr (Or.inl rfl)))
    exact (aux_eq_zero_lem_338 hi hx.1 hx.2 hy.2).ge
  · obtain ⟨β, rfl⟩ := zmod_eq_of_lin_indep_lem hc hc' hli
    have e : aux_sym_4243 ι c = fun ω => ((β⁻¹ : (ZMod (p ^ 1))ˣ) : ZMod (p ^ 1)) * aux_sym_4243 ι ((β : ZMod (p ^ (0 + 1))) • c) ω := by
      funext ω
      have h0 := congrFun (aux_eq_lem_4425 ι (β : ZMod (p ^ (0 + 1))) c) ω
      show aux_sym_198 _ ι c ω = _ * aux_sym_198 _ ι ((β : ZMod (p ^ (0 + 1))) • c) ω
      rw [h0, ← mul_assoc, Units.inv_mul, one_mul]
    rw [e, S.aux_sym_2542 hf le_rfl _ h_step_42058]
    have hK := (S.aux_lem_5543 (n := 1) h_step_42058).1
    have hGf : S.G f 1 1 (aux_sym_4243 ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.aux_sym_1281 1 (aux_sym_4243 ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inl ⟨f, 1, hf, le_rfl, rfl⟩)
    have aux_sym_4939 : S.G (nnrealIndicatorDef_3 p) 1 1 (aux_sym_4243 ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.aux_sym_1281 1 (aux_sym_4243 ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inl ⟨nnrealIndicatorDef_3 p, 1, aux_lem_31020, le_rfl, rfl⟩)
    have hR : aux_sym_5108 D 1 (aux_sym_4243 ι ((β : ZMod (p ^ (0 + 1))) • c)) ∈ {x | Cone (S.aux_sym_1281 1 (aux_sym_4243 ι ((β : ZMod (p ^ (0 + 1))) • c))) x} :=
      Cone.gen (Or.inr (Or.inl rfl))
    have e2 := hK.add _ aux_sym_4939 _ hR _ hGf
    rw [S.aux_eq_lem_3887 h_step_42058, aux_sym_876, S.aux_sym_3703 hf le_rfl h_step_42058, S.gram f (nnrealIndicatorDef_3 p) 1 1 1 _ hf aux_lem_31020 le_rfl le_rfl h_step_42058,
      eq_of_nnreal_lem_28 hf] at e2
    norm_num at e2
    linarith

private theorem finset_lem_23 (h_step_6258 : AuxNs149 p γ lam) (d : ℕ) :
    (aux_sym_4518 (Finset.range d) fun l => S.co γ lam 1 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p 0))) =
      S.aux_sym_10777 (lam • nnrealIndicatorDef_3 p - γ) ι (low p 0 d) ⊞₂ lam • aux_sym_4518 (Finset.range d) fun l => aux_sym_5108 D 1 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p 0)) := by
  have hγ' : aux_sym_8188 p (lam • nnrealIndicatorDef_3 p - γ) := (aux_sym_8188.smul aux_lem_31020 lam).aux_sym_60 h_step_6258.pf.1.1
  have hU : AuxNs2909 fun ω (l : Fin d) => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p 0) ω := by
    have h := aux_lem_18355 (ι := ι) (1 : aux_sym_2902 p 0) d
    have e : (fun ω (l : Fin d) => aux_sym_4243 ι (aux_sym_1256.aux_sym_53 (1 : aux_sym_2902 p 0) l) ω) =
        fun ω (l : Fin d) => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p 0) ω := by
      funext ω l
      rw [AuxNs1518.aux_lem_32901]
    rwa [e] at h
  obtain ⟨ℒ, h_step_50765, hmem, -, -⟩ := S.eq_zero_of_zmod_lem_25 (E := fun (l : Fin d) => aux_sym_4243 ι (aux_sym_253 (l : ℕ) : aux_sym_7019 p 0)) hU
  have aux_sym_5944 : ∀ l ∈ Finset.range d, S.Z (lam • nnrealIndicatorDef_3 p - γ) 1 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p 0)) ∈ ℒ := by
    intro l hl
    have hl' : l < d := Finset.mem_range.1 hl
    refine hmem ⟨l, hl'⟩ _ (Cone.gen ?_)
    left
    exact ⟨lam • nnrealIndicatorDef_3 p - γ, 1, hγ', le_rfl, (congrFun (S.eq_of_nnreal_lem_527 (lam • nnrealIndicatorDef_3 p - γ) 1) _).symm⟩
  have hR : ∀ l ∈ Finset.range d, lam • aux_sym_5108 D 1 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p 0)) ∈ ℒ := by
    intro l hl
    have hl' : l < d := Finset.mem_range.1 hl
    refine hmem ⟨l, hl'⟩ _ (Cone.smul lam (Cone.gen ?_))
    right; left; rfl
  have e1 : (aux_sym_4518 (Finset.range d) fun l => S.co γ lam 1 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p 0))) =
      aux_sym_4518 (Finset.range d) fun l =>
        S.Z (lam • nnrealIndicatorDef_3 p - γ) 1 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p 0)) ⊞₂ lam • aux_sym_5108 D 1 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p 0)) := rfl
  rw [e1, h_step_50765.aux_sym_8544 aux_sym_5944 hR, aux_sym_670, aux_sym_4249.AuxNs4096.MeasureSubmoduleNs3.finset_lem_34 S hγ' d]
  congr 1
  refine aux_eq_lem_11186 fun l _ => ?_
  exact (congrFun (S.eq_of_nnreal_lem_527 (lam • nnrealIndicatorDef_3 p - γ) 1) _).symm

omit [Fact p.Prime] in
private theorem aux_mem_lem_384 {l d : ℕ} (h : l < d) : (aux_sym_253 l : aux_sym_7019 p 0) ∈ aux_sym_4249.AuxNs4096.low p 0 d :=
  Finsupp.single_mem_supported _ _ h

private theorem aux_lem_29658 (l : ℕ) : auxDef_11798 (aux_sym_253 l : aux_sym_7019 p 0) := by
  rw [aux_iff_lem_491]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [zmodDef_53, aux_sym_1611] at h1

private def zmodSumDef_8 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : aux_sym_7019 p 0 :=
  ∑ l : Fin (r + 1), (matrixDef_314 r (v : ZMod (p ^ (0 + 1))) α l) • (aux_sym_253 (l : ℕ) : aux_sym_7019 p 0)

omit [Fact p.Prime] in
private theorem aux_eq_lem_11603 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : (zmodSumDef_8 (p := p) r v α) (α : ℕ) = 1 := by
  unfold zmodSumDef_8
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single α]
  · simp [matrixDef_314]
  · intro l _ hl
    have : (l : ℕ) ≠ α := fun h => hl (Fin.ext h)
    simp [this]
  · simp

private theorem aux_lem_30604 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) : auxDef_11798 (zmodSumDef_8 (p := p) r v α) := by
  rw [aux_iff_lem_491]
  intro h
  have h1 := congrArg (fun b => b (α : ℕ)) h
  simp only [zmodDef_53, Finsupp.mapRange_apply, aux_eq_lem_11603, Finsupp.coe_zero, Pi.zero_apply] at h1
  simp [aux_sym_1611] at h1

omit [Fact p.Prime] in
private theorem aux_mem_lem_876 (r : ℕ) (v : ℤ) (α : Fin (r + 1)) :
    zmodSumDef_8 (p := p) r v α ∈ aux_sym_4249.AuxNs4096.low p 0 (r + 1) := by
  unfold zmodSumDef_8
  exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (aux_mem_lem_384 l.2)

omit [Fact p.Prime] in
private theorem zmod_eq_lem_83 (v : ℤ) (α : Fin (r + 1)) :
    (fun ω => aux_sym_8814 (v : ZMod (p ^ 1)) (aux_sym_225 ι r ω) α) = aux_sym_4243 ι (zmodSumDef_8 (p := p) r v α) := by
  funext ω
  unfold zmodSumDef_8 aux_sym_4243
  rw [aux_sym_7945.aux_lem_17585]
  simp [aux_sym_378, aux_sym_8814, Matrix.mulVec, dotProduct, AuxNs1876.aux_sym_225]

omit [W.IsDense] in
private theorem eq_of_zmod_nnreal_lem_74 {b : ℕ → ℝ → ℝ≥0} (hb : aux_sym_9833.AuxNs5949 1 b) (E : aux_sym_1797 → ZMod (p ^ 1)) :
    aux_sym_9833.zmodPrimeNnrealDef_6 S 1 b E = S.G (aux_sym_9833.aux_sym_23 p (b 0)) 1 1 E := by
  unfold aux_sym_9833.zmodPrimeNnrealDef_6
  rw [Finset.range_one, aux_eq_lem_1467]
  have h1 : b 1 = 0 := hb.2.2.2 1 le_rfl
  simp [h1]

omit [W.IsDense] in
private theorem finset_eq_lem_25 {a : aux_decl_584 r} (ha : auxDef_3059 1 a) (w : AuxNs269) :
    ∃ (c : Fin (r + 1) → aux_sym_7019 p 0) (σ : Fin (r + 1) → Fin (r + 1)), (∀ α, auxDef_11798 (c α)) ∧
      (∀ α, c α ∈ low p 0 (r + 1)) ∧ Function.Bijective σ ∧
      zmodDef_159 S 1 a (aux_sym_225 ι r) w = aux_sym_4518 Finset.univ fun α => S.G (aux_sym_9833.aux_sym_23 p (a (σ α) 0)) 1 1 (aux_sym_4243 ι (c α)) := by
  cases w with
  | none =>
    refine ⟨fun α => aux_sym_253 (α : ℕ), Fin.rev, fun α => aux_lem_29658 α, fun α => aux_mem_lem_384 α.2,
      Fin.rev_bijective, ?_⟩
    show aux_sym_9833.Cone.aux_decl_413 S 1 (a ∘ Fin.rev) (aux_sym_225 ι r) = _
    unfold aux_sym_9833.Cone.aux_decl_413
    congr 1
    funext α
    simp only [Function.comp_apply]
    rw [eq_of_zmod_nnreal_lem_74 S (ha (Fin.rev α))]
    rfl
  | some v =>
    refine ⟨zmodSumDef_8 r v, id, aux_lem_30604 r v, aux_mem_lem_876 r v, Function.bijective_id, ?_⟩
    show aux_sym_9833.Cone.aux_decl_413 S 1 a (fun ω => aux_sym_8814 (v : ZMod (p ^ 1)) (aux_sym_225 ι r ω)) = _
    unfold aux_sym_9833.Cone.aux_decl_413
    congr 1
    funext α
    rw [eq_of_zmod_nnreal_lem_74 S (ha α), zmod_eq_lem_83 v α]
    rfl

private theorem aux_lem_4566 (l : ℕ) : auxDef_11798 (aux_sym_253 l : aux_sym_7019 p 0) := by
  rw [aux_iff_lem_491]
  intro h
  have h1 := congrArg (fun b => b l) h
  simp [zmodDef_53, aux_sym_1611] at h1

omit [Fact p.Prime] in
private theorem aux_le_lem_5226 {a : aux_sym_7019 p 0} {d : ℕ} (ha : a ∈ aux_sym_4249.AuxNs4096.low p 0 d) :
    aux_sym_4249.AuxNs4096.aux_decl_292 a 1 ≤ aux_sym_4249.AuxNs4096.low p 0 d := by
  unfold aux_sym_4249.AuxNs4096.aux_decl_292
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.smul_mem _ _ ha

omit [W.IsDense] in
private theorem sum_le_of_finset_lem_23 {σ τ : Type} (s : Finset σ) (t : Finset τ) (u : σ → W.M.F) (v : τ → W.M.F) :
    ∑ i ∈ s, ∑ j ∈ t, aux_sym_6129 (u i) (v j) ≤ aux_sym_6129 (aux_sym_4518 s u) (aux_sym_4518 t v) := by
  calc ∑ i ∈ s, ∑ j ∈ t, aux_sym_6129 (u i) (v j) ≤ ∑ i ∈ s, aux_sym_6129 (u i) (aux_sym_4518 t v) :=
        Finset.sum_le_sum fun i _ => aux_sym_4249.aux_sym_1256.sum_lem_175 (u i) t v
    _ = ∑ i ∈ s, aux_sym_6129 (aux_sym_4518 t v) (u i) := Finset.sum_congr rfl fun i _ => aux_sym_876 _ _
    _ ≤ aux_sym_6129 (aux_sym_4518 t v) (aux_sym_4518 s u) := aux_sym_4249.aux_sym_1256.sum_lem_175 _ s u
    _ = aux_sym_6129 (aux_sym_4518 s u) (aux_sym_4518 t v) := aux_sym_876 _ _

omit [W.IsDense] in
private theorem eq_zero_of_nnreal_lem_48 {f g : ℝ → ℝ≥0} (hf : ∀ μ ∈ U, f μ = 0) (hg : ∀ μ ∉ U, g μ = 0) :
    integralPrimeNnrealDef p f g = 0 := by
  have h : ∀ μ, ((f μ : ℝ) * (g μ : ℝ)) = 0 := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [hf μ hμ]
    · simp [hg μ hμ]
  unfold integralPrimeNnrealDef
  simp [h]

omit [W.IsDense] in
private theorem eq_of_nnreal_lem_552 {f : ℝ → ℝ≥0} (hf : aux_sym_8188 p f) (hfU : ∀ μ ∈ U, f μ = 0) :
    integralPrimeNnrealDef p f (lam • nnrealIndicatorDef_3 p - aux_sym_9676 U) = lam * integralPrimeNnrealDef_3 p f := by
  have h : ∀ μ, ((f μ : ℝ) * ((lam • nnrealIndicatorDef_3 p - aux_sym_9676 U) μ : ℝ)) = (lam : ℝ) * (f μ : ℝ) := by
    intro μ
    by_cases hμ : μ ∈ U
    · simp [hfU μ hμ]
    · by_cases hI : μ ∈ aux_decl_165 p
      · simp [aux_sym_9676, Set.indicator_of_notMem hμ, nnrealIndicatorDef_3, Set.indicator_of_mem hI, mul_comm]
      · simp [hf.2 μ hI]
  unfold integralPrimeNnrealDef integralPrimeNnrealDef_3
  simp_rw [h]
  exact integral_const_mul _ _

private theorem aux_le_lem_5107 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p)
    {a : aux_decl_584 r} (ha : auxDef_3059 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w u : AuxNs269) :
    0 ≤ aux_sym_6129 (zmodDef_159 S 1 a (aux_sym_225 ι r) w) (zmodDef_159 S 1 (auxDef_280 r 1 (aux_sym_9676 U)) (aux_sym_225 ι r) u) := by
  have hUT : auxDef_3059 1 (auxDef_280 r 1 (aux_sym_9676 U)) := aux_lem_3949 hW hUo hUI
  obtain ⟨c, σ, hc, -, -, hz⟩ := finset_eq_lem_25 S (ι := ι) ha w
  obtain ⟨c', σ', hc', -, -, hT⟩ := finset_eq_lem_25 S (ι := ι) hUT u
  rw [hz, hT]
  refine le_trans (le_of_eq ?_) (sum_le_of_finset_lem_23 _ _ _ _)
  refine (Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_).symm
  refine eq_zero_of_nnreal_lem_15 S (hc α) (hc' β) (aux_sym_9833.Cone.aux_lem_1847 (ha _) 0) (aux_sym_9833.Cone.aux_lem_1847 (hUT _) 0)
    (eq_zero_of_nnreal_lem_48 (U := U) (fun μ hμ => ?_) (fun μ hμ => ?_))
  · simp [aux_sym_9833.aux_sym_23, haU _ 0 μ hμ]
  · simp [aux_sym_9833.aux_sym_23, aux_eq_zero_lem_2017 _ 0 μ hμ]

private theorem aux_le_lem_1890
    (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam) {a : aux_decl_584 r} (ha : auxDef_3059 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w : AuxNs269) :
    0 ≤ aux_sym_6129 (zmodDef_159 S 1 a (aux_sym_225 ι r) w) (S.finsetDef_187 (aux_sym_9676 U) lam ι 0 (r + 1)) := by
  obtain ⟨c, σ, hc, aux_sym_446, hσ, hz⟩ := finset_eq_lem_25 S (ι := ι) ha w
  have hneg := aux_le_lem_8471 S ha (aux_lem_29704 (ι := ι)) w (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1)))
  have h_step_43938 : (aux_sym_788.aux_decl_51 (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))).aux_sym_191 W = finsetDef_215 W (finsetDef_233 (p ^ (0 + 1)) ι (r + 1)) := by
    simp [aux_sym_788.aux_sym_191, aux_sym_788.aux_decl_51]
  rw [h_step_43938] at hneg
  set z := zmodDef_159 S 1 a (aux_sym_225 ι r) w with h_step_4499
  have h_step_1612 : aux_sym_8188 p (lam • nnrealIndicatorDef_3 p - aux_sym_9676 U) := aux_sym_8188.aux_sym_60 (aux_sym_8188.smul (aux_lem_31020 (p := p)) lam) h_step_6258.pf.1.1
  set R := aux_sym_4518 (Finset.range (r + 1)) fun l => aux_sym_5108 D 1 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p 0)) with h_step_40938
  have hR : 0 ≤ aux_sym_6129 z R := by
    rw [hz]
    refine le_trans (Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun l _ => ?_) (sum_le_of_finset_lem_23 _ _ _ _)
    exact le_of_nnreal_lem_85 S (hc α) (aux_lem_4566 l) (aux_sym_9833.Cone.aux_lem_1847 (ha _) 0)
  set Z' := S.aux_sym_10777 (lam • nnrealIndicatorDef_3 p - aux_sym_9676 U) ι (low p 0 (r + 1)) with h_step_30936
  have aux_sym_5944 : (lam : ℝ) * aux_sym_8858 p 1 a ≤ aux_sym_6129 z Z' := by
    rw [hz, aux_sym_876]
    refine le_trans (le_of_eq ?_) (aux_sym_4249.aux_sym_1256.sum_lem_175 _ _ _)
    have e : ∀ α, aux_sym_6129 Z' (S.G (aux_sym_9833.aux_sym_23 p (a (σ α) 0)) 1 1 (aux_sym_4243 ι (c α))) =
        (lam : ℝ) * integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (a (σ α) 0)) := by
      intro α
      have hf : aux_sym_8188 p (aux_sym_9833.aux_sym_23 p (a (σ α) 0)) := aux_sym_9833.Cone.aux_lem_1847 (ha (σ α)) 0
      rw [aux_sym_876, ← S.aux_eq_lem_15536 hf (hc α) le_rfl, S.eq_of_nnreal_lem_539 hf h_step_1612 (aux_le_lem_5226 (aux_sym_446 α)),
        aux_eq_lem_9765 (hc α) le_rfl, eq_of_nnreal_lem_552 hf (fun μ hμ => by simp [aux_sym_9833.aux_sym_23, haU _ 0 μ hμ])]
      simp
    simp_rw [e, ← Finset.mul_sum]
    congr 1
    unfold aux_sym_8858 aux_sym_9833.Cone.aux_sym_127
    simp only [Finset.range_one, Finset.sum_singleton]
    exact (hσ.sum_comp fun i => integralPrimeNnrealDef_3 p (aux_sym_9833.aux_sym_23 p (a i 0))).symm
  have hsplit := finset_lem_23 S (ι := ι) h_step_6258 (r + 1)
  unfold aux_sym_10109.finsetDef_187
  erw [hsplit]
  have h1 := aux_lem_27896 z (Z' ⊞₂ lam • R) (lam • finsetDef_215 W (finsetDef_233 (p ^ (0 + 1)) ι (r + 1)))
  have h2 := aux_lem_27896 z Z' (lam • R)
  rw [eq_of_nnreal_lem_359] at h1 h2
  have hl : (0 : ℝ) ≤ lam := NNReal.coe_nonneg _
  nlinarith [mul_nonneg hl hR, mul_nonneg hl (by linarith : (0:ℝ) ≤ aux_sym_6129 z (finsetDef_215 W (finsetDef_233 (p ^ (0 + 1)) ι (r + 1))) + aux_sym_8858 p 1 a)]

theorem aux_le_lem_559 (hW : aux_sym_9833.auxDef_5356) (hUo : IsOpen U) (hUI : U ⊆ aux_decl_165 p) (h_step_6258 : AuxNs149 p (aux_sym_9676 U) lam)
    {a : aux_decl_584 r} (ha : auxDef_3059 1 a) (haU : ∀ i j, ∀ μ ∈ U, a i j μ = 0) (w u : AuxNs269) :
    0 ≤ aux_sym_6129 (zmodDef_159 S 1 a (aux_sym_225 ι r) w) (aux_sym_283 S U lam ι r u) := by
  have hT := aux_le_lem_5107 S (ι := ι) hW hUo hUI ha haU w u
  have hV := aux_le_lem_1890 S (ι := ι) h_step_6258 ha haU w
  unfold aux_sym_283
  refine le_trans ?_ (aux_lem_27896 _ _ _)
  rw [eq_of_nnreal_lem_359]
  have : (0 : ℝ) ≤ (((r : ℝ≥0) / 2 : ℝ≥0) : ℝ) := NNReal.coe_nonneg _
  nlinarith

end aux_sym_10207.AuxNs829.AuxNs1876.MeasureMatrixNs8
