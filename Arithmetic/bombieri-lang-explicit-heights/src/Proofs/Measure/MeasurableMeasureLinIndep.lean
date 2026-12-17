module

public import Proofs.Measure.MeasureIntegrableIntegralMem
public import Proofs.Measure.MeasureZmodPrimeDefs9

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs5099
open aux_sym_10020 AuxNs355
variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} (B : AuxNs857 p M) (N : Finset (OnePoint (ZMod p)))
  (s : OnePoint (ZMod p)) {γ γ' : ℝ → ℝ≥0}

def aux_sym_4076 (γ : ℝ → ℝ≥0) : M.F := field B (hom (aux_sym_363 N) γ) fun t => hom (aux_sym_10411 N s t) γ
def aux_decl_308 (γ : ℝ → ℝ≥0) (μ : ℝ) : OnePoint (ZMod p) := aux_decl_26 N (γ μ / μ.toNNReal) s

theorem aux_lem_26136 (hγ : aux_sym_5666 p γ) (h : ∀ μ, γ μ ≠ 0 → γ μ = γ' μ) :
    AuxNs1035 (aux_decl_308 N s γ') (hom (aux_sym_363 N) γ) fun t => hom (aux_sym_10411 N s t) γ where
  base := (card_lem_38 N).aux_lem_16368 hγ
  aux_sym_10411 t := (card_lem_41 N s t).aux_lem_16368 hγ
  supp t μ h0 := by rw [aux_decl_308, ← h μ (aux_ne_zero_lem_296 N s t h0).1, (aux_ne_zero_lem_296 N s t h0).2]
theorem aux_sym_1605 (hγ : aux_sym_5666 p γ) : AuxNs1035 (aux_decl_308 N s γ) (hom (aux_sym_363 N) γ) fun t => hom (aux_sym_10411 N s t) γ :=
  aux_lem_26136 N s hγ fun _ _ => rfl
theorem aux_lem_5677 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    AuxNs1035 (aux_decl_308 N s (γ + γ')) (hom (aux_sym_363 N) γ) (fun t => hom (aux_sym_10411 N s t) γ) ∧
      AuxNs1035 (aux_decl_308 N s (γ + γ')) (hom (aux_sym_363 N) γ') fun t => hom (aux_sym_10411 N s t) γ' :=
  ⟨aux_lem_26136 N s hγ fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_left h],
    aux_lem_26136 N s hγ' fun μ h => by simp [(mul_eq_zero.1 (h0 μ)).resolve_right h]⟩
theorem aux_eq_lem_7460 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') (h0 : ∀ μ, γ μ * γ' μ = 0) :
    aux_sym_4076 B N s (γ + γ') = aux_sym_4076 B N s γ ⊞₂ aux_sym_4076 B N s γ' := by
  have parts := aux_lem_5677 N s hγ hγ' h0
  simp only [aux_sym_4076, (card_lem_38 N).aux_eq_lem_13212 h0, (card_lem_41 N s _).aux_eq_lem_13212 h0]
  exact parts.1.aux_eq_lem_14424 B parts.2
theorem eq_of_nnreal_indicator_lem {I : Set ℝ} (hγ : aux_sym_5666 p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0) :
    aux_sym_4076 B N s (ω • γ) = aux_sym_363 N ω • V B γ ⊞₂ aux_sym_10664 N ω • aux_sym_378 B γ (aux_decl_26 N ω s) := by
  have aux_sym_9308 : ∀ t, hom (aux_sym_10411 N s t) (ω • γ) = aux_sym_10411 N s t ω • γ := fun t => hI ▸ indicator_eq_of_nnreal_lem _ (card_lem_41 N s t).zero ω I
  have aux_sym_1131 : hom (aux_sym_363 N) (ω • γ) = aux_sym_363 N ω • γ := hI ▸ indicator_eq_of_nnreal_lem _ (card_lem_38 N).zero ω I
  rw [aux_sym_4076, (aux_sym_1605 N s (hγ.smul ω)).aux_eq_lem_15880 B (s := aux_decl_26 N ω s) fun u hu μ _ => by simp [aux_sym_9308, aux_sym_10411, hu.symm],
    aux_sym_1131, aux_sym_9308, eq_of_nnreal_lem_465 B hγ, aux_sym_378, B.aux_sym_3689 hγ _ (ne_zero_of_zmod_lem_21 _)]
  simp [aux_sym_10411]
theorem aux_lem_21164 (hγ : aux_sym_5666 p γ) (hγ' : aux_sym_5666 p γ') {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ ε) : dist (aux_sym_4076 B N s γ) (aux_sym_4076 B N s γ') ≤
      (2 + Fintype.card (OnePoint (ZMod p))) * (N.card * ε * √(B.m.real Set.univ)) := by
  have aux_sym_10973 : ∀ f, AuxNs3685 N.card f → ∀ μ ∈ Set.Ico 1 (p : ℝ), |(hom f γ μ : ℝ) - hom f γ' μ| ≤ N.card * ε :=
    fun f hf μ hμ => (hf.aux_le_lem_10461 (zero_lt_one.trans_le hμ.1)).trans
      (mul_le_mul_of_nonneg_left (h μ hμ) (Nat.cast_nonneg _))
  exact (aux_sym_1605 N s hγ).zmod_dist_le_lem_6 B (aux_sym_1605 N s hγ') (by positivity) (aux_sym_10973 _ (card_lem_38 N))
    fun t => aux_sym_10973 _ (card_lem_41 N s t)

variable {y : OnePoint (ZMod p) → M.F} (hy : ∀ v ∈ N, B.AuxNs3975 (y v))
def AuxNs67 (y : OnePoint (ZMod p) → M.F) (γ : ℝ → ℝ≥0) : Prop :=
  aux_sym_312 p N (fun v => aux_sym_378 B γ v ⊞₂ y v) s = aux_sym_4076 B N s γ ⊞₂ aux_sym_312 p N y s

theorem aux_lem_4354 : AuxNs67 B N s y 0 := by
  have h0 : aux_sym_5666 p 0 := .const 0
  have aux_sym_2265 := eq_of_nnreal_indicator_lem B N s (I := ∅) h0 (Set.indicator_empty _).symm 0
  rw [_root_.zero_smul, (card_lem_38 N).zero, aux_eq_zero_lem_1140, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_10020.nnreal_eq_zero_lem_2, aux_sym_4274] at aux_sym_2265
  rw [AuxNs67, aux_sym_2265, aux_sym_3680]
  exact aux_eq_lem_16612 N s fun v _ => by rw [aux_sym_378, aux_eq_zero_lem_1164 B h0 (ne_zero_of_zmod_lem_21 v) fun _ _ => rfl, aux_sym_3680]
include hy
theorem AuxNs67.of_nnreal_indicator_lem {I : Set ℝ} (hγ : aux_sym_5666 p γ) (hI : γ = I.indicator Real.toNNReal) (ω : ℝ≥0)
    (hγ' : aux_sym_5666 p γ') (h0 : ∀ μ, γ' μ * γ μ = 0) (h : AuxNs67 B N s y γ') : AuxNs67 B N s y (ω • γ + γ') := by
  have h_step_51736 : ∀ μ, (ω • γ) μ * γ' μ = 0 := fun μ => by
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc, mul_comm (γ μ), h0, mul_zero]
  have aux_sym_4169 : ∀ v ∈ N, aux_sym_378 B (ω • γ + γ') v ⊞₂ y v = ω • aux_sym_378 B γ v ⊞₂ (aux_sym_378 B γ' v ⊞₂ y v) := fun v aux_sym_6589 => by
    have mem : ∀ β, aux_sym_5666 p β → aux_sym_378 B β v ∈ AuxNs4442 (zmodDef_124 B fun _ => v) := fun β hβ =>
      (of_zmod_lem B _).aux_sym_208 (.inr ⟨β, v, hβ, fun _ _ => rfl, rfl⟩)
    rw [aux_sym_378, B.aux_sym_8892 (hγ.smul ω) hγ' (ne_zero_of_zmod_lem_21 v), ← B.aux_sym_3689 hγ ω (ne_zero_of_zmod_lem_21 v)]
    exact AuxNs4442.aux_lem_58 (mem _ (hγ.smul ω)) (AuxNs4442.aux_sym_4773 (mem _ hγ')) (aux_lem_29139 (hy v aux_sym_6589) _)
  have parts := aux_lem_5677 N s (hγ.smul ω) hγ' h_step_51736
  rw [AuxNs67, aux_eq_lem_16612 N s aux_sym_4169,
    card_of_zmod_nnreal_lem_3 hγ hI ω N fun v aux_sym_6589 => (aux_lem_15040 hγ' hγ h0 v).box (aux_lem_18311 hγ (hy v aux_sym_6589)), h,
    aux_eq_lem_7460 B N s (hγ.smul ω) hγ' h_step_51736, ← aux_sym_363, ← eq_of_nnreal_indicator_lem B N s hγ hI]
  exact (AuxNs4442.aux_lem_58 (parts.1.aux_sym_208 B) (AuxNs4442.aux_sym_4773 (parts.2.aux_sym_208 B))
    (aux_lem_29139 (B.aux_lem_11811.fib N y s hy) _)).symm
theorem lt_of_measurable_nnreal_lem {κ : ℝ → ℕ} (hκ : Measurable κ) (c : ℕ → ℝ≥0) (n : ℕ) :
    aux_sym_5666 p (fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0) ∧
      AuxNs67 B N s y fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
  induction n with
  | zero => simpa using ⟨.const 0, aux_lem_4354 B N s⟩
  | succ n ih =>
    have aux_sym_2265 : aux_sym_5666 p ((κ ⁻¹' {n}).indicator Real.toNNReal) := aux_sym_5666.aux_decl_6.aux_decl_155 (hκ (measurableSet_singleton n))
    have split : (fun μ => if κ μ < n + 1 then c (κ μ) * μ.toNNReal else 0) =
        c n • (κ ⁻¹' {n}).indicator Real.toNNReal + fun μ => if κ μ < n then c (κ μ) * μ.toNNReal else 0 := by
      funext μ
      rcases lt_trichotomy (κ μ) n with h | h | h
      · simp [h, h.ne, h.le]
      · simp [h]
      · simp [h.ne', h.not_gt, h.not_ge]
    rw [split]
    refine ⟨(aux_sym_2265.smul _).add ih.1, AuxNs67.of_nnreal_indicator_lem B N s hy aux_sym_2265 rfl _ ih.1 (fun μ => ?_) ih.2⟩
    by_cases h : κ μ < n <;> simp [h, Nat.ne_of_lt]

omit hy [Fact p.Prime] in
theorem measurable_le_of_nnreal_lem_4 (hγ : aux_sym_5666 p γ) {δ : ℝ≥0} (hδ : 0 < δ) : ∃ (κ : ℝ → ℕ) (n : ℕ), Measurable κ ∧
    ∀ μ ∈ Set.Ico 1 (p : ℝ), κ μ < n ∧ |(γ μ : ℝ) - κ μ * δ * μ| ≤ δ * p := by
  obtain ⟨C, hC⟩ := hγ.2
  have aux_sym_5513 : (0 : ℝ) < δ := hδ
  refine ⟨fun μ => ⌊γ μ / (δ * μ)⌋₊, ⌊(C : ℝ) / δ⌋₊ + 1,
    (hγ.1.coe_nnreal_real.div (measurable_id.const_mul _)).nat_floor, fun μ hμ => ⟨?_, ?_⟩⟩
  · refine Nat.lt_succ_of_le (Nat.floor_mono ?_)
    have : (γ μ : ℝ) ≤ C := hC ⟨μ, hμ, rfl⟩
    gcongr
    exact le_mul_of_one_le_right aux_sym_5513.le hμ.1
  · have pos : 0 < δ * μ := mul_pos aux_sym_5513 (zero_lt_one.trans_le hμ.1)
    have h₁ := (le_div_iff₀ pos).1 (Nat.floor_le (div_nonneg (γ μ).coe_nonneg pos.le))
    have h₂ := (div_lt_iff₀ pos).1 (Nat.lt_floor_add_one ((γ μ : ℝ) / (δ * μ)))
    have h₃ := mul_le_mul_of_nonneg_left hμ.2.le aux_sym_5513.le
    beta_reduce
    rw [abs_le]
    constructor <;> linarith

theorem aux_lem_258 (hγ : aux_sym_5666 p γ) : AuxNs67 B N s y γ := by
  set R := √(B.m.real Set.univ)
  set C : ℝ := (3 + Fintype.card (OnePoint (ZMod p))) * (N.card * p * R)
  have aux_sym_3679 : ∀ δ : ℝ≥0, 0 < δ →
      dist (aux_sym_312 p N (fun v => aux_sym_378 B γ v ⊞₂ y v) s) (aux_sym_4076 B N s γ ⊞₂ aux_sym_312 p N y s) ≤ δ * C := fun δ hδ => by
    obtain ⟨κ, n, hκ, h⟩ := measurable_le_of_nnreal_lem_4 hγ hδ
    obtain ⟨hγ', e⟩ := lt_of_measurable_nnreal_lem B N s hy hκ (fun j => j * δ) n
    set γ' := fun μ : ℝ => if κ μ < n then (κ μ : ℝ≥0) * δ * μ.toNNReal else 0
    have close : ∀ μ ∈ Set.Ico 1 (p : ℝ), |(γ μ : ℝ) - γ' μ| ≤ δ * p := fun μ hμ => by
      simpa [γ', (h μ hμ).1, zero_le_one.trans hμ.1] using (h μ hμ).2
    have h₁ : dist (aux_sym_312 p N (fun v => aux_sym_378 B γ v ⊞₂ y v) s) (aux_sym_312 p N (fun v => aux_sym_378 B γ' v ⊞₂ y v) s) ≤
        N.card * (δ * p * R) := by
      rw [← nsmul_eq_mul]
      refine (dist_sum_le_lem_34 N s).trans (Finset.sum_le_card_nsmul _ _ _ fun v _ => (dist_lem_19 _ _ _ _).trans ?_)
      rw [dist_self, add_zero]
      exact dist_le_lem_59 B hγ hγ' (ne_zero_of_zmod_lem_21 v) (by positivity) close
    have h₂ := (dist_lem_19 (aux_sym_4076 B N s γ) (aux_sym_312 p N y s) (aux_sym_4076 B N s γ') (aux_sym_312 p N y s)).trans_eq
      (by rw [dist_self, add_zero])
    have h₃ := aux_lem_21164 B N s hγ hγ' (by positivity) close
    rw [e] at h₁
    refine (dist_triangle_right _ _ _).trans ((add_le_add h₁ (h₂.trans h₃)).trans_eq ?_)
    simp only [C, R]
    ring
  have lim : Tendsto (fun δ : ℝ≥0 => (δ : ℝ) * C) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((NNReal.continuous_coe.mul_const C).tendsto 0).mono_left nhdsWithin_le_nhds
  exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall aux_sym_3679))

omit hy in
theorem aux_eq_lem_11902 (hγ : aux_sym_5666 p γ) : aux_sym_312 p N (aux_sym_378 B γ) s = aux_sym_4076 B N s γ := by
  have := aux_lem_258 B N s (y := fun _ => 0) (fun _ _ => B.aux_lem_11811.cone.zero) hγ
  simpa only [AuxNs67, aux_sym_4274, aux_eq_zero_lem_2115] using this

omit hy in
theorem aux_lem_4759 {d d' : auxDef_270 p} (hd : LinearIndependent (ZMod p) ![d, d']) : ∃ B' : AuxNs857 p M, B'.m = B.m ∧
    (∀ y, B.AuxNs3975 y → B'.AuxNs3975 y) ∧ ∀ γ, aux_sym_5666 p γ → ∀ v, B.F γ (zmodDef_303 p d d' v) = aux_sym_378 B' γ v := by
  obtain ⟨φ, fin, dual⟩ := aux_lem_29244 _ hd
  obtain ⟨g, hg⟩ := AuxNs6406.aux_lem_30523 _ φ fin dual
  let B' : AuxNs857 p M :=
    { B with φ := B.φ.comp (B.a.hom g), aux_sym_6360 := fun ι _ S => (B.aux_sym_6360 ι _).trans (B.a.aux_sym_6360 g ι S) }
  have hF : ∀ γ, aux_sym_5666 p γ → ∀ v ≠ 0, B'.F γ v = B.F γ (g.1 v) := fun γ hγ v aux_sym_6589 => by
    rw [aux_lem_25490 B' hγ, aux_lem_25490 B hγ, ← AuxNs112.fld_196 _ g v aux_sym_6589]; rfl
  have hH : ∀ γ, aux_sym_5666 p γ → ∀ ψ, AuxNs5229 p ψ → B'.H γ ψ = B.H γ (aux_decl_593 g ψ) := fun γ hγ ψ hψ => by
    rw [aux_sym_7207 B' hγ, aux_sym_7207 B hγ, ← AuxNs112.fld_2958 _ g ψ hψ]; rfl
  refine ⟨B', rfl, fun y hy v ψ hψ aux_sym_6589 => ?_, fun γ hγ v => ?_⟩
  · rw [hF 1 (.const 1) v fun e => aux_sym_6589 (by simp [e]), hH 1 (.const 1) ψ hψ]
    exact hy _ _ (hψ.aux_decl_593 g) (by simpa using aux_sym_6589)
  · have h₀ : g.1 (e p 0) = d := (hg 0).1
    have h₁ : g.1 (e p 1) = d' := (hg 1).1
    rw [aux_sym_378, hF γ hγ _ (ne_zero_of_zmod_lem_21 v)]
    induction v <;> simp [zmodDef_303, zmodDef_275, h₀, h₁]

end aux_sym_4249.aux_sym_1256.AuxNs5099
