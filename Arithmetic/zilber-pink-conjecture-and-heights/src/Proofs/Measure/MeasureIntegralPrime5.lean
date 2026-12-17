module

public import Proofs.Measure.MeasureZmodPrimeEq29
public import Proofs.Measure.MeasurableMeasureIntegrableLe56

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal BigOperators InnerProductSpace
noncomputable section
namespace aux_sym_4249.aux_sym_1256.AuxNs4545
open aux_sym_10020 AuxNs355 AuxNs112 MeasurableMeasureNs103
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} K} {a : AuxStruct247 (AuxNs6406 p) M}
section Rep
variable {H ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (E : ι → AuxNs112 a) (e : ι → H)
inductive aux_sym_96 : AuxNs112 a → H → Prop
  | gen (i) : aux_sym_96 (E i) (e i)
  | sum {A B C f g} : AuxNs3724 A B C → aux_sym_96 A f → aux_sym_96 B g → aux_sym_96 C (f + g)
  | diff {A B C f g} : AuxNs3724 A B C → aux_sym_96 A f → aux_sym_96 C g → aux_sym_96 B (g - f)
  | smul {A f} (c : ℝ≥0) : aux_sym_96 A f → aux_sym_96 (c • A) ((c : ℝ) • f)
  | lim {A : ℕ → AuxNs112 a} {f : ℕ → H} {B g} : (∀ k, aux_sym_96 (A k) (f k)) → AuxNs6770 A B →
      (∀ W, (∀ k, AuxNs415 (A k) W) → AuxNs415 B W) → Tendsto f atTop (𝓝 g) → aux_sym_96 B g
variable {E e} {A B W : AuxNs112 a} {f g w : H}
theorem aux_sym_96.aux_sym_258 (h : aux_sym_96 E e A f) (hW : ∀ i, AuxNs415 (E i) W) : AuxNs415 A W := by
  induction h with
  | gen i => exact hW i
  | sum hs _ _ h₁ h₂ => exact hs.aux_sym_258 h₁ h₂
  | diff hs _ _ h₁ h₂ => exact hs.aux_lem_25335 h₁ h₂
  | smul c _ h₁ => exact of_nnreal_lem_451 h₁ c
  | lim _ _ hB _ h₁ => exact hB W h₁
theorem aux_sym_96.aux_sym_881 (h : aux_sym_96 E e A f) (hW : ∀ i, AuxNs415 (E i) W)
    (hw : ∀ i, aux_sym_1324 (E i) W = ⟪e i, w⟫_ℝ) : aux_sym_1324 A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs hA hB h₁ h₂ => rw [hs.aux_sym_1324 (hA.aux_sym_258 hW) (hB.aux_sym_258 hW), h₁, h₂, inner_add_left]
  | diff hs hA hC h₁ h₂ =>
    rw [inner_sub_left, ← h₁, ← h₂,
      hs.aux_sym_1324 (hA.aux_sym_258 hW) (hs.aux_lem_25335 (hA.aux_sym_258 hW) (hC.aux_sym_258 hW))]
    ring
  | smul c _ h₁ => rw [eq_of_nnreal_lem_153, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.aux_sym_1324 W) ((hf.inner tendsto_const_nhds).congr fun k => (h₁ k).symm)
variable (hc : ∀ i j, AuxNs415 (E i) (E j)) (he : ∀ i j, aux_sym_1324 (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem aux_sym_96.aux_sym_352 (h : aux_sym_96 E e A f) (h' : aux_sym_96 E e B g) : AuxNs415 A B ∧ aux_sym_1324 A B = ⟪f, g⟫_ℝ := by
  have hB : ∀ i, AuxNs415 (E i) B := fun i => (h'.aux_sym_258 fun j => hc j i).symm
  refine ⟨h.aux_sym_258 hB, h.aux_sym_881 hB fun i => ?_⟩
  rw [aux_eq_lem_15095, h'.aux_sym_881 (fun j => hc j i) (fun j => he j i), real_inner_comm]
theorem aux_sym_96.aux_lem_575 (h : aux_sym_96 E e A f) (h' : aux_sym_96 E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_lem_143, (h.aux_sym_352 hc he h).2, (h'.aux_sym_352 hc he h').2,
    (h.aux_sym_352 hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  ring
theorem aux_exists_lem_500 : IsClosed {f | ∃ A, aux_sym_96 E e A f} := by
  refine isClosed_of_closure_subset fun g hg => ?_
  obtain ⟨f, hf, hfg⟩ := mem_closure_iff_seq_limit.1 hg
  choose A hA using hf
  obtain ⟨Y, h₁, h₂, h₃⟩ := aux_lem_21994 A (fun m k => ((hA m).aux_sym_352 hc he (hA k)).1) (by
    simpa only [Metric.cauchySeq_iff, fun m k => (hA m).aux_lem_575 hc he (hA k)] using hfg.cauchySeq)
  exact ⟨Y, .lim hA (And.intro h₁ h₂) h₃ hfg⟩
end Rep
variable {n : Measure ℝ}
structure Integral (a : AuxStruct247 (AuxNs6406 p) M) (n : Measure ℝ) where
  I : (ℝ → ℝ) → AuxNs112 a
  compat : ∀ {φ ψ}, aux_sym_7570 n φ → aux_sym_7570 n ψ → AuxNs415 (I φ) (I ψ)
  aux_sym_6129 : ∀ {φ ψ}, aux_sym_7570 n φ → aux_sym_7570 n ψ → aux_sym_1324 (I φ) (I ψ) = ∫ x, φ x * ψ x ∂n
theorem integral_eq_lem {φ ψ : ℝ → ℝ} (hφ : MemLp φ 2 n) (hψ : MemLp ψ 2 n) :
    ⟪hφ.toLp φ, hψ.toLp ψ⟫_ℝ = ∫ x, φ x * ψ x ∂n := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x h₁ h₂
  rw [h₁, h₂, RCLike.inner_apply', conj_trivial]
theorem aux_lem_16274 [IsFiniteMeasure n] (E : ℝ → AuxNs112 a) (hc : ∀ s t, AuxNs415 (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → aux_sym_1324 (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, AuxNs415 (E t) W) → ∀ φ, aux_sym_7570 n φ → AuxNs415 (J.I φ) W := by
  have he : ∀ s t, aux_sym_1324 (E s) (E t) =
      ⟪aux_sym_294 n (measurableSet_Iic (a := s)), aux_sym_294 n (measurableSet_Iic (a := t))⟫_ℝ := fun s t => by
      rw [aux_sym_294, aux_sym_294, L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, Iic_inter_Iic]
      rcases le_total s t with h | h
      · rw [hip s t h, inf_of_le_left h]
      · rw [aux_eq_lem_15095, hip t s h, inf_of_le_right h]
  have hrep : ∀ φ (hφ : aux_sym_7570 n φ),
      ∃ A, aux_sym_96 E (fun t => aux_sym_294 n (measurableSet_Iic (a := t))) A (hφ.1.toLp φ) :=
    fun φ hφ => mem_of_nnreal_lem_9 (C := {v | ∃ A, aux_sym_96 E _ A v}) (aux_exists_lem_500 hc he)
      (fun _ ⟨A, hA⟩ _ ⟨B, hB⟩ => ⟨_, .sum (aux_lem_16033 (hA.aux_sym_352 hc he hB).1) hA hB⟩)
      (fun c _ ⟨A, hA⟩ => ⟨_, .smul c hA⟩) (fun s t h => by
        obtain ⟨Y, hY⟩ := hle s t h
        refine ⟨Y, ?_⟩
        convert aux_sym_96.diff hY (.gen s) (.gen t) using 1
        rw [aux_sym_294, aux_sym_294, aux_sym_294, indicatorConstLp, indicatorConstLp, indicatorConstLp, ← MemLp.toLp_sub]
        exact MemLp.toLp_congr _ _ (.of_forall fun x => by
          rw [← Iic_sdiff_Iic, indicator_sdiff (Iic_subset_Iic.2 h)]))
      (by filter_upwards [hφ.1.coeFn_toLp, hφ.2] with x h₁ h₂; rw [h₁]; exact h₂)
  have : Nonempty (AuxNs112 a) := ⟨E 0⟩
  choose! I hI using hrep
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).aux_sym_352 hc he (hI _ hψ)).1, fun hφ hψ => ?_⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).aux_sym_258 hW⟩
  · rw [((hI _ hφ).aux_sym_352 hc he (hI _ hψ)).2, integral_eq_lem]
  have hA : aux_sym_96 E _ (I ((Iic t).indicator 1)) (aux_sym_294 n (measurableSet_Iic (a := t))) :=
    hI _ ⟨memLp_indicator_const 2 measurableSet_Iic 1 (.inr (measure_ne_top n _)),
      .of_forall (indicator_nonneg fun _ _ => zero_le_one)⟩
  have hp := hA.aux_sym_352 hc he (.gen t)
  exact aux_lem_32579 hp.1 (by rw [hp.2, (hA.aux_sym_352 hc he hA).2, he]; linarith)
namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem aux_lem_30756 (hφ : aux_sym_7570 n φ) (hψ : aux_sym_7570 n ψ) (hχ : aux_sym_7570 n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    AuxNs3724 (J.I φ) (J.I ψ) (J.I χ) := by
  have k : ∀ {ρ}, aux_sym_7570 n ρ →
      ∫ x, χ x * ρ x ∂n = ∫ x, φ x * ρ x ∂n + ∫ x, ψ x * ρ x ∂n := fun hρ => by
    rw [← integral_add (hφ.aux_sym_75 hρ) (hψ.aux_sym_75 hρ)]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx, add_mul])
  exact aux_lem_21017 (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ)
    (by simp only [J.aux_sym_6129, *, k hφ]) (by simp only [J.aux_sym_6129, *, k hψ]) (by simp only [J.aux_sym_6129, *, k hχ])
theorem of_nnreal_lem_157 (c : ℝ≥0) (hφ : aux_sym_7570 n φ) (hψ : aux_sym_7570 n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have k : ∀ {ρ}, aux_sym_7570 n ρ → ∫ x, ψ x * ρ x ∂n = c * ∫ x, φ x * ρ x ∂n := fun _ => by
    rw [← integral_const_mul]
    exact integral_congr_ae (h.mono fun x hx => by simp only [hx, mul_assoc])
  refine aux_lem_32579 (of_nnreal_lem_12 (J.compat hψ hφ) c) ?_
  rw [eq_of_nnreal_lem_153, eq_of_nnreal_lem_357, eq_of_nnreal_lem_357, J.aux_sym_6129 hψ hψ, J.aux_sym_6129 hφ hφ, J.aux_sym_6129 hψ hφ, k hψ,
    k hφ, ← J.aux_sym_6129 hφ hψ, aux_eq_lem_15095, J.aux_sym_6129 hψ hφ, k hφ]
  linarith
theorem aux_decl_23 (hφ : aux_sym_7570 n φ) (hψ : aux_sym_7570 n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [AuxNs112.nnreal_eq_lem] using J.of_nnreal_lem_157 1 hφ hψ (h.mono fun x hx => by simp [hx])
end Integral

end aux_sym_4249.aux_sym_1256.AuxNs4545
