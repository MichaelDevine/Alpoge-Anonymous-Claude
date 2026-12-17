module

public import Proofs.Measure.MeasureZmodPrimeEq6
public import Proofs.Measure.MeasurableMeasureIntegrableLe10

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
  | lim _ _ hc _ h₁ => exact hc W h₁
theorem aux_sym_96.aux_sym_881 (h : aux_sym_96 E e A f) (hW : ∀ i, AuxNs415 (E i) W) (hw : ∀ i, aux_sym_1324 (E i) W = ⟪e i, w⟫_ℝ) :
    aux_sym_1324 A W = ⟪f, w⟫_ℝ := by
  induction h with
  | gen i => exact hw i
  | sum hs r₁ r₂ h₁ h₂ => rw [hs.aux_sym_1324 (r₁.aux_sym_258 hW) (r₂.aux_sym_258 hW), h₁, h₂, inner_add_left]
  | diff hs r₁ r₂ h₁ h₂ =>
    have := hs.aux_sym_1324 (r₁.aux_sym_258 hW) (hs.aux_lem_25335 (r₁.aux_sym_258 hW) (r₂.aux_sym_258 hW))
    rw [inner_sub_left]
    linarith
  | smul c _ h₁ => rw [eq_of_nnreal_lem_153, h₁, real_inner_smul_left]
  | lim _ hl _ hf h₁ =>
    exact tendsto_nhds_unique (hl.aux_sym_1324 W) (by simpa only [h₁] using hf.inner tendsto_const_nhds)
variable (hc : ∀ i j, AuxNs415 (E i) (E j)) (he : ∀ i j, aux_sym_1324 (E i) (E j) = ⟪e i, e j⟫_ℝ)
include hc he
theorem aux_sym_96.aux_sym_352 (h : aux_sym_96 E e A f) (h' : aux_sym_96 E e B g) : AuxNs415 A B ∧ aux_sym_1324 A B = ⟪f, g⟫_ℝ := by
  have h₁ : ∀ i, AuxNs415 (E i) B := fun i => (h'.aux_sym_258 fun j => hc j i).symm
  refine ⟨h.aux_sym_258 h₁, h.aux_sym_881 h₁ fun i => ?_⟩
  rw [aux_eq_lem_15095, h'.aux_sym_881 (fun j => hc j i) fun j => he j i, real_inner_comm]
theorem aux_sym_96.aux_lem_575 (h : aux_sym_96 E e A f) (h' : aux_sym_96 E e B g) : dist (A.f 0) (B.f 0) = dist f g := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_eq_lem_143, (h.aux_sym_352 hc he h).2, (h'.aux_sym_352 hc he h').2,
    (h.aux_sym_352 hc he h').2, dist_eq_norm, norm_sub_sq_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring
theorem aux_exists_lem_500 : IsClosed {f | ∃ A, aux_sym_96 E e A f} := by
  refine IsSeqClosed.isClosed fun f g hf hg => ?_
  choose A hA using hf
  have h_step_38345 : CauchySeq fun k => (A k).f 0 := by
    have := hg.cauchySeq
    rw [Metric.cauchySeq_iff] at this ⊢
    simpa only [(hA _).aux_lem_575 hc he (hA _)] using this
  obtain ⟨B, h₁, h₂, h₃⟩ := aux_lem_21994 A (fun m k => ((hA m).aux_sym_352 hc he (hA k)).1) h_step_38345
  exact ⟨B, .lim hA ⟨h₁, h₂⟩ h₃ hg⟩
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
  simp [h₁, h₂, mul_comm]

theorem aux_lem_16274 [IsFiniteMeasure n] (E : ℝ → AuxNs112 a) (hc : ∀ s t, AuxNs415 (E s) (E t))
    (hle : ∀ s t, s ≤ t → Le (E s) (E t)) (hip : ∀ s t, s ≤ t → aux_sym_1324 (E s) (E t) = n.real (Iic s)) :
    ∃ J : Integral a n, (∀ t, Eqv (J.I ((Iic t).indicator 1)) (E t)) ∧
      ∀ W, (∀ t, AuxNs415 (E t) W) → ∀ φ, aux_sym_7570 n φ → AuxNs415 (J.I φ) W := by
  let e : ℝ → Lp ℝ 2 n := fun t => aux_sym_294 n (measurableSet_Iic (a := t))
  have aux_sym_7719 : ∀ s t, s ≤ t → ⟪e s, e t⟫_ℝ = n.real (Iic s) := fun s t hst => by
    simp only [e, aux_sym_294]
    rw [L2.real_inner_indicatorConstLp_one_indicatorConstLp_one, inter_eq_left.2 (Iic_subset_Iic.2 hst)]
  have he : ∀ s t, aux_sym_1324 (E s) (E t) = ⟪e s, e t⟫_ℝ := fun s t => by
    rcases le_total s t with h | h
    · rw [hip s t h, aux_sym_7719 s t h]
    · rw [aux_eq_lem_15095, hip t s h, real_inner_comm, aux_sym_7719 t s h]
  have hex : ∀ f : Lp ℝ 2 n, 0 ≤ᵐ[n] f → ∃ A, aux_sym_96 E e A f := fun f hf => by
    refine mem_of_nnreal_lem_9 (aux_exists_lem_500 hc he) ?_ ?_ ?_ hf
    · rintro f ⟨A, hA⟩ g ⟨B, hB⟩
      exact ⟨_, .sum (aux_lem_16033 (hA.aux_sym_352 hc he hB).1) hA hB⟩
    · rintro c f ⟨A, hA⟩
      exact ⟨_, hA.smul c⟩
    · intro s t hst
      obtain ⟨V, hV⟩ := hle s t hst
      refine ⟨V, ?_⟩
      convert aux_sym_96.diff hV (.gen s) (.gen t) using 1
      rw [eq_sub_iff_add_eq, add_comm]
      simp only [e, aux_sym_294]
      rw [← indicatorConstLp_disjoint_union _ _ _ _ (Iic_disjoint_Ioc le_rfl)]
      congr 1
      exact Iic_union_Ioc_eq_Iic hst
  have hex' : ∀ φ, ∃ A, ∀ h : aux_sym_7570 n φ, aux_sym_96 E e A (h.1.toLp φ) := fun φ => by
    by_cases h : aux_sym_7570 n φ
    · obtain ⟨A, hA⟩ := hex (h.1.toLp φ) (by filter_upwards [h.1.coeFn_toLp, h.2] with x h₁ h₂ using h₁ ▸ h₂)
      exact ⟨A, fun _ => hA⟩
    · exact ⟨E 0, fun h' => absurd h' h⟩
  choose I hI using hex'
  refine ⟨⟨I, fun hφ hψ => ((hI _ hφ).aux_sym_352 hc he (hI _ hψ)).1,
    fun hφ hψ => ((hI _ hφ).aux_sym_352 hc he (hI _ hψ)).2.trans (integral_eq_lem _ _)⟩, fun t => ?_,
    fun W hW φ hφ => (hI φ hφ).aux_sym_258 hW⟩
  have hφ : aux_sym_7570 n ((Iic t).indicator 1) := (aux_sym_7570.const zero_le_one).aux_decl_155 measurableSet_Iic
  have r₁ : aux_sym_96 E e (I _) (e t) := hI _ hφ
  have r₂ : aux_sym_96 E e (E t) (e t) := .gen t
  refine aux_lem_32579 (r₁.aux_sym_352 hc he r₂).1 ?_
  rw [(r₁.aux_sym_352 hc he r₁).2, (r₂.aux_sym_352 hc he r₂).2, (r₁.aux_sym_352 hc he r₂).2]
  linarith

namespace Integral
variable (J : Integral a n) {φ ψ χ : ℝ → ℝ}
theorem aux_lem_30756 (hφ : aux_sym_7570 n φ) (hψ : aux_sym_7570 n ψ) (hχ : aux_sym_7570 n χ) (h : ∀ᵐ x ∂n, χ x = φ x + ψ x) :
    AuxNs3724 (J.I φ) (J.I ψ) (J.I χ) := by
  have key : ∀ {ω}, aux_sym_7570 n ω → aux_sym_1324 (J.I χ) (J.I ω) = aux_sym_1324 (J.I φ) (J.I ω) + aux_sym_1324 (J.I ψ) (J.I ω) := fun hω => by
    rw [J.aux_sym_6129 hχ hω, J.aux_sym_6129 hφ hω, J.aux_sym_6129 hψ hω, ← integral_add (hφ.aux_sym_75 hω) (hψ.aux_sym_75 hω)]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, add_mul]
  exact aux_lem_21017 (J.compat hφ hψ) (J.compat hφ hχ) (J.compat hψ hχ) (key hφ) (key hψ) (key hχ)
theorem of_nnreal_lem_157 (c : ℝ≥0) (hφ : aux_sym_7570 n φ) (hψ : aux_sym_7570 n ψ) (h : ∀ᵐ x ∂n, ψ x = c * φ x) :
    Eqv (J.I ψ) (c • J.I φ) := by
  have key : ∀ {ω}, aux_sym_7570 n ω → aux_sym_1324 (J.I ψ) (J.I ω) = c * aux_sym_1324 (J.I φ) (J.I ω) := fun hω => by
    rw [J.aux_sym_6129 hψ hω, J.aux_sym_6129 hφ hω, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [h] with x hx
    rw [hx, mul_assoc]
  refine aux_lem_32579 (of_nnreal_lem_12 (J.compat hψ hφ) c) ?_
  rw [eq_of_nnreal_lem_153, eq_of_nnreal_lem_357, eq_of_nnreal_lem_357, key hψ, aux_eq_lem_15095 (J.I φ) (J.I ψ), key hφ]
  linarith
theorem aux_decl_23 (hφ : aux_sym_7570 n φ) (hψ : aux_sym_7570 n ψ) (h : ψ =ᵐ[n] φ) : Eqv (J.I ψ) (J.I φ) := by
  simpa only [AuxNs112.nnreal_eq_lem] using J.of_nnreal_lem_157 1 hφ hψ (h.mono fun x hx => by simpa using hx)
end Integral

end aux_sym_4249.aux_sym_1256.AuxNs4545
