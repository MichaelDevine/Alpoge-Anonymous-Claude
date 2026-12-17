module

public import Proofs.Measure.MeasureIntegralSubmodule
public import Proofs.Measure.MeasurableMeasureIntegral74
public import Proofs.Metric.DistNnrealFinsetEq12

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_4249.aux_sym_1256.AuxNs6342

open aux_sym_10020 AuxNs112

variable {p : ℕ} [Fact p.Prime] {M : aux_sym_3844.{0} (aux_sym_7932 p)} {L : Type}

theorem eq_of_finset_lem_145 {K : Type} [Field K] {M N : aux_sym_3844.{0} K} (φ : M.toAuxStruct26.Hom N.toAuxStruct26) (h)
    (s : Finset L) (u : L → M.F) :
    aux_sym_3844.aux_decl_926 φ h (aux_sym_4518 s u) = aux_sym_4518 s fun l => aux_sym_3844.aux_decl_926 φ h (u l) := by
  unfold aux_sym_4518; induction s.toList <;> simp_all [aux_sym_3844.aux_eq_zero_lem_1355, aux_sym_3844.aux_sym_1736]

theorem eq_of_nnreal_lem_280 (B : AuxNs857 p M) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (d : auxDef_270 p) :
    B.F γ d = aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) ((B.B.aux_sym_8338 ⟨γ, hγ⟩).F d) := by
  simp [AuxNs857.F, hγ]

theorem eq_of_nnreal_lem_226 (B : AuxNs857 p M) {γ : ℝ → ℝ≥0} (hγ : aux_sym_5666 p γ) (φ : AuxNs781 p) :
    B.H γ φ = aux_sym_3844.aux_decl_926 B.φ (B.aux_sym_6360 Unit) ((B.B.aux_sym_8338 ⟨γ, hγ⟩).H φ) := by
  simp [AuxNs857.H, hγ]

theorem aux_lem_8555 (B : AuxNs857 p M) (ι : ℕ ↪ ℕ) : ∃ B' : AuxNs857 p M, ∀ γ, aux_sym_5666 p γ →
    (∀ d, B'.F γ d = B.F γ (aux_sym_2184 ι d)) ∧ ∀ φ, B'.H γ φ = B.H γ (aux_decl_995 ι φ) := by
  refine ⟨⟨B.M₀, B.mass, _, B.X.aux_sym_81 ι, B.B.aux_sym_81 B.mass ι, B.φ, B.aux_sym_6360⟩,
    fun γ hγ => ⟨fun d => ?_, fun φ => ?_⟩⟩ <;>
  simp only [eq_of_nnreal_lem_280 _ hγ, eq_of_nnreal_lem_226 _ hγ, AuxNs6157.aux_eq_lem_14303 B.B B.mass ι ⟨γ, hγ⟩] <;> rfl

def aux_sym_7863 {c : ℝ≥0} (hc : 0 < c) (γ : aux_sym_4209 (p := p)) : aux_sym_4209 (p := p) :=
  ⟨c⁻¹ • (γ.1 ∘ aux_sym_7321 p c), (of_nnreal_lem_260 (p := p) γ.2 hc).smul _⟩

theorem eq_zero_of_nnreal_indicator_lem {c : ℝ≥0} (hc : 0 < c) {I : Set ℝ} {γ : aux_sym_4209 (p := p)}
    (h : ∀ μ, γ.1 μ = I.indicator Real.toNNReal μ) {μ : ℝ} (hμ : μ ∈ Set.Ico (1 : ℝ) p) :
    (aux_sym_7863 hc γ).1 μ = 0 ∨ ∃ n : ℤ, (aux_sym_7863 hc γ).1 μ = μ * (p : ℝ) ^ n := by
  simp only [aux_sym_7863, Pi.smul_apply, Function.comp_apply, smul_eq_mul, h]
  by_cases hI : aux_sym_7321 p c μ ∈ I
  · refine Or.inr ⟨-⌊Real.logb p (c * μ)⌋, ?_⟩
    have h_step_47203 : 0 ≤ aux_sym_7321 p c μ := by unfold aux_sym_7321; have := hμ.1; positivity
    simp only [Set.indicator_of_mem hI, NNReal.coe_mul, NNReal.coe_inv, Real.coe_toNNReal _ h_step_47203]
    unfold aux_sym_7321; rw [zpow_neg]; field_simp
  · simp [Set.indicator_of_notMem hI]

theorem integral_of_measure_nnreal_lem {c : ℝ≥0} (hc : 0 < c) (γ γ' : aux_sym_4209 (p := p)) (m : Measure ℝ) (n : ℝ≥0) :
    ∫ μ, (γ.1 μ * γ'.1 μ : ℝ) ∂(n * c⁻¹ ^ 2) • m.map (aux_sym_7321 p c) =
      n * ∫ μ, ((aux_sym_7863 hc γ).1 μ * (aux_sym_7863 hc γ').1 μ : ℝ) ∂m := by
  have hmeas : Measurable fun μ : ℝ => ((γ.1 μ : ℝ) * (γ'.1 μ : ℝ)) :=
    (measurable_coe_nnreal_real.comp γ.2.1).mul (measurable_coe_nnreal_real.comp γ'.2.1)
  rw [integral_smul_nnreal_measure, integral_map (measurable_lem_28 (p := p) c).aemeasurable
    hmeas.aestronglyMeasurable]
  simp only [aux_sym_7863, Pi.smul_apply, Function.comp_apply, smul_eq_mul, NNReal.smul_def, NNReal.coe_mul,
    ← integral_const_mul]
  congr 1; ext μ; push_cast; ring

theorem aux_lem_18517 (B : AuxNs857 p M) [Fintype L] [Nonempty L] {t : L → ℕ ↪ ℕ} (ht : AuxNs2807 t)
    {c : ℝ≥0} (hc : 0 < c) :
    ∃ B' : AuxNs857 p M, ∀ γ, aux_sym_5666 p γ →
      (∀ d, d ≠ 0 → B'.F γ d = c⁻¹ • aux_sym_4518 Finset.univ fun l => B.F (γ ∘ aux_sym_7321 p c) (aux_sym_2184 (t l) d)) ∧
      ∀ φ, AuxNs5229 p φ →
        B'.H γ φ = c⁻¹ • aux_sym_4518 Finset.univ fun l => B.H (γ ∘ aux_sym_7321 p c) (aux_decl_995 (t l) φ) := by
  classical
  obtain ⟨δ, hδ⟩ := aux_lem_28873 (p := p) ht Finset.univ
  have := B.B.fin
  let Y : aux_sym_4209 (p := p) → L → AuxNs112 (B.a.comp δ) := fun γ l =>
    aux_sym_55 ht hδ (B.B.aux_sym_8338 (aux_sym_7863 hc γ)) l
  have h_step_43800 : ∀ γ γ' l l', (Y γ l).AuxNs415 (Y γ' l') := fun γ γ' l l' =>
    aux_lem_18586 ht hδ (B.B.aux_sym_258 _ _) l l'
  choose Z h_step_27221 h_step_11640 h_step_14523 hZU using fun γ => aux_lem_233 B.mass (Y γ (Classical.arbitrary L))
    (Y γ) (fun i j => h_step_43800 γ γ i j)
  have h_step_4428 : ∀ γ γ' l, (Y γ l).AuxNs415 (Z γ') := fun γ γ' l =>
    ((h_step_14523 γ' (Y γ l) fun j => h_step_43800 γ' γ j l).1).symm
  have hZc : ∀ γ γ', (Z γ).AuxNs415 (Z γ') := fun γ γ' => (h_step_14523 γ (Z γ') (h_step_4428 γ γ')).1
  let m' : Measure ℝ := ((Fintype.card L : ℝ≥0) * c⁻¹ ^ 2) • Measure.map (aux_sym_7321 p c) B.B.m
  have hc' : (0 : ℝ) < c := hc
  have hsupp : m' (Set.Ico 1 (p : ℝ))ᶜ = 0 := by simp [m', eq_zero_of_measure_lem B.B.supp hc']
  have hip : ∀ γ γ', (Z γ).aux_sym_1324 (Z γ') = ∫ μ, (γ.1 μ : ℝ) * (γ'.1 μ : ℝ) ∂m' := by
    intro γ γ'
    have hl : ∀ l, (Y γ l).aux_sym_1324 (Z γ') = (B.B.aux_sym_8338 (aux_sym_7863 hc γ)).aux_sym_1324 (B.B.aux_sym_8338 (aux_sym_7863 hc γ')) :=
      fun l => by
      rw [AuxNs112.aux_sym_1324, aux_sym_10020.aux_sym_876, ← AuxNs112.aux_sym_1324, (h_step_14523 γ' (Y γ l) fun j => h_step_43800 γ' γ j l).2]
      simp [Y, aux_eq_lem_5970 ht hδ (B.B.aux_sym_258 _ _), AuxNs112.aux_sym_1324, aux_sym_10020.aux_sym_876]
    rw [(h_step_14523 γ (Z γ') (h_step_4428 γ γ')).2, integral_of_measure_nnreal_lem hc γ γ' B.B.m]
    simp [hl, B.B.aux_sym_4277]
  refine ⟨⟨B.M₀, B.mass, B.a.comp δ, Z (aux_sym_4209.const 1), measureIntegralIndicatorDef Z m' hsupp hZc hip
      (fun I γ hγ => hZU γ (fun i j hij => by simp [Y, aux_eq_lem_5970 ht hδ (B.B.aux_sym_258 _ _), hij])
        fun i => (B.B.aux_lem_11412 B.mass _ fun μ hμ => eq_zero_of_nnreal_indicator_lem hc hγ hμ).aux_sym_81 B.mass (t i)),
      B.φ, B.aux_sym_6360⟩,
    fun γ hγ => ⟨fun d hd => ?_, fun φ hφ => ?_⟩⟩ <;>
  have h_step_47203 := of_nnreal_lem_260 hγ hc' <;>
  have h_step_28093 := B.B.smul c⁻¹ ⟨γ ∘ aux_sym_7321 p c, h_step_47203⟩ (aux_sym_7863 hc ⟨γ, hγ⟩) fun μ => rfl
  · rw [eq_of_nnreal_lem_280 _ hγ]; refine (congrArg _ (h_step_27221 ⟨γ, hγ⟩ d)).trans ?_
    simp only [eq_of_finset_lem_145, aux_sym_670, eq_of_nnreal_lem_280 B h_step_47203]
    exact congrArg _ (funext fun l => (congrArg _ (h_step_28093.F (aux_ne_zero_lem_704 hd))).trans
      (aux_sym_3844.aux_sym_10195 _ _ _ _))
  · rw [eq_of_nnreal_lem_226 _ hγ]; refine (congrArg _ (h_step_11640 ⟨γ, hγ⟩ φ)).trans ?_
    simp only [eq_of_finset_lem_145, aux_sym_670, eq_of_nnreal_lem_226 B h_step_47203]
    exact congrArg _ (funext fun l => (congrArg _ (h_step_28093.H (hφ.aux_decl_995 _))).trans
      (aux_sym_3844.aux_sym_10195 _ _ _ _))

end aux_sym_4249.aux_sym_1256.AuxNs6342
