module
public import Proofs.Measure.MeasureZmodFilter23
public import Proofs.Measure.MeasureZmodFilter6
import Proofs.Measure.MeasurableMeasureMatrix7
import Proofs.Measure.MeasureZmodPrimeDefs22
import Proofs.Measure.MeasurableMeasureIntegralEqZero5
import Proofs.Measure.MeasurableMeasureIntegral104
import Proofs.Matrix.MatrixDetFinsetMem
import Proofs.Measure.MeasureMatrixDet30
import Proofs.Measure.MeasureZmodFinsetIff2
import Proofs.Measure.MeasureTendstoNhdsEqZero2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_10207.aux_sym_142.AuxNs4769
open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10207.AuxNs829 aux_sym_10207.Filter aux_sym_10207.aux_sym_142

section Local

variable {p : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} [W.IsDense] {D : AuxNs413 W} (S : aux_sym_10109 D) {n : ℕ}

private theorem of_measurable_lem_40 {f : ℝ → ℕ} (hfm : Measurable f) (aux_sym_875 : ∀ μ, f μ ≤ n) : aux_sym_9833.AuxNs5949 n (aux_sym_305.aux_sym_294 f) := by
  refine ⟨fun j => ?_, ⟨1, fun j μ => ?_⟩, fun j μ => ?_, fun j hj => ?_⟩
  · unfold aux_sym_305.aux_sym_294
    exact Measurable.ite (measurableSet_lt measurable_const hfm) measurable_const measurable_const
  · unfold aux_sym_305.aux_sym_294
    split_ifs <;> simp
  · unfold aux_sym_305.aux_sym_294
    split_ifs with h₁ h₂ <;> simp <;> omega
  · funext μ
    have := aux_sym_875 μ
    simp only [aux_sym_305.aux_sym_294, Pi.zero_apply]
    rw [ite_eq_right_iff]
    intro h
    exact absurd h (by omega)

private theorem of_measurable_nnreal_lem_23 {f : ℝ → ℕ} (hfm : Measurable f) (aux_sym_875 : ∀ μ, f μ ≤ n) {q : ℕ} (c : Fin (q + 1) → ℕ)
    (t : ℝ≥0) : auxDef_3059 n (t • aux_sym_305.auxDef_9918 c f) := fun i => by
  have : (t • aux_sym_305.auxDef_9918 c f) i = (t * (c i : ℝ≥0)) • aux_sym_305.aux_sym_294 f := by
    funext j μ
    simp [aux_sym_305.auxDef_9918, nsmul_eq_mul, mul_assoc]
  rw [this]
  exact of_nnreal_lem_244 (of_measurable_lem_40 hfm aux_sym_875) _

private theorem eq_of_zmod_lem_276 {q : ℕ} {a : aux_decl_584 q} (ha : auxDef_3059 n a) (g : auxDef_4947) {E : aux_sym_1797 → Fin (q + 1) → ZMod (p ^ n)}
    (hE : AuxNs2909 E) (u : AuxNs269) : g • zmodDef_159 S n a E u = zmodDef_159 S n a (aux_decl_574 g E) u := by
  cases u with
  | none => exact (aux_sym_9833.Cone.aux_lem_11819 S (fun i => ha _)).eqv g E hE
  | some w => exact (aux_sym_9833.Cone.aux_lem_11819 S ha).eqv g _ (AuxNs1417.of_zmod_lem_269 hE _)

private theorem of_measurable_nnreal_lem_14 {ϖ : ℝ≥0} {f : ℝ → ℕ} (hfm : Measurable f) (aux_sym_875 : ∀ μ, f μ ≤ n) (m k : ℕ) :
    Eqv (aux_sym_305.aux_decl_212 S n ϖ m k f) := by
  intro g E hE
  have hT₁ := of_measurable_nnreal_lem_23 hfm aux_sym_875 (fun i : Fin (m + 1) => 3 * (m - (i : ℕ))) ϖ
  have hT₃ := of_measurable_nnreal_lem_23 hfm aux_sym_875 (fun i : Fin (m + 1) => 4 * (m - (i : ℕ) + k)) ϖ
  unfold aux_sym_305.aux_decl_212
  rw [smul_comm g ϖ⁻¹, eq_of_zmod_lem_330]
  refine congrArg (fun z => ϖ⁻¹ • aux_sym_312 p (aux_sym_305.auxDef_8627 p) z (AuxNs269.aux_sym_205 p (some 0))) (funext fun v => ?_)
  unfold aux_sym_305.aux_sym_8347
  split_ifs
  · exact eq_of_zmod_lem_276 S hT₃ g hE _
  · exact eq_of_zmod_lem_276 S hT₁ g hE _
  · exact eq_of_zmod_lem_276 S hT₁ g hE _

end Local

theorem aux_le_lem_2136 (g : aux_sym_6503) {f : ℕ → ℕ} {n : ℕ} (aux_sym_875 : ∀ i, f i ≤ n) (μ : ℝ) : finsetSumDef_115 g f μ ≤ n := by
  have hdisj : ∀ i j : ℕ, ∀ μ, μ ∈ g.aux_sym_2084 i → μ ∈ g.aux_sym_2084 j → i = j := by
    intro i j μ hi hj
    by_contra aux_sym_8036
    rcases Nat.lt_or_gt_of_ne aux_sym_8036 with h | h
    · have h1 : g.β * Real.exp ((i + 1 : ℕ) * g.η) ≤ g.β * Real.exp (j * g.η) := by
        gcongr
        · exact g.fld_2271.le
        · exact g.fld_2681.le
        · exact_mod_cast h
      have := hi.2
      have := hj.1
      push_cast at h1
      linarith
    · have h1 : g.β * Real.exp ((j + 1 : ℕ) * g.η) ≤ g.β * Real.exp (i * g.η) := by
        gcongr
        · exact g.fld_2271.le
        · exact g.fld_2681.le
        · exact_mod_cast h
      have := hj.2
      have := hi.1
      push_cast at h1
      linarith
  unfold finsetSumDef_115
  by_cases hex : ∃ i ∈ Finset.range g.K, μ ∈ g.aux_sym_2084 i
  · obtain ⟨i, h_step_47289, hμ⟩ := hex
    rw [Finset.sum_eq_single_of_mem i h_step_47289 fun j _ hji => if_neg fun h_step_14393 => hji (hdisj j i μ h_step_14393 hμ)]
    rw [if_pos hμ]
    exact aux_sym_875 i
  · push_neg at hex
    rw [Finset.sum_eq_zero fun i hi => if_neg (hex i hi)]
    exact Nat.zero_le _

theorem measurable_lem_94 (g : aux_sym_6503) (f : ℕ → ℕ) : Measurable (finsetSumDef_115 g f) := by
  unfold finsetSumDef_115
  refine Finset.measurable_sum _ fun i _ => ?_
  exact Measurable.ite measurableSet_Ioc measurable_const measurable_const

theorem of_nnreal_lem_228 {w : aux_sym_9833.AuxNs1686} (n : ℕ) (ϖ : ℝ≥0) (m k : ℕ) (g : aux_sym_6503) {f : ℕ → ℕ} (aux_sym_875 : ∀ i, f i ≤ n)
    (P : Nat.Primes) : Eqv (aux_sym_10693 (w := w) n ϖ m k g f P) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [aux_sym_10693, dif_pos h]
    exact of_measurable_nnreal_lem_14 (w.sys P h) (measurable_lem_94 g f) (aux_le_lem_2136 g aux_sym_875) m k γ _ (of_zmod_lem_126 hE)
  · simp only [aux_sym_10693, dif_neg h]
    exact aux_sym_9332 γ

theorem zmod_nnreal_le_lem_5 {w : aux_sym_9833.AuxNs1686} (n m : ℕ) (hmn : m ≤ n) (g : aux_sym_6503) (i₀ kl aux_sym_2565 : ℕ) (P : Nat.Primes) :
    Eqv (fun E : aux_sym_1797 → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n) => if h : 7 ≤ (P : ℕ) then
      aux_sym_9833.Cone.aux_decl_413 (w.sys P h) n (fun i => (5 * m : ℝ≥0) • AuxNs77.nnrealFinsetIndicatorDef_8 g (κ := 1) i₀ kl aux_sym_2565 ((0 : Fin 1), i))
        (fun o i => E o ((), i)) else (0 : (w.core P).W'.M.F)) := by
  intro γ E hE
  by_cases h : 7 ≤ (P : ℕ)
  · simp only [dif_pos h]
    exact (aux_sym_9833.Cone.aux_lem_11819 (w.sys P h) fun i => of_nnreal_lem_244 (aux_lem_6177 g hmn i₀ kl aux_sym_2565 _) _).eqv γ _
      (of_zmod_lem_126 hE)
  · simp only [dif_neg h]
    exact aux_sym_9332 γ

end aux_sym_10207.aux_sym_142.AuxNs4769
