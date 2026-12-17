module
public import Proofs.Measure.MeasureGaloisNumberFieldDefs9
public import Proofs.Galois.GaloisNumberFieldDistEqZero2
public import Proofs.Measure.MeasurableMeasureIntegrableMem4

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace aux_sym_10207.AuxNs316.AuxNs1682

open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field aux_sym_9833 aux_sym_9833.Field.AuxNs305 aux_sym_10207.AuxNs316

theorem integrable_of_measurable_nnreal_lem_12 {g : aux_sym_6503} {a : ℕ → ℝ → ℝ≥0} (ht : g.AuxNs4445 a)
    (h1 : ∀ m μ, a m μ ≤ 1) (hm : ∀ m, Measurable (a m)) (m : ℕ) :
    IntegrableOn (fun μ : ℝ => (a m μ : ℝ) / μ) (Set.Ioi 0) := by
  have hβ := g.fld_2271
  set u : ℝ → ℝ := (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))).indicator fun μ => μ⁻¹ with hu
  have hu_int : IntegrableOn u (Set.Ioi 0) := by
    have : IntegrableOn (fun μ : ℝ => μ⁻¹) (Set.Ioc g.β (g.β * Real.exp (g.K * g.η))) := by
      have hcont : ContinuousOn (fun μ : ℝ => μ⁻¹) (Set.Icc g.β (g.β * Real.exp (g.K * g.η))) :=
        continuousOn_inv₀.mono fun x hx => ne_of_gt (lt_of_lt_of_le hβ hx.1)
      exact (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    exact (this.integrable_indicator measurableSet_Ioc).integrableOn
  have hf_meas : Measurable fun μ : ℝ => (a m μ : ℝ) / μ := by
    have := hm m
    fun_prop
  refine Integrable.mono' hu_int hf_meas.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun μ hμ => ?_)
  have hμ0 : (0 : ℝ) < μ := hμ
  have h0 : (0 : ℝ) ≤ a m μ := (a m μ).2
  rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg h0 hμ0.le)]
  by_cases hI : μ ∈ Set.Ioc g.β (g.β * Real.exp (g.K * g.η))
  · rw [hu, Set.indicator_of_mem hI]
    have h_step_48525 : (a m μ : ℝ) ≤ 1 := by exact_mod_cast h1 m μ
    rw [div_eq_mul_inv]
    have hinv : 0 ≤ μ⁻¹ := inv_nonneg.mpr hμ0.le
    nlinarith
  · rw [hu, Set.indicator_of_notMem hI, g.eq_zero_of_exp_nnreal_lem ht m hI]
    simp

theorem eq_of_nnreal_lem_27 (n : ℕ) {A : ℝ} (hA : 0 ≤ A) (a : ℕ → ℝ → ℝ≥0) :
    integralNnrealFinsetDef_3 n (fun m μ => A.toNNReal * a m μ) = A * integralNnrealFinsetDef_3 n a := by
  unfold integralNnrealFinsetDef_3
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← integral_const_mul]
  congr 1
  funext μ
  rw [NNReal.coe_mul, Real.coe_toNNReal _ hA, mul_div_assoc]

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

variable {w : AuxNs1686 L} {sc : AuxStruct286} {g : aux_sym_6503} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_step_41925 h_step_39495 : Type} [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495] {N : ℕ} [NeZero N]
  {aux_sym_4014 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (aux_sym_4014 γ)] {C : Type} [Fintype C] [DecidableEq C]
  {cp : FinsetStruct w.toExt} {p : aux_sym_360 L}
  {S : AuxNs2966 w.toAuxStruct6 cp p} (D : aux_sym_2505 w sc g c σ₀ h_step_41925 h_step_39495 N aux_sym_4014 C S)

theorem aux_eq_lem_12014 (t : ℝ) (aux_sym_9449 : 0 ≤ t) (ht : t ≤ D.lo) : D.aux_sym_7877.aux_decl_973 t ∅ = t * D.aux_sym_7877.aux_sym_998 * D.sumDef_92 := by
  have h_step_5902 : 0 ≤ D.aux_sym_7877.aux_sym_998 := le_trans g.fld_2271.le D.aux_sym_7877.fld_529
  have hint : ∀ i m, IntegrableOn (fun μ : ℝ => (D.aux_sym_7877.a i m μ : ℝ) / μ) (Set.Ioi 0) := fun i m =>
    integrable_of_measurable_nnreal_lem_12 (D.aux_sym_7877.fld_2634 i) (D.aux_sym_7877.le_one i) (D.aux_sym_7877.aux_sym_3831 i).1 m
  have h_step_26491 : ∀ m, (∫ μ in Set.Ioi (0 : ℝ),
      ((D.aux_sym_7877.b (none, D.aux_sym_7877.τ) m μ : ℝ) - D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), D.aux_sym_7877.τ) m μ) * min t μ / μ) =
      t * D.aux_sym_7877.aux_sym_998 * ((∫ μ in Set.Ioi (0 : ℝ), (D.aux_sym_7877.a (none, D.aux_sym_7877.τ) m μ : ℝ) / μ) -
        ∫ μ in Set.Ioi (0 : ℝ), (D.aux_sym_7877.a (some (.inr D.aux_sym_7877.j), D.aux_sym_7877.τ) m μ : ℝ) / μ) := by
    intro m
    rw [← integral_sub (hint _ m) (hint _ m), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    simp only [AuxNs4655.b, NNReal.coe_mul, Real.coe_toNNReal _ h_step_5902]
    by_cases hd : (D.aux_sym_7877.a (none, D.aux_sym_7877.τ) m μ : ℝ) - D.aux_sym_7877.a (some (.inr D.aux_sym_7877.j), D.aux_sym_7877.τ) m μ = 0
    · rw [sub_eq_zero.mp hd]
      ring
    · rw [min_eq_left (le_trans ht (D.aux_sym_3054 m μ hd).1)]
      ring
  have hsum : (∑ m ∈ Finset.range sc.n, ∫ μ in Set.Ioi (0 : ℝ),
      ((D.aux_sym_7877.b (none, D.aux_sym_7877.τ) m μ : ℝ) - D.aux_sym_7877.b (some (.inr D.aux_sym_7877.j), D.aux_sym_7877.τ) m μ) * min t μ / μ) =
      t * D.aux_sym_7877.aux_sym_998 * (integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a (none, D.aux_sym_7877.τ)) -
        integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a (some (.inr D.aux_sym_7877.j), D.aux_sym_7877.τ))) := by
    rw [Finset.sum_congr rfl fun m _ => h_step_26491 m, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rfl
  have hdiff : ∑ τ', (integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a (some (.inr D.aux_sym_7877.j), τ')) - integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a (none, τ'))) =
      integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a (some (.inr D.aux_sym_7877.j), D.aux_sym_7877.τ)) - integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a (none, D.aux_sym_7877.τ)) :=
    Finset.sum_eq_single D.aux_sym_7877.τ (fun τ' _ h => by simp [D.aux_sym_7877.eq τ' h])
      (fun h => absurd (Finset.mem_univ _) h)
  rw [Finset.sum_sub_distrib] at hdiff
  have h_step_42243 : ∀ i, integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.b i) = D.aux_sym_7877.aux_sym_998 * integralNnrealFinsetDef_3 sc.n (D.aux_sym_7877.a i) := fun i =>
    eq_of_nnreal_lem_27 sc.n h_step_5902 (D.aux_sym_7877.a i)
  unfold AuxNs4655.aux_decl_973 aux_sym_2505.sumDef_92
  rw [hsum, Finset.sum_empty, mul_zero, add_zero]
  simp only [h_step_42243]
  rw [← Finset.mul_sum]
  linear_combination t * D.aux_sym_7877.aux_sym_998 * hdiff

end aux_sym_10207.AuxNs316.AuxNs1682
