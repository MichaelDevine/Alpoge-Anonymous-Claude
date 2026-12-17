module

public import Proofs.Measure.MeasureZmodLog14
public import Proofs.Topology.FilterContinuousDistMem2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.aux_sym_7357.MeasurableMeasureNs100

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020

section Cone

variable {E : Type*} [MetricSpace E] [aux_sym_10020 E] [AuxNs355 E]

theorem dist_eq_lem_96 (p : E) : aux_sym_2804 p = dist p 0 := by
  rw [← dist_eq_lem_127 (0 : E) p, aux_sym_3680, dist_comm]

theorem aux_le_lem_3176 (p r : E) : aux_sym_2804 (p ⊞₂ r) ≤ aux_sym_2804 p + aux_sym_2804 r := by
  have h := dist_lem_19 p r (0 : E) 0
  rw [aux_sym_4274] at h
  simpa only [← dist_eq_lem_96] using h

theorem dist_le_lem_231 (p r : E) :
    |aux_sym_2804 p ^ 2 - aux_sym_2804 r ^ 2| ≤ dist p r * (aux_sym_2804 p + aux_sym_2804 r) := by
  have h : |aux_sym_2804 p - aux_sym_2804 r| ≤ dist p r := by
    rw [dist_eq_lem_96 p, dist_eq_lem_96 r]
    exact abs_dist_sub_le p r 0
  have e : aux_sym_2804 p ^ 2 - aux_sym_2804 r ^ 2 = (aux_sym_2804 p - aux_sym_2804 r) * (aux_sym_2804 p + aux_sym_2804 r) := by ring
  rw [e, abs_mul, abs_of_nonneg (add_nonneg (aux_sym_6881 _) (aux_sym_6881 _))]
  exact mul_le_mul_of_nonneg_right h (add_nonneg (aux_sym_6881 _) (aux_sym_6881 _))

theorem dist_le_lem_107 (f g Θ : E) :
    dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ^ 2 ≤ 2 * (aux_sym_6129 (f ⊞₂ g) Θ - aux_sym_6129 f Θ - aux_sym_6129 g Θ) ∧
    |aux_sym_6129 f (g ⊞₂ Θ) - aux_sym_6129 f g - aux_sym_6129 f Θ - (aux_sym_6129 (f ⊞₂ g) Θ - aux_sym_6129 f Θ - aux_sym_6129 g Θ)| ≤
      dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) * (aux_sym_2804 ((f ⊞₂ g) ⊞₂ Θ) + aux_sym_2804 (f ⊞₂ (g ⊞₂ Θ))) / 2 := by
  have n1 := aux_eq_lem_15214 (f ⊞₂ g) Θ
  have h_step_24430 := aux_eq_lem_15214 f g
  have aux_sym_6544 := aux_eq_lem_15214 f (g ⊞₂ Θ)
  have h_step_42734 := aux_eq_lem_15214 g Θ
  have aux_sym_7635 := aux_lem_27896 ((f ⊞₂ g) ⊞₂ Θ) f (g ⊞₂ Θ)
  have aux_sym_4725 := aux_lem_27896 f (f ⊞₂ g) Θ
  have e2 := AuxNs3948.aux_eq_lem_5545 f g
  have aux_sym_5959 := aux_lem_27896 (g ⊞₂ Θ) (f ⊞₂ g) Θ
  have aux_sym_6145 := aux_lem_27896 (g ⊞₂ Θ) f g
  have aux_sym_755 := AuxNs3948.aux_eq_lem_5545 g Θ
  have aux_sym_6595 : aux_sym_6129 Θ (g ⊞₂ Θ) = aux_sym_2804 Θ ^ 2 + aux_sym_6129 Θ g := by
    rw [aux_sym_7494 g Θ]; exact AuxNs3948.aux_eq_lem_5545 Θ g
  have c1 := aux_sym_876 ((f ⊞₂ g) ⊞₂ Θ) f
  have c2 := aux_sym_876 ((f ⊞₂ g) ⊞₂ Θ) (g ⊞₂ Θ)
  have aux_sym_10146 := aux_sym_876 (g ⊞₂ Θ) f
  have aux_sym_10046 := aux_sym_876 (g ⊞₂ Θ) g
  have aux_sym_4544 := aux_sym_876 (g ⊞₂ Θ) Θ
  have aux_sym_6327 := aux_sym_876 Θ g
  have hd := dist_lem ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ))
  refine ⟨by linarith, ?_⟩
  have hA : aux_sym_6129 f (g ⊞₂ Θ) - aux_sym_6129 f g - aux_sym_6129 f Θ - (aux_sym_6129 (f ⊞₂ g) Θ - aux_sym_6129 f Θ - aux_sym_6129 g Θ) =
      (aux_sym_2804 (f ⊞₂ (g ⊞₂ Θ)) ^ 2 - aux_sym_2804 ((f ⊞₂ g) ⊞₂ Θ) ^ 2) / 2 := by
    rw [n1, h_step_24430, aux_sym_6544, h_step_42734]; ring
  rw [hA, abs_div, abs_two]
  have h3 := dist_le_lem_231 (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ)
  rw [dist_comm, add_comm] at h3
  exact div_le_div_of_nonneg_right h3 (by norm_num)

theorem aux_le_lem_5586 (f g Θ : E) {K δ : ℝ} (hf : aux_sym_2804 f ≤ K) (hg : aux_sym_2804 g ≤ K) (hΘ : aux_sym_2804 Θ ≤ K)
    (hδ : aux_sym_6129 (f ⊞₂ g) Θ - aux_sym_6129 f Θ - aux_sym_6129 g Θ ≤ δ) :
    |aux_sym_6129 (f ⊞₂ Θ) (g ⊞₂ Θ) - aux_sym_6129 f g - aux_sym_6129 f Θ - aux_sym_6129 g Θ - aux_sym_2804 Θ ^ 2| ≤
      δ + 3 * K * √(2 * δ) + (δ + K * √(2 * δ)) + 4 * K * √(2 * (δ + K * √(2 * δ))) := by
  have hK : 0 ≤ K := (aux_sym_6881 f).trans hf
  obtain ⟨d1, a1⟩ := dist_le_lem_107 f g Θ
  obtain ⟨d2, a2⟩ := dist_le_lem_107 (g ⊞₂ Θ) f Θ
  have aux_sym_6035 : 0 ≤ aux_sym_6129 (f ⊞₂ g) Θ - aux_sym_6129 f Θ - aux_sym_6129 g Θ := by
    have := aux_lem_27896 Θ f g
    rw [aux_sym_876 Θ f, aux_sym_876 Θ g, aux_sym_876 Θ (f ⊞₂ g)] at this
    linarith
  have hs1 := Real.sqrt_nonneg (2 * δ)
  have hD1 : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) ≤ √(2 * δ) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := (f ⊞₂ g) ⊞₂ Θ) (y := f ⊞₂ (g ⊞₂ Θ)))]
    exact Real.sqrt_le_sqrt (by linarith)
  have hP1 : aux_sym_2804 ((f ⊞₂ g) ⊞₂ Θ) ≤ 3 * K := by
    have := aux_le_lem_3176 (f ⊞₂ g) Θ; have := aux_le_lem_3176 f g; linarith
  have hP2 : aux_sym_2804 (f ⊞₂ (g ⊞₂ Θ)) ≤ 3 * K := by
    have := aux_le_lem_3176 f (g ⊞₂ Θ); have := aux_le_lem_3176 g Θ; linarith
  have h_step_8187 : aux_sym_2804 (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ≤ 4 * K := by
    have := aux_le_lem_3176 ((g ⊞₂ Θ) ⊞₂ f) Θ; have := aux_le_lem_3176 (g ⊞₂ Θ) f
    have := aux_le_lem_3176 g Θ; linarith
  have h_step_21208 : aux_sym_2804 ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) ≤ 4 * K := by
    have := aux_le_lem_3176 (g ⊞₂ Θ) (f ⊞₂ Θ); have := aux_le_lem_3176 g Θ
    have := aux_le_lem_3176 f Θ; linarith
  have e1 : |aux_sym_6129 f (g ⊞₂ Θ) - aux_sym_6129 f g - aux_sym_6129 f Θ| ≤ δ + 3 * K * √(2 * δ) := by
    have hm : dist ((f ⊞₂ g) ⊞₂ Θ) (f ⊞₂ (g ⊞₂ Θ)) *
        (aux_sym_2804 ((f ⊞₂ g) ⊞₂ Θ) + aux_sym_2804 (f ⊞₂ (g ⊞₂ Θ))) ≤ √(2 * δ) * (6 * K) :=
      mul_le_mul hD1 (by linarith) (add_nonneg (aux_sym_6881 _) (aux_sym_6881 _)) hs1
    rw [abs_le] at a1 ⊢
    constructor <;> nlinarith [a1.1, a1.2]
  have hδ1 : aux_sym_6129 ((g ⊞₂ Θ) ⊞₂ f) Θ - aux_sym_6129 (g ⊞₂ Θ) Θ - aux_sym_6129 f Θ ≤ δ + K * √(2 * δ) := by
    have aux_sym_7635 := dist_le_lem_5 Θ (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ)
    have h_step_44587 : aux_sym_6129 Θ ((f ⊞₂ g) ⊞₂ Θ) = aux_sym_2804 Θ ^ 2 + aux_sym_6129 Θ (f ⊞₂ g) := by
      rw [aux_sym_7494 (f ⊞₂ g) Θ]; exact AuxNs3948.aux_eq_lem_5545 Θ (f ⊞₂ g)
    have h_step_21217 : aux_sym_6129 Θ (g ⊞₂ Θ) = aux_sym_2804 Θ ^ 2 + aux_sym_6129 Θ g := by
      rw [aux_sym_7494 g Θ]; exact AuxNs3948.aux_eq_lem_5545 Θ g
    have h_step_12493 : aux_sym_2804 Θ * dist (f ⊞₂ (g ⊞₂ Θ)) ((f ⊞₂ g) ⊞₂ Θ) ≤ K * √(2 * δ) := by
      rw [dist_comm]; exact mul_le_mul hΘ hD1 dist_nonneg hK
    rw [aux_sym_7494 (g ⊞₂ Θ) f, aux_sym_876 (f ⊞₂ (g ⊞₂ Θ)) Θ, aux_sym_876 (g ⊞₂ Θ) Θ, h_step_21217, aux_sym_876 Θ g]
    rw [aux_sym_876 Θ (f ⊞₂ g)] at h_step_44587
    linarith
  have h_step_48259 : 0 ≤ aux_sym_6129 ((g ⊞₂ Θ) ⊞₂ f) Θ - aux_sym_6129 (g ⊞₂ Θ) Θ - aux_sym_6129 f Θ := by
    have := aux_lem_27896 Θ (g ⊞₂ Θ) f
    rw [aux_sym_876 Θ (g ⊞₂ Θ), aux_sym_876 Θ f, aux_sym_876 Θ ((g ⊞₂ Θ) ⊞₂ f)] at this
    linarith
  have aux_sym_4074 := Real.sqrt_nonneg (2 * (δ + K * √(2 * δ)))
  have aux_sym_8433 : dist (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) ≤ √(2 * (δ + K * √(2 * δ))) := by
    rw [← Real.sqrt_sq (dist_nonneg (x := ((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) (y := (g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)))]
    exact Real.sqrt_le_sqrt (by linarith)
  have e2 : |aux_sym_6129 (g ⊞₂ Θ) (f ⊞₂ Θ) - aux_sym_6129 (g ⊞₂ Θ) f - aux_sym_6129 (g ⊞₂ Θ) Θ| ≤
      (δ + K * √(2 * δ)) + 4 * K * √(2 * (δ + K * √(2 * δ))) := by
    have hm : dist (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ)) *
        (aux_sym_2804 (((g ⊞₂ Θ) ⊞₂ f) ⊞₂ Θ) + aux_sym_2804 ((g ⊞₂ Θ) ⊞₂ (f ⊞₂ Θ))) ≤
          √(2 * (δ + K * √(2 * δ))) * (8 * K) :=
      mul_le_mul aux_sym_8433 (by linarith) (add_nonneg (aux_sym_6881 _) (aux_sym_6881 _)) aux_sym_4074
    rw [abs_le] at a2 ⊢
    constructor <;> nlinarith [a2.1, a2.2]
  have c1 := aux_sym_876 (f ⊞₂ Θ) (g ⊞₂ Θ)
  have c2 := aux_sym_876 (g ⊞₂ Θ) f
  have aux_sym_10146 : aux_sym_6129 (g ⊞₂ Θ) Θ = aux_sym_2804 Θ ^ 2 + aux_sym_6129 g Θ := by
    rw [aux_sym_876, aux_sym_7494 g Θ, AuxNs3948.aux_eq_lem_5545, aux_sym_876 Θ g]
  rw [abs_le] at e1 e2 ⊢
  constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]

theorem dist_le_lem_193 (j c Θ : E) (hc : aux_sym_6129 c Θ = 0) :
    |aux_sym_6129 j Θ| ≤ (dist (j ⊞₂ Θ) (c ⊞₂ Θ) * (aux_sym_2804 (j ⊞₂ Θ) + aux_sym_2804 (c ⊞₂ Θ)) + |aux_sym_2804 j ^ 2 - aux_sym_2804 c ^ 2|) / 2 := by
  have h := dist_le_lem_231 (j ⊞₂ Θ) (c ⊞₂ Θ)
  rw [aux_eq_lem_15214 j Θ, aux_eq_lem_15214 c Θ, hc] at h
  have e : aux_sym_2804 j ^ 2 + aux_sym_2804 Θ ^ 2 + 2 * aux_sym_6129 j Θ - (aux_sym_2804 c ^ 2 + aux_sym_2804 Θ ^ 2 + 2 * 0) =
      2 * aux_sym_6129 j Θ + (aux_sym_2804 j ^ 2 - aux_sym_2804 c ^ 2) := by ring
  rw [e] at h
  rw [abs_le] at h ⊢
  constructor <;> linarith [neg_abs_le (aux_sym_2804 j ^ 2 - aux_sym_2804 c ^ 2), le_abs_self (aux_sym_2804 j ^ 2 - aux_sym_2804 c ^ 2)]

end Cone

section DistNnrealNs4

theorem measure_integrable_of_measurable_lem_2 {c d : ℕ → ℝ → ℝ≥0} (hc : ∀ m, Measurable (c m)) (hd : ∀ m, Measurable (d m))
    (hc1 : ∀ m μ, c m μ ≤ 1) (aux_sym_1538 : ∀ m μ, d m μ ≤ 1) {Y : ℝ} (hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < Y)
    (m : ℕ) : Integrable (fun μ => (c m μ : ℝ) * d m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))) := by
  have hg : Integrable ((Set.Ioo (1 : ℝ) Y).indicator fun μ => μ⁻¹) (volume.restrict (Set.Ioi 0)) := by
    refine (IntegrableOn.integrable_indicator ?_ measurableSet_Ioo).restrict
    exact ((continuousOn_inv₀.mono fun μ (hμ : μ ∈ Set.Icc (1 : ℝ) Y) =>
      (ne_of_gt (by linarith [hμ.1]))).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  refine hg.mono' ?_ ?_
  · exact (((NNReal.continuous_coe.measurable.comp (hc m)).mul
      (NNReal.continuous_coe.measurable.comp (hd m))).div measurable_id).aestronglyMeasurable
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun μ hμ => ?_)
    have hμ0 : (0 : ℝ) < μ := hμ
    have hnn : 0 ≤ (c m μ : ℝ) * d m μ / μ := div_nonneg (mul_nonneg (c m μ).2 (d m μ).2) hμ0.le
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    by_cases h : c m μ = 0
    · simp only [h, NNReal.coe_zero, zero_mul, zero_div]
      exact Set.indicator_nonneg (fun x hx => inv_nonneg.2 (le_of_lt (zero_lt_one.trans hx.1))) μ
    · rw [Set.indicator_of_mem (show μ ∈ Set.Ioo (1 : ℝ) Y from hs m μ h)]
      have h1 : (c m μ : ℝ) ≤ 1 := by exact_mod_cast hc1 m μ
      have h2 : (d m μ : ℝ) ≤ 1 := by exact_mod_cast aux_sym_1538 m μ
      rw [div_eq_mul_inv]
      calc (c m μ : ℝ) * d m μ * μ⁻¹ ≤ 1 * 1 * μ⁻¹ := by gcongr
        _ = μ⁻¹ := by ring

theorem eq_of_nnreal_lem_241 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : integralNnrealFinsetDef n a b = integralNnrealFinsetDef n b a := by
  unfold integralNnrealFinsetDef
  refine Finset.sum_congr rfl fun m _ => ?_
  congr 1
  funext μ
  ring

theorem nnreal_eq_of_measure_integrable_lem {n : ℕ} {c a b : ℕ → ℝ → ℝ≥0}
    (h_step_42568 : ∀ m, Integrable (fun μ => (c m μ : ℝ) * a m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ))))
    (h_step_7938 : ∀ m, Integrable (fun μ => (c m μ : ℝ) * b m μ / μ) (volume.restrict (Set.Ioi (0 : ℝ)))) :
    integralNnrealFinsetDef n c ((1 / 2 : ℝ≥0) • (a + b)) = (integralNnrealFinsetDef n c a + integralNnrealFinsetDef n c b) / 2 := by
  unfold integralNnrealFinsetDef
  have key : ∀ m, ∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * (((1 / 2 : ℝ≥0) • (a + b)) m μ : ℝ) / μ =
      1 / 2 * (∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * a m μ / μ) +
        1 / 2 * (∫ μ in Set.Ioi (0 : ℝ), (c m μ : ℝ) * b m μ / μ) := by
    intro m
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add ((h_step_42568 m).const_mul _) ((h_step_7938 m).const_mul _)]
    congr 1
    funext μ
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, NNReal.coe_mul, NNReal.coe_add]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun m _ => key m, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  ring

theorem log_le_of_zmod_nnreal_lem_2 {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {Q : ℕ} [NeZero Q] {c : ℕ → ℝ → ℝ≥0}
    (J : w.AuxNs3805 sc Q c) {Z : aux_sym_1797 → ZMod Q} (aux_sym_5944 : AuxNs2909 Z) : integralNnrealFinsetDef sc.n c c ≤ sc.n * Real.log sc.Y := by
  obtain ⟨P, h_step_32314, -⟩ := AuxNs26.AuxNs6603.exists sc.ω (J.names Z aux_sym_5944) sc.aux_lt_lem_115
  have h7 : (7 : ℝ) ≤ P := by exact_mod_cast sc.ω.aux_sym_9979 P h_step_32314
  have h_step_40752 : 1 ≤ sc.Y := by linarith [(sc.aux_sym_7862 P h_step_32314).2]
  have hs : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < sc.Y := fun m μ h' =>
    ⟨(J.supp m μ h').1, by linarith [(J.supp m μ h').2, (sc.aux_sym_7862 P h_step_32314).1, (sc.aux_sym_7862 P h_step_32314).2]⟩
  exact log_le_of_measurable_nnreal_lem_2 J.aux_sym_3831.1 J.le_one h_step_40752 hs

end DistNnrealNs4

end aux_sym_10207.aux_sym_7357.MeasurableMeasureNs100
