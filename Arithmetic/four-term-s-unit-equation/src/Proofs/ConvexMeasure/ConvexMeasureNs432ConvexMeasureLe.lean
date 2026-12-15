module

public import Proofs.ConvexMeasure.HeightsConvexMeasureEqPart2
import Proofs.ConvexMeasure.ConvexMeasurePiNsPiConvexMeasureEq

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace PlacedTensorLiouville.Heights.ConvexMeasureNs432

section General
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]

theorem convex_measure_le_lem_1868 {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : absMeasurableDef (p.map f) q ≤ ε) (h' : absMeasurableDef (q.map g) r ≤ ε') : absMeasurableDef (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have h₁ := discr_measurable_le_lem (p.map f) q g
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h₁
  exact (convex_measure_le_lem_2026 _ (q.map g) _).trans (add_le_add (h₁.trans h) h')

theorem convex_measure_eq_lem_536 {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply (Measurable.of_discrete) hS, ncard_eq_lem_20 hA,
    ncard_eq_lem_20 (hA.image f), ← Set.image_inter_preimage, (hf.mono Set.inter_subset_left).ncard_image,
    hf.ncard_image]

variable [Countable α] [Countable β] [Countable γ]

omit [Countable γ] in
theorem convex_measure_le_lem_2642 (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    absMeasurableDef ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ absMeasurableDef (p.map f) p' := by
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, Measure.map_id]
  simpa using convex_measure_le_lem_218 (p.map f) p' q q

theorem convex_measure_le_lem_4010 (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    absMeasurableDef ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ absMeasurableDef (q.map f) q' := by
  rw [← Measure.map_prod_map _ _ measurable_id Measurable.of_discrete, Measure.map_id]
  simpa using convex_measure_le_lem_218 p p (q.map f) q'

theorem convex_measure_eq_lem_5498 (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] :
    (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun c => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {c} = {c.1.1} ×ˢ {c.2} ×ˢ {c.1.2} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.ext_iff]
    tauto
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, ← Set.singleton_prod_singleton,
    ← Set.singleton_prod_singleton]
  simp only [Measure.prod_prod]
  ring
end General

theorem convex_measure_eq_of_coprime_lem_4 {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (IsConvexMeasureLePred120 Q).map (fun r => (a * r + m) % Q) = IsConvexMeasureLePred120 Q := by
  have h_ne_zero_hyp_604 : 0 < Q := hQ
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := fun r hr s hs h => by
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd h
      rwa [add_sub_add_right_eq_sub, ← mul_sub] at this
    have h₂ : r ≡ s [ZMOD Q] := Int.modEq_iff_dvd.2 (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.ModEq, Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) := fun r _ =>
    ⟨Int.emod_nonneg _ h_ne_zero_hyp_604.ne', Int.emod_lt_of_pos _ h_ne_zero_hyp_604⟩
  rw [IsConvexMeasureLePred120, convex_measure_eq_lem_536 (Set.finite_Ico _ _) hinj,
    (((Set.finite_Ico _ _).injOn_iff_bijOn_of_mapsTo hmaps).1 hinj).image_eq]

theorem convex_measure_le_lem_2214 (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    absMeasurableDef (p.map fun x => (m - x) % Q) (IsConvexMeasureLePred120 Q) ≤ absMeasurableDef (p.map fun x => x % Q) (IsConvexMeasureLePred120 Q) := by
  have := exp_le_lem_536 hQ
  have h := convex_measure_le_lem_1868 (p := p) (f := fun x => x % Q) le_rfl
    ((congrArg (absMeasurableDef · _) (convex_measure_eq_of_coprime_lem_4 hQ (a := -1) isCoprime_one_right.neg_right m)).trans (abs_eq_zero_lem_432 _)).le
  rw [add_zero] at h
  convert h using 3
  funext x
  rw [neg_one_mul, neg_add_eq_sub, Int.sub_emod_emod]

theorem convex_measure_le_lem_2850 (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) :
    absMeasurableDef ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((IsConvexMeasureLePred120 Q).prod (IsConvexMeasureLePred120 Q')) ≤
      absMeasurableDef (p.map fun x => x % Q) (IsConvexMeasureLePred120 Q) + absMeasurableDef (q.map fun x => x % Q') (IsConvexMeasureLePred120 Q') := by
  have := exp_le_lem_536 hQ
  have := exp_le_lem_536 hQ'
  have h₀ : absMeasurableDef ((p.prod q).map Prod.swap) (q.prod p) ≤ 0 := by rw [Measure.prod_swap, abs_eq_zero_lem_432]
  have h₁ := convex_measure_le_lem_4314 q (IsConvexMeasureLePred120 Q') p (fun v x => (g v - x) % Q') ∅ (convex_measure_le_lem_3812 _ _)
    fun v _ => convex_measure_le_lem_2214 q hQ' (g v)
  have h₂ : absMeasurableDef (((IsConvexMeasureLePred120 Q').prod p).map Prod.swap) (p.prod (IsConvexMeasureLePred120 Q')) ≤ 0 := by rw [Measure.prod_swap, abs_eq_zero_lem_432]
  have h := convex_measure_le_lem_1868 (convex_measure_le_lem_1868 (convex_measure_le_lem_1868 h₀ h₁) h₂) (convex_measure_le_lem_2642 p (IsConvexMeasureLePred120 Q) (IsConvexMeasureLePred120 Q') fun x => x % Q)
  rw [measureReal_empty, zero_add, add_zero, add_zero, add_comm] at h
  exact h

private theorem exp_abs_le_lem_30 {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (core_arithmetic_eq_lem_15176 : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc0 : (0 : ℤ) < c := by exact_mod_cast hc
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (c : ℝ) * (a * v / c : ℤ) + (a * v % c : ℤ) = a * v := by exact_mod_cast Int.mul_ediv_add_emod (a * v) c
  have h₂ : (0 : ℝ) ≤ (a * v % c : ℤ) := by exact_mod_cast Int.emod_nonneg _ hc0.ne'
  have h₃ : ((a * v % c : ℤ) : ℝ) ≤ c := by exact_mod_cast (Int.emod_lt_of_pos _ hc0).le
  have h₄ : |(a : ℝ) * v| ≤ a * Real.exp y := by
    rw [abs_mul, Nat.abs_cast]
    gcongr
  obtain ⟨h₅, h₆⟩ := abs_le.1 h₄
  rw [div_add_one hc'.ne', le_div_iff₀ hc', ← abs_of_pos hc', ← abs_mul, abs_of_pos hc', abs_le]
  constructor <;> linarith

theorem log_exp_le_of_coprime_lem (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    absMeasurableDef (((expDef_50 x).prod (expDef_50 y)).map fun v => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((expDef_50 (x + Real.log c)).prod (expDef_50 (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc1 : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := exp_le_lem_536 hc1
  have h₁ := convex_measure_le_lem_4314 (expDef_50 x) (expDef_50 x) (expDef_50 y) (fun v t => t + a * v / (c : ℤ))
    {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity) fun v core_arithmetic_eq_lem_15176 =>
      (exp_abs_le_lem_48 x _).trans (by gcongr; exact exp_abs_le_lem_30 hc (not_lt.1 core_arithmetic_eq_lem_15176))
  rw [measureReal_def, ConvexMeasurePiNs.exp_abs_eq_zero_lem_6, ENNReal.toReal_zero, add_zero] at h₁
  have h₂ := (convex_measure_le_lem_4010 (expDef_50 x) (expDef_50 y) (IsLogLePred2 y c) _).trans (exp_le_lem_68 y hc)
  have h₃ : absMeasurableDef (((expDef_50 x).prod (IsLogLePred2 y c)).map (Prod.map id (Prod.map id fun r => (a * r + 0) % (c : ℤ))))
      ((expDef_50 x).prod (IsLogLePred2 y c)) ≤ 0 := by
    refine (convex_measure_le_lem_4010 _ _ _ _).trans ((convex_measure_le_lem_4010 _ _ _ _).trans ?_)
    rw [convex_measure_eq_of_coprime_lem_4 hc1 (Nat.isCoprime_iff_coprime.2 hac.symm), abs_eq_zero_lem_432]
  have h₄ : absMeasurableDef (((expDef_50 x).prod (IsLogLePred2 y c)).map fun v => ((v.1, v.2.2), v.2.1))
      ((IsLogLePred2 (x + Real.log c) c).prod (expDef_50 (y - Real.log c))) ≤ 0 := by
    rw [convex_measure_eq_lem_5498, IsLogLePred2, add_sub_cancel_right, abs_eq_zero_lem_432]
  have h₅ := (convex_measure_le_lem_2642 _ _ (expDef_50 (y - Real.log c)) _).trans (exp_le_lem_642 (x + Real.log c) hc)
  have h := convex_measure_le_lem_1868 (convex_measure_le_lem_1868 (convex_measure_le_lem_1868 (convex_measure_le_lem_1868 h₁ h₂) h₃) h₄) h₅
  rw [add_zero, add_zero] at h
  convert h using 3
  funext v
  have e := Int.mul_ediv_add_emod (a * v.2) c
  have e' : a * (v.2 % c) % (c : ℤ) = a * v.2 % c := (Int.mod_modEq v.2 c).mul_left a
  simp only [Prod.map, id, add_zero, e', Prod.mk.injEq, and_true]
  linarith

theorem log_exp_le_of_coprime_lem_2 (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    absMeasurableDef (((expDef_50 x).prod (expDef_50 y)).map fun v => (c : ℤ) * v.1 + a * v.2) (expDef_50 (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have h₁ : absMeasurableDef (((expDef_50 (x + Real.log c)).prod (expDef_50 (y - Real.log c))).map Prod.fst)
      (expDef_50 (x + Real.log c)) ≤ 0 := by rw [Measure.map_fst_prod, measure_univ, one_smul, abs_eq_zero_lem_432]
  simpa only [add_zero] using convex_measure_le_lem_1868 (log_exp_le_of_coprime_lem x y hc hac) h₁

theorem log_exp_le_lem_32 (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    absMeasurableDef (((expDef_50 x).prod (expDef_50 y)).map fun v => ((u * v.1 + v.2) % Q, v.1 % Q')) ((IsConvexMeasureLePred120 Q).prod (IsConvexMeasureLePred120 Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (absMeasurableDef ((expDef_50 (x + Real.log u)).map fun t => t % Q) (IsConvexMeasureLePred120 Q) +
          absMeasurableDef ((expDef_50 (y - Real.log u)).map fun t => t % Q') (IsConvexMeasureLePred120 Q')) := by
  have := exp_le_lem_536 hQ
  have := exp_le_lem_536 hQ'
  have h := convex_measure_le_lem_1868 (log_exp_le_of_coprime_lem x y hu (Nat.coprime_one_left u)) (convex_measure_le_lem_2850 _ _ hQ hQ' fun t => t / (u : ℤ))
  convert h using 3
  funext v
  have hu0 : (u : ℤ) ≠ 0 := by omega
  simp only [Nat.cast_one, one_mul]
  rw [add_comm (u * v.1), Int.add_mul_ediv_left _ _ hu0, add_sub_cancel_left]

section ArtinGaloisNs760
variable {κ τ : Type} [Fintype κ] [Fintype τ]

def core_arithmetic_exists_of_log_surj_lem (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)

theorem convex_measure_eq_lem_794 (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      core_arithmetic_exists_of_log_surj_lem = Measure.pi μ := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  have e : core_arithmetic_exists_of_log_surj_lem ⁻¹' Set.univ.pi s =
      (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [core_arithmetic_exists_of_log_surj_lem, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, e, Measure.prod_prod, Measure.pi_pi,
    Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]

theorem sum_le_lem_624 (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) :
    absMeasurableDef ((Measure.pi μ).map fun v =>
             core_arithmetic_exists_of_log_surj_lem (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, absMeasurableDef (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, absMeasurableDef ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have h := discr_measurable_le_lem
    (((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      (Prod.map (fun p k => φ k (p k)) fun w β => ψ β (w β)))
    ((Measure.pi fun k => (ν (.inl k)).prod (ν (.inr (.inl k)))).prod (Measure.pi fun β => ν (.inr (.inr β)))) core_arithmetic_exists_of_log_surj_lem
  rw [convex_measure_eq_lem_794, Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h
  rw [← convex_measure_eq_lem_794 μ, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  refine le_trans h ?_
  rw [← Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
    Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable]
  exact (convex_measure_le_lem_218 _ _ _ _).trans (add_le_add (sum_le_lem_1118 _ _) (sum_le_lem_1118 _ _))
end ArtinGaloisNs760

end PlacedTensorLiouville.Heights.ConvexMeasureNs432
