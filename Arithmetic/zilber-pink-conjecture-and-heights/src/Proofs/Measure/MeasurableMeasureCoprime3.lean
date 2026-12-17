module
public import Proofs.Measure.MeasurableMeasureZmod38
import Proofs.Measure.MeasurableMeasureFilterEq15

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators ENNReal

namespace aux_sym_4249.AuxNs1028.AuxNs1506

section AuxNs1889
variable {α β γ : Type} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [DiscreteMeasurableSpace α] [DiscreteMeasurableSpace β] [DiscreteMeasurableSpace γ]

omit [DiscreteMeasurableSpace β] in
private theorem of_measure_lem_3 (p : Measure α) [IsProbabilityMeasure p] (f : α → β) :
    IsProbabilityMeasure (p.map f) :=
  (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance

theorem le_of_measure_lem_4 {p : Measure α} {q : Measure β} {r : Measure γ} [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] {f : α → β} {g : β → γ} {ε ε' : ℝ}
    (h : aux_sym_5955 (p.map f) q ≤ ε) (h' : aux_sym_5955 (q.map g) r ≤ ε') : aux_sym_5955 (p.map fun x => g (f x)) r ≤ ε + ε' := by
  have := of_measure_lem_3 p f
  have := of_measure_lem_3 q g
  have := of_measure_lem_3 (p.map f) g
  rw [show p.map (fun x => g (f x)) = (p.map f).map g from
    (Measure.map_map Measurable.of_discrete Measurable.of_discrete).symm]
  exact (aux_le_lem_5041 _ (q.map g) _).trans (add_le_add ((aux_le_lem_1140 _ _ g).trans h) h')

theorem aux_eq_lem_1119 {A : Set α} (hA : A.Finite) {f : α → β} (hf : Set.InjOn f A) :
    (uniformOn A).map f = uniformOn (f '' A) := by
  ext S hS
  rw [← ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _), ← measureReal_def,
    ← measureReal_def, map_measureReal_apply Measurable.of_discrete hS, aux_eq_lem_7170 hA,
    aux_eq_lem_7170 (hA.image f), ← Set.image_inter_preimage,
    (hf.mono Set.inter_subset_left).ncard_image, hf.ncard_image]

variable [Countable α] [Countable β] [Countable γ]

omit [Countable γ] in
theorem prod_le_of_measure_lem_2 (p : Measure α) (p' : Measure γ) (q : Measure β) [IsProbabilityMeasure p]
    [IsProbabilityMeasure p'] [IsProbabilityMeasure q] (f : α → γ) :
    aux_sym_5955 ((p.prod q).map (Prod.map f id)) (p'.prod q) ≤ aux_sym_5955 (p.map f) p' := by
  have := of_measure_lem_3 p f
  rw [← Measure.map_prod_map p q Measurable.of_discrete measurable_id, Measure.map_id]
  exact (prod_le_of_measure_lem _ _ _ _).trans_eq (by rw [eq_zero_of_measure_lem_2, add_zero])

theorem prod_le_of_measure_lem_4 (p : Measure α) (q : Measure β) (q' : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure q'] (f : β → γ) :
    aux_sym_5955 ((p.prod q).map (Prod.map id f)) (p.prod q') ≤ aux_sym_5955 (q.map f) q' := by
  have := of_measure_lem_3 q f
  rw [← Measure.map_prod_map p q measurable_id Measurable.of_discrete, Measure.map_id]
  exact (prod_le_of_measure_lem _ _ _ _).trans_eq (by rw [eq_zero_of_measure_lem_2, zero_add])

theorem prod_eq_of_measure_lem (p : Measure α) (q : Measure β) (r : Measure γ) [IsProbabilityMeasure p]
    [IsProbabilityMeasure q] [IsProbabilityMeasure r] :
    (p.prod (q.prod r)).map (fun v => ((v.1, v.2.2), v.2.1)) = (p.prod r).prod q := by
  refine Measure.ext_of_singleton fun ⟨⟨a, c⟩, b⟩ => ?_
  have e : (fun v : α × β × γ => ((v.1, v.2.2), v.2.1)) ⁻¹' {((a, c), b)} = {a} ×ˢ ({b} ×ˢ {c}) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod, Prod.mk.injEq]
    tauto
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton _), e, Measure.prod_prod,
    Measure.prod_prod, ← Set.singleton_prod_singleton, ← Set.singleton_prod_singleton,
    Measure.prod_prod, Measure.prod_prod]
  ring
end AuxNs1889

private theorem exp_le_lem_225 {y : ℝ} {a c : ℕ} (hc : 1 ≤ c) {v : ℤ} (aux_sym_6589 : |(v : ℝ)| ≤ Real.exp y) :
    |((a * v / c : ℤ) : ℝ)| ≤ a * Real.exp y / c + 1 := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have h₁ : (((a * v / c : ℤ)) : ℝ) * c ≤ a * v := by exact_mod_cast Int.ediv_mul_le _ (by omega)
  have h₂ : (a * v : ℝ) < (((a * v / c : ℤ)) + 1) * c := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self _ (by omega)
  have h₃ := abs_le.mp aux_sym_6589
  have h₄ : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have h₅ := mul_le_mul_of_nonneg_left h₃.1 h₄
  have h₆ := mul_le_mul_of_nonneg_left h₃.2 h₄
  have key : |((a * v / c : ℤ) : ℝ) * c| ≤ a * Real.exp y + c := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [div_add_one hc'.ne', le_div_iff₀ hc']
  rwa [abs_mul, abs_of_pos hc'] at key

theorem aux_eq_lem_12665 {Q a : ℤ} (hQ : 1 ≤ Q) (ha : IsCoprime Q a) (m : ℤ) :
    (measureDef_15 Q).map (fun r => (a * r + m) % Q) = measureDef_15 Q := by
  have hinj : Set.InjOn (fun r => (a * r + m) % Q) (Set.Ico 0 Q) := by
    intro r hr s hs h
    have h₁ : Q ∣ a * (s - r) := by
      have := Int.ModEq.dvd (h : Int.ModEq Q (a * r + m) (a * s + m))
      rwa [show a * s + m - (a * r + m) = a * (s - r) by ring] at this
    have h₂ : r % Q = s % Q := Int.modEq_iff_dvd.mpr (ha.dvd_of_dvd_mul_left h₁)
    rwa [Int.emod_eq_of_lt hr.1 hr.2, Int.emod_eq_of_lt hs.1 hs.2] at h₂
  have hmaps : Set.MapsTo (fun r => (a * r + m) % Q) (Set.Ico 0 Q) (Set.Ico 0 Q) :=
    fun r _ => ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  show (uniformOn (Set.Ico 0 Q)).map _ = uniformOn (Set.Ico 0 Q)
  rw [aux_eq_lem_1119 (Set.finite_Ico 0 Q) hinj,
    (((Set.finite_Ico 0 Q).injOn_iff_bijOn_of_mapsTo hmaps).mp hinj).image_eq]

theorem le_of_measure_lem_6 (p : Measure ℤ) [IsProbabilityMeasure p] {Q : ℤ} (hQ : 1 ≤ Q) (m : ℤ) :
    aux_sym_5955 (p.map fun x => (m - x) % Q) (measureDef_15 Q) ≤ aux_sym_5955 (p.map fun x => x % Q) (measureDef_15 Q) := by
  have := aux_lem_26072 hQ
  have := of_measure_lem_3 p fun x => x % Q
  have e : p.map (fun x => (m - x) % Q) = (p.map fun x => x % Q).map fun r => (-1 * r + m) % Q := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1
    funext x
    rw [Function.comp_apply, show -1 * (x % Q) + m = m - x + Q * (x / Q) by
      linarith [Int.mul_ediv_add_emod x Q], Int.add_mul_emod_self_left]
  rw [e]
  conv_lhs => rw [← aux_eq_lem_12665 hQ isCoprime_one_right.neg_right m]
  exact aux_le_lem_1140 _ _ _

theorem prod_le_of_measure_lem_3 (p q : Measure ℤ) [IsProbabilityMeasure p] [IsProbabilityMeasure q] {Q Q' : ℤ} (hQ : 1 ≤ Q)
    (hQ' : 1 ≤ Q') (g : ℤ → ℤ) :
    aux_sym_5955 ((p.prod q).map fun v => (v.1 % Q, (g v.1 - v.2) % Q')) ((measureDef_15 Q).prod (measureDef_15 Q')) ≤
      aux_sym_5955 (p.map fun x => x % Q) (measureDef_15 Q) + aux_sym_5955 (q.map fun x => x % Q') (measureDef_15 Q') := by
  have := aux_lem_26072 hQ
  have := aux_lem_26072 hQ'
  set H : ℤ × ℤ → ℤ × ℤ := fun w => (w.2 % Q, w.1)
  have := of_measure_lem_3 (q.prod p) fun c => ((g c.2 - c.1) % Q', c.2)
  have := of_measure_lem_3 ((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)) H
  have := of_measure_lem_3 ((measureDef_15 Q').prod p) H
  have hS := prod_le_of_measure_lem_5 q (measureDef_15 Q') p (fun L t => (g L - t) % Q') ∅ (le_of_measure_lem_10 _ _)
    fun L _ => le_of_measure_lem_6 q hQ' (g L)
  rw [measureReal_empty, add_zero] at hS
  have e₁ : (p.prod q).map (fun v => (v.1 % Q, (g v.1 - v.2) % Q')) =
      ((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)).map H := by
    rw [← Measure.prod_swap (μ := p) (ν := q), Measure.map_map Measurable.of_discrete
      Measurable.of_discrete, Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have e₂ : ((measureDef_15 Q').prod p).map H = (p.prod (measureDef_15 Q')).map (Prod.map (· % Q) id) := by
    rw [← Measure.prod_swap (μ := p) (ν := measureDef_15 Q'), Measure.map_map Measurable.of_discrete
      Measurable.of_discrete]
    rfl
  have h₁ := (aux_le_lem_1140 _ _ H).trans hS
  have h₂ := prod_le_of_measure_lem_2 p (measureDef_15 Q) (measureDef_15 Q') (· % Q)
  rw [← e₂] at h₂
  rw [e₁]
  linarith [aux_le_lem_5041 (((q.prod p).map fun c => ((g c.2 - c.1) % Q', c.2)).map H)
    (((measureDef_15 Q').prod p).map H) ((measureDef_15 Q).prod (measureDef_15 Q'))]

theorem exp_log_le_of_coprime_lem (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    aux_sym_5955 (((aux_decl_805 x).prod (aux_decl_805 y)).map fun v => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ)))
      ((aux_decl_805 (x + Real.log c)).prod (aux_decl_805 (y - Real.log c))) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  have hc₀ : (1 : ℤ) ≤ c := by exact_mod_cast hc
  have := aux_lem_26072 hc₀
  have := aux_lem_15130 y hc
  set P := (aux_decl_805 x).prod (aux_decl_805 y)
  set s : ℤ × ℤ → ℤ × ℤ := fun v => (v.1 + a * v.2 / c, v.2) with hs
  have h₁ : aux_sym_5955 (P.map s) P ≤ 2 * (a * Real.exp y / c + 1) / Real.exp x := by
    have := prod_le_of_measure_lem_5 (aux_decl_805 x) (aux_decl_805 x) (aux_decl_805 y) (fun v t => t + a * v / c)
      {v | Real.exp y < |(v : ℝ)|} (ε := 2 * (a * Real.exp y / c + 1) / Real.exp x) (by positivity)
      fun v aux_sym_6589 => (exp_le_lem_349 x _).trans (by gcongr; exact exp_le_lem_225 hc (not_lt.mp aux_sym_6589))
    rwa [measureReal_def, AuxNs4295.exp_eq_zero_lem_12, ENNReal.toReal_zero, add_zero] at this
  set G : ℤ × ℤ → ℤ × ℤ := fun w => (c * w.1 + a * w.2 % c, w.2 / c) with hG
  have h_step_22058 : (fun v : ℤ × ℤ => ((c : ℤ) * v.1 + a * v.2, v.2 / (c : ℤ))) = G ∘ s := by
    funext v
    have := Int.mul_ediv_add_emod ((a : ℤ) * v.2) c
    simp only [hG, hs, Function.comp, Prod.mk.injEq, and_true]
    linarith
  set H : ℤ × (ℤ × ℤ) → ℤ × ℤ := fun w => (c * w.1 + a * w.2.2 % c, w.2.1) with hH
  have hGH :
      P.map G = ((aux_decl_805 x).prod ((aux_decl_805 y).map fun t => (t / (c : ℤ), t % (c : ℤ)))).map H := by
    conv_rhs => rw [← Measure.map_id (μ := aux_decl_805 x)]
    rw [Measure.map_prod_map _ _ measurable_id Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    congr 1
    funext w
    simp only [hG, hH, Function.comp, Prod.map, id, Prod.mk.injEq, and_true]
    rw [Int.mul_emod, Int.mul_emod (a : ℤ) (w.2 % c), Int.emod_emod]
  set M := (aux_decl_805 x).prod (measureLogProdDef y c)
  have h₂ : aux_sym_5955 (P.map G) (M.map H) ≤ 2 * c / Real.exp y := by
    rw [hGH]
    refine ((aux_le_lem_1140 _ _ _).trans (prod_le_of_measure_lem _ _ _ _)).trans ?_
    rw [eq_zero_of_measure_lem_2, zero_add]
    exact exp_le_lem_30 y hc
  have h_step_36310 : M.map H = (((aux_decl_805 x).prod (measureDef_15 c)).map fun w => (c : ℤ) * w.1 + w.2).prod
      (aux_decl_805 (y - Real.log c)) := by
    have h_step_3546 : ((aux_decl_805 x).prod (measureDef_15 c)).map (fun w => (c : ℤ) * w.1 + a * w.2 % c) =
        ((aux_decl_805 x).prod (measureDef_15 c)).map fun w => (c : ℤ) * w.1 + w.2 := by
      conv_rhs => rw [← aux_eq_lem_12665 hc₀ (Nat.isCoprime_iff_coprime.mpr hac.symm) 0,
        ← Measure.map_id (μ := aux_decl_805 x)]
      rw [Measure.map_prod_map _ _ measurable_id Measurable.of_discrete,
        Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      congr 1
      funext w
      simp
    rw [← h_step_3546, ← Measure.map_id (μ := aux_decl_805 (y - Real.log c)),
      Measure.map_prod_map _ _ Measurable.of_discrete measurable_id, ← prod_eq_of_measure_lem,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  have h₃ : aux_sym_5955 (M.map H) ((aux_decl_805 (x + Real.log c)).prod (aux_decl_805 (y - Real.log c))) ≤
      2 * c / Real.exp (x + Real.log c) := by
    rw [h_step_36310]
    refine (prod_le_of_measure_lem _ _ _ _).trans ?_
    rw [eq_zero_of_measure_lem_2, add_zero]
    have := exp_le_lem_335 (x + Real.log c) hc
    rwa [show measureLogProdDef (x + Real.log c) c = (aux_decl_805 (x + Real.log c - Real.log c)).prod (measureDef_15 c)
      from rfl, add_sub_cancel_right] at this
  rw [h_step_22058, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  set T := (aux_decl_805 (x + Real.log c)).prod (aux_decl_805 (y - Real.log c))
  linarith [aux_le_lem_5041 ((P.map s).map G) (P.map G) T, aux_le_lem_5041 (P.map G) (M.map H) T,
    (aux_le_lem_1140 _ _ G).trans h₁]

theorem exp_log_le_of_coprime_lem_2 (x y : ℝ) {a c : ℕ} (hc : 1 ≤ c) (hac : Nat.Coprime a c) :
    aux_sym_5955 (((aux_decl_805 x).prod (aux_decl_805 y)).map fun v => (c : ℤ) * v.1 + a * v.2) (aux_decl_805 (x + Real.log c)) ≤
      2 * (a * Real.exp y / c + 1) / Real.exp x + 2 * c / Real.exp y + 2 * c / Real.exp (x + Real.log c) := by
  refine le_trans (le_of_eq ?_) ((aux_le_lem_1140 _ _ Prod.fst).trans (exp_log_le_of_coprime_lem x y hc hac))
  rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete, Measure.map_fst_prod,
    measure_univ, one_smul]
  rfl

theorem exp_log_le_lem_20 (x y : ℝ) {u : ℕ} (hu : 1 ≤ u) {Q Q' : ℤ} (hQ : 1 ≤ Q) (hQ' : 1 ≤ Q') :
    aux_sym_5955 (((aux_decl_805 x).prod (aux_decl_805 y)).map fun v => ((u * v.1 + v.2) % Q, v.1 % Q')) ((measureDef_15 Q).prod (measureDef_15 Q')) ≤
      (2 * ((1 : ℕ) * Real.exp y / u + 1) / Real.exp x + 2 * u / Real.exp y + 2 * u / Real.exp (x + Real.log u)) +
        (aux_sym_5955 ((aux_decl_805 (x + Real.log u)).map fun t => t % Q) (measureDef_15 Q) +
          aux_sym_5955 ((aux_decl_805 (y - Real.log u)).map fun t => t % Q') (measureDef_15 Q')) := by
  have := aux_lem_26072 hQ
  have := aux_lem_26072 hQ'
  have h_step_22970 : (u : ℤ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  set F : ℤ × ℤ → ℤ × ℤ := fun v => ((u : ℤ) * v.1 + ((1 : ℕ) : ℤ) * v.2, v.2 / (u : ℤ))
  set R : ℤ × ℤ → ℤ × ℤ := fun w => (w.1 % Q, (w.1 / (u : ℤ) - w.2) % Q')
  have h_step_47733 : (fun v : ℤ × ℤ => ((u * v.1 + v.2) % Q, v.1 % Q')) = R ∘ F := by
    funext v
    simp only [R, F, Function.comp, Nat.cast_one, one_mul, Prod.mk.injEq, true_and]
    rw [add_comm, Int.add_mul_ediv_left _ _ h_step_22970]
    ring_nf
  rw [h_step_47733, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete]
  exact (aux_le_lem_5041 _ (((aux_decl_805 (x + Real.log u)).prod (aux_decl_805 (y - Real.log u))).map R) _).trans
    (add_le_add ((aux_le_lem_1140 _ _ _).trans (exp_log_le_of_coprime_lem x y hu (Nat.coprime_one_left u)))
      (prod_le_of_measure_lem_3 _ _ hQ hQ' fun L => L / (u : ℤ)))

section AuxNs1830
variable {κ τ : Type} [Fintype κ] [Fintype τ]

def aux_sym_229 (c : (κ → ℤ × ℤ) × (τ → ℤ)) : κ ⊕ κ ⊕ τ → ℤ :=
  Sum.elim (fun k => (c.1 k).1) (Sum.elim (fun k => (c.1 k).2) c.2)

theorem measure_prod_eq_lem (μ : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] :
    ((Measure.pi fun k => (μ (.inl k)).prod (μ (.inr (.inl k)))).prod (Measure.pi fun β => μ (.inr (.inr β)))).map
      aux_sym_229 = Measure.pi μ := by
  refine (Measure.pi_eq fun s _ => ?_).symm
  have hpre : aux_sym_229 ⁻¹' Set.univ.pi s = (Set.univ.pi fun k => s (.inl k) ×ˢ s (.inr (.inl k))) ×ˢ
      Set.univ.pi fun β => s (.inr (.inr β)) := by
    ext c
    simp [aux_sym_229, Sum.forall, forall_and, and_assoc]
  rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hpre, Measure.prod_prod,
    Measure.pi_pi, Measure.pi_pi, Fintype.prod_sum_type, Fintype.prod_sum_type]
  simp only [Measure.prod_prod, Finset.prod_mul_distrib, mul_assoc]

theorem measure_sum_le_lem_3 (μ ν : κ ⊕ κ ⊕ τ → Measure ℤ) [∀ s, IsProbabilityMeasure (μ s)] [∀ s, IsProbabilityMeasure (ν s)]
    (φ : κ → ℤ × ℤ → ℤ × ℤ) (ψ : τ → ℤ → ℤ) :
    aux_sym_5955 ((Measure.pi μ).map fun v =>
             aux_sym_229 (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) (Measure.pi ν) ≤
      ∑ k, aux_sym_5955 (((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)) ((ν (.inl k)).prod (ν (.inr (.inl k)))) +
        ∑ β, aux_sym_5955 ((μ (.inr (.inr β))).map (ψ β)) (ν (.inr (.inr β))) := by
  have e : (Measure.pi μ).map (fun v =>
        aux_sym_229 (fun k => φ k (v (.inl k), v (.inr (.inl k))), fun β => ψ β (v (.inr (.inr β))))) =
      ((Measure.pi fun k => ((μ (.inl k)).prod (μ (.inr (.inl k)))).map (φ k)).prod
        (Measure.pi fun β => (μ (.inr (.inr β))).map (ψ β))).map aux_sym_229 := by
    rw [← Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
      ← Measure.pi_map_pi fun _ => Measurable.of_discrete.aemeasurable,
      Measure.map_prod_map _ _ Measurable.of_discrete Measurable.of_discrete, ← measure_prod_eq_lem μ,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [e, ← measure_prod_eq_lem ν]
  exact (aux_le_lem_1140 _ _ _).trans ((prod_le_of_measure_lem _ _ _ _).trans
    (add_le_add (measure_sum_le_lem_4 _ _) (measure_sum_le_lem_4 _ _)))
end AuxNs1830

end aux_sym_4249.AuxNs1028.AuxNs1506
