module

public import Proofs.Measure.MeasureIntegralZmod6
public import Proofs.Measure.MeasurableMeasureIntegrable147
public import Proofs.Measure.MeasurableMeasureIntegralEq47

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs124.MeasurableMeasureNs41

open aux_sym_9833 aux_sym_9833.Cone aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_4249.AuxNs4096 aux_sym_10020 AuxNs355 aux_sym_10033 aux_sym_10207.AuxNs124 aux_sym_10207.aux_sym_5838

theorem integrable_of_measurable_nnreal_lem_3 {f : ℝ → ℝ≥0} (hf : Measurable f) (h1 : ∀ μ, f μ ≤ 1) {Lp : ℝ}
    (hs : ∀ μ, f μ ≠ 0 → 1 < μ ∧ μ < Lp) :
    IntegrableOn (fun μ => (f μ : ℝ)) (Set.Ioi (0 : ℝ)) := by
  have hI : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioo 1 Lp) := integrableOn_const (by simp)
  have hg : Integrable ((Set.Ioo 1 Lp).indicator fun _ : ℝ => (1 : ℝ)) :=
    (integrable_indicator_iff measurableSet_Ioo).2 hI
  refine (hg.mono' (by fun_prop) (Filter.Eventually.of_forall fun μ => ?_)).integrableOn
  by_cases h0 : f μ = 0
  · simp [h0, Set.indicator_nonneg]
  · have hμ := hs μ h0
    rw [Set.indicator_of_mem (Set.mem_Ioo.2 hμ)]
    simpa [abs_of_nonneg (NNReal.coe_nonneg _)] using h1 μ

theorem eq_of_measurable_nnreal_lem_2 (hW : auxDef_5356) {p : ℕ} [Fact p.Prime] {n : ℕ} {Lp : ℝ} (hLp : Lp ≤ p)
    {a c : ℕ → ℝ → ℝ≥0} (ham : ∀ m, Measurable (a m)) (aux_sym_7610 : ∀ m, Measurable (c m))
    (aux_sym_4153 : ∀ m μ, a m μ ≤ 1) (hc1 : ∀ m μ, c m μ ≤ 1)
    (ha : ∀ m μ, a m μ ≠ 0 → 1 < μ ∧ μ < Lp) (hc : ∀ m μ, c m μ ≠ 0 → 1 < μ ∧ μ < Lp) :
    integralPrimeNnrealDef_4 p n a c = integralNnrealFinsetDef_5 n a - integralNnrealFinsetDef_5 n c := by
  unfold integralPrimeNnrealDef_4 integralNnrealFinsetDef_5
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [hW.1 p, ← integral_indicator measurableSet_Ioo]
  rw [aux_sym_9833.integral_eq_of_prime_lem (fun μ hμ => ?_)]
  · rw [← integral_sub (integrable_of_measurable_nnreal_lem_3 (ham m) (aux_sym_4153 m) (ha m))
      (integrable_of_measurable_nnreal_lem_3 (aux_sym_7610 m) (hc1 m) (hc m))]
    refine setIntegral_congr_fun measurableSet_Ioi fun μ hμ => ?_
    have hμ0 : μ ≠ 0 := ne_of_gt hμ
    by_cases aux_sym_7472 : μ ∈ Set.Ioo (1 : ℝ) p
    · rw [Set.indicator_of_mem aux_sym_7472]
      field_simp
    · rw [Set.indicator_of_notMem aux_sym_7472, zero_div]
      have h1 : a m μ = 0 := by
        by_contra h
        obtain ⟨h2, h3⟩ := ha m μ h
        exact aux_sym_7472 ⟨h2, lt_of_lt_of_le h3 hLp⟩
      have h2 : c m μ = 0 := by
        by_contra h
        obtain ⟨h4, h5⟩ := hc m μ h
        exact aux_sym_7472 ⟨h4, lt_of_lt_of_le h5 hLp⟩
      simp [h1, h2]
  · by_contra hout
    exact hμ (Set.indicator_of_notMem (show μ ∉ Set.Ioo (1 : ℝ) p from hout) _)

variable {Pl h_step_43816 σ : Type} [Fintype Pl] [Fintype h_step_43816] [Fintype σ] [DecidableEq σ]

open Classical in
theorem zmod_finset_le_of_prime_lem_5 (w : aux_sym_9833.AuxNs1686) (e : aux_sym_6449 Pl h_step_43816 σ) (st : σ → ℕ → ℝ → ℝ≥0) (n : ℕ)
    (hst : ∀ α, AuxNs5949 n (st α)) (h_step_46747 : nnrealDef_121 e st) (hle : ∀ α j μ, st α j μ ≤ 1)
    {lo hi Lp : ℝ} (hsupp : ∀ α j μ, st α j μ ≠ 0 → lo ≤ μ ∧ μ ≤ hi) (hlo : 1 ≤ lo) (hlh : lo ≤ hi)
    (hhi : hi ≤ 19 / 10 * lo) (hs1 : ∀ α j μ, st α j μ ≠ 0 → 1 < μ ∧ μ < Lp)
    (P : Nat.Primes) [Fact (P : ℕ).Prime] (h_step_7542 : 7 ≤ (P : ℕ)) (hLp : Lp ≤ P)
    (E : σ → aux_sym_1797 → ZMod ((P : ℕ) ^ n)) (hE : AuxNs2909 fun o α => E α o)
    {k : ℕ} (hk : 3 ≤ k) (ν : Fin k → ℤ) (hinj : Function.Injective fun v => ((ν v : ℤ) : ZMod (P : ℕ)))
    (σ' : ℝ≥0) (h_step_41347 : (σ' : ℝ) ≤ lo)
    (zc : OnePoint (ZMod (P : ℕ)) → (w.core P).W'.M.F)
    (hz : ∀ v, ∃ aux_sym_538 : (w.core P).W'.M.F, AuxNs3134 aux_sym_538 ∧
      zc ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) = aux_sym_4518 Finset.univ (Sum.elim
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (σ' • st (e.up π)) (σ' • st (e.lo π)) (E (e.up π)) (E (e.lo π))
          ((((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))))
        (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (σ' • st (e (Sum.inr i))) (E (e (Sum.inr i))))) ⊞₂ aux_sym_538)
    (v₀ : ℤ) (hv₀ : ∀ u, ((v₀ : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)))
    (hz₀ : ∃ e₀ : (w.core P).W'.M.F, AuxNs3134 e₀ ∧
      zc (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) = aux_sym_4518 Finset.univ
        (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (auxDef_5939 n fun _ => lo.toNNReal) 0 (E (e.up π)) (E (e.lo π))
          (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ⊞₂ e₀)
    (s : ℤ) (aux_sym_4750 : ((s : ℤ) : ZMod (P : ℕ)) ≠ ((v₀ : ℤ) : ZMod (P : ℕ)))
    (h_step_6090 : ∀ u, ((s : ℤ) : ZMod (P : ℕ)) ≠ ((ν u : ℤ) : ZMod (P : ℕ)))
    (hp : 16 * (n : ℝ) ^ 2 * (k + 2) * hi ≤ (P : ℕ))
    (h_step_7629 : 8 * √(n : ℝ) * aux_sym_2804 (aux_sym_312 (P : ℕ) (insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
        (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) zc
        (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))) ≤ (P : ℕ)) :
    k * σ' * nnrealSumDef_5 n st - nnrealSumDef_3 e n st + lo * nnrealSumDef_16 e n st - 2 * Fintype.card Pl ≤
      aux_sym_6129 (aux_sym_312 (P : ℕ) (insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ)))
               (Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))) zc
               (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
        (aux_sym_4518 Finset.univ (Sum.elim
          (fun π => zmodNnrealDef_14 (w.sys P h_step_7542) n (st (e.up π)) (st (e.lo π)) (E (e.up π)) (E (e.lo π))
            (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))))
          (fun i => zmodPrimeNnrealDef_6 (w.sys P h_step_7542) n (st (e (Sum.inr i))) (E (e (Sum.inr i)))))) := by
  set N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v => (((ν v : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) with hN
  have hcard : N.card = k := by
    rw [hN, Finset.card_image_of_injective _ (fun a b h => hinj (OnePoint.coe_injective h))]
    simp
  have h_step_54627 : 0 ≤ lo := by linarith
  have h_step_5248 : 0 ≤ hi := by linarith
  have h_step_21306 : ((lo.toNNReal : ℝ≥0) : ℝ) = lo := Real.coe_toNNReal _ h_step_54627
  have h_step_44547 : ((hi.toNNReal : ℝ≥0) : ℝ) = hi := Real.coe_toNNReal _ h_step_5248
  have h_step_45899 : OnePoint.infty ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨u, -, hu⟩
    exact OnePoint.coe_ne_infty _ hu
  have h_step_46078 : (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉ N := by
    rw [hN, Finset.mem_image]
    rintro ⟨u, -, hu⟩
    exact hv₀ u (OnePoint.coe_injective hu).symm
  have hsN : (((s : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) ∉
      insert (((v₀ : ℤ) : ZMod (P : ℕ)) : OnePoint (ZMod (P : ℕ))) N := by
    rw [Finset.mem_insert, hN, Finset.mem_image]
    rintro (h | ⟨u, -, hu⟩)
    · exact aux_sym_4750 (OnePoint.coe_injective h)
    · exact h_step_6090 u (OnePoint.coe_injective hu).symm
  let f : (σ → ZMod ((P : ℕ) ^ n)) →
      (Pl → ZMod ((P : ℕ) ^ n)) × (Pl → ZMod ((P : ℕ) ^ n)) × (h_step_43816 → ZMod ((P : ℕ) ^ n)) :=
    fun x => (fun π => x (e.up π), fun π => x (e.lo π), fun i => x (e (Sum.inr i)))
  have hfb : Function.Bijective f := by
    constructor
    · intro x y hxy
      simp only [f, Prod.mk.injEq] at hxy
      obtain ⟨h1, h2, h3⟩ := hxy
      funext α
      obtain ⟨t, rfl⟩ := e.surjective α
      rcases t with ⟨π, i⟩ | j
      · fin_cases i
        · exact congrFun h1 π
        · exact congrFun h2 π
      · exact congrFun h3 j
    · rintro ⟨A, B, C⟩
      refine ⟨fun α => match e.symm α with
        | Sum.inl (π, i) => if i = 0 then A π else B π
        | Sum.inr j => C j, ?_⟩
      simp [f, aux_sym_6449.up, aux_sym_6449.lo]
  have aux_sym_3652 : AuxNs2909 fun o => ((fun π => E (e.up π) o), (fun π => E (e.lo π) o), (fun i => E (e (Sum.inr i)) o)) :=
    hE.comp (aux_lem_18682 (Equiv.ofBijective f hfb))
  have key := MeasureIntegralNs28.zmod_finset_le_of_nnreal_lem_5 (w.sys P h_step_7542) w.aux_sym_545 (n := n) (a := fun π => st (e.up π))
    (c := fun π => st (e.lo π)) (d := fun i => st (e (Sum.inr i))) (fun π => hst _) (fun π => hst _)
    (fun i => hst _) (fun π m μ _ => ⟨(h_step_46747 π m μ).1, (h_step_46747 π m μ).2.1⟩) (fun π m μ => (h_step_46747 π m μ).2.2.1)
    (fun i m μ => hle _ m μ)
    (lo := lo.toNNReal) (hi := hi.toNNReal) (by rw [← NNReal.coe_le_coe, h_step_21306]; simpa using hlo)
    (Real.toNNReal_le_toNNReal hlh) (by rw [h_step_21306, h_step_44547]; exact hhi)
    (fun π m μ h => by rw [h_step_21306, h_step_44547]; exact hsupp _ m μ h)
    (fun i m μ h => by rw [h_step_21306, h_step_44547]; exact hsupp _ m μ h)
    (fun π => E (e.up π)) (fun π => E (e.lo π)) (fun i => E (e (Sum.inr i))) aux_sym_3652 N h_step_45899 (by rw [hcard]; exact hk)
    (σ := σ') (by rw [← NNReal.coe_le_coe, h_step_21306]; exact h_step_41347) (by rw [hcard, h_step_44547]; exact_mod_cast hp) zc
    (fun v aux_sym_6589 => by
      rw [hN, Finset.mem_image] at aux_sym_6589
      obtain ⟨u, -, rfl⟩ := aux_sym_6589
      exact hz u) _ h_step_46078 hz₀ _ hsN h_step_7629
  have hg : ∀ α, aux_decl_156 (P : ℕ) n (st α) (st α) = integralNnrealFinsetDef n (st α) (st α) :=
    fun α => eq_of_prime_nnreal_lem_5 w.aux_sym_545 hLp (hs1 α) (hs1 α)
  have h_step_8739 : ∑ π, primeNnrealDef_5 (P : ℕ) n (st (e.up π)) (st (e.lo π)) +
      ∑ i, aux_decl_156 (P : ℕ) n (st (e (Sum.inr i))) (st (e (Sum.inr i))) = nnrealSumDef_5 n st := by
    unfold nnrealSumDef_5 primeNnrealDef_5
    simp only [hg]
    rw [← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, aux_sym_6449.up, aux_sym_6449.lo]
  have aux_sym_4448 : ∑ π, integralPrimeNnrealDef_4 (P : ℕ) n (st (e.up π)) (st (e.lo π)) = nnrealSumDef_3 e n st := by
    unfold nnrealSumDef_3
    refine Finset.sum_congr rfl fun π _ => ?_
    exact eq_of_measurable_nnreal_lem_2 w.aux_sym_545 hLp (hst _).1 (hst _).1 (hle _) (hle _) (hs1 _) (hs1 _)
  have hms : ∑ π, aux_sym_9833.Cone.aux_sym_127 (P : ℕ) n (st (e.up π)) = nnrealSumDef_16 e n st := by
    unfold nnrealSumDef_16
    refine Finset.sum_congr rfl fun π _ => ?_
    exact eq_of_measurable_prime_lem w.aux_sym_545 P (hst _).1 (hs1 _) hLp
  rw [hcard, h_step_8739, aux_sym_4448, hms, h_step_21306] at key
  exact key

end aux_sym_10207.AuxNs124.MeasurableMeasureNs41
